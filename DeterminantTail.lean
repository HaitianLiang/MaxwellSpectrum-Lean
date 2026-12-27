import BridgeIdent

/-! Determinant estimates for independent half bridges with arbitrary starting angles. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology
namespace BridgeSpectrum
namespace Vision
namespace Lift
open Pair.Rotating

namespace Sew
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (B : PinnedGaussian μ)

theorem det_nonneg {φ : ℝ → ℝ} (hc : Continuous φ) : 0 ≤ (covariance φ).det := by
  let M := covariance φ
  have hn (x y : ℝ) : 0 ≤ quadratic M x y := by
    rw [show M = covariance φ from rfl,integrate_quad hc]
    exact integral_nonneg fun _ => sq_nonneg _
  have h := hn (-M.b) M.a
  have k := hn M.d (-M.b)
  have e : M.a + M.d = 1 := unit_trace hc
  change 0 ≤ M.det
  have he : quadratic M (-M.b) M.a + quadratic M M.d (-M.b) = (M.a+M.d)*M.det := by
    unfold quadratic Sym.det; ring
  rw [e,one_mul] at he
  exact he ▸ add_nonneg h k

theorem mid_det {M N : Sym} (hM : M.a+M.d = 1) (hN : N.a+N.d = 1) :
    (midM M N).det = (M.det+N.det)/2 + ((M.a-N.a)^2+(M.b-N.b)^2)/4 := by
  simp only [midM,Sym.det]
  rw [show M.d = 1-M.a by linarith,show N.d = 1-N.a by linarith]
  ring

theorem det_split (t a l : ℝ) (z : ℝ × Ω × Ω) :
    matrix t a l (paste B z) =
      midM (matrix (t/2) a (center t l z.1) (B.path z.2.1))
        (matrix (t/2) (a+l) (center t l z.1-l) (B.path z.2.2)) := by
  have hs : √(t/2) = √t*√(1/2) := by
    rw [show t/2 = (1/2)*t by ring,sqrt_mul (by norm_num),mul_comm]
  have hc := paste_continuous B z
  unfold matrix
  apply split_covariance (by unfold angle; fun_prop)
  · intro u hu
    rw [angle,paste,if_pos hu.2,angle,half,center,hs]; ring
  · intro u hu
    rw [angle,paste_right B z hu.1,angle,half,center,hs]; ring

def smallDet (t a l r : ℝ) := {ω | (matrix t a l (B.path ω)).det ≤ r}

theorem small_meas (t a l r : ℝ) : MeasurableSet (smallDet B t a l r) :=
  measurableSet_le (matrix_measurable B t a
    (measurable_const (a := l)) measurable_id).det measurable_const

theorem section_subset (t a l r v : ℝ) :
    {z : Ω × Ω | (matrix t a l (paste B (v,z))).det ≤ r} ⊆
      smallDet B (t/2) a (center t l v) (2*r) ×ˢ
      smallDet B (t/2) (a+l) (center t l v-l) (2*r) := by
  intro z hz
  change (matrix t a l (paste B (v,z))).det ≤ r at hz
  rw [det_split] at hz
  let M := matrix (t/2) a (center t l v) (B.path z.1)
  let N := matrix (t/2) (a+l) (center t l v-l) (B.path z.2)
  have hm := leg_continuous B (t/2) a (center t l v) z.1
  have hn := leg_continuous B (t/2) (a+l) (center t l v-l) z.2
  have hp : 0 ≤ M.det := det_nonneg hm
  have hq : 0 ≤ N.det := det_nonneg hn
  change (midM M N).det ≤ r at hz
  rw [mid_det (M := M) (N := N) (unit_trace hm) (unit_trace hn)] at hz
  change M.det ≤ 2*r ∧ N.det ≤ 2*r
  constructor <;> linarith only [hp,hq,hz,sq_nonneg (M.a-N.a),sq_nonneg (M.b-N.b)]


theorem small_track (t a l r : ℝ) :
    (μ.map (pathTrack B)) {w | (matrix t a l (readAt w)).det ≤ r} = μ (smallDet B t a l r) := by
  have hp : Measurable (fun z : Track × ℝ => angle t a l (readAt z.1) z.2) :=
    (measurable_const.add (measurable_const.mul measurable_snd)).add
      (measurable_const.mul read_meas)
  have h (g : ℝ → ℝ) (hg : Measurable g) :
      Measurable (fun z => ∫ u in unitTime, g (angle t a l (readAt z) u)) :=
    (hg.comp hp).stronglyMeasurable.integral_prod_right'.measurable
  have hm : MeasSym (fun w => matrix t a l (readAt w)) :=
    ⟨h (fun x => cos x^2) (by fun_prop),h (fun x => sin x*cos x) (by fun_prop),
      h (fun x => sin x^2) (by fun_prop)⟩
  rw [Measure.map_apply (pathTrack_meas B) (measurableSet_le hm.det measurable_const)]
  congr 1
  ext ω
  have hi (g : ℝ → ℝ) :
      (∫ u in unitTime, g (angle t a l (readAt (pathTrack B ω)) u)) =
        ∫ u in unitTime, g (angle t a l (B.path ω) u) := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro s hs
    change g (a+l*s+√t*readAt (pathTrack B ω) s) = _
    rw [readAt,Set.projIcc_of_mem _ hs]; rfl
  change (matrix t a l (readAt (pathTrack B ω))).det ≤ r ↔ _
  unfold matrix covariance
  rw [hi (fun x => cos x^2),hi (fun x => sin x*cos x),hi (fun x => sin x^2)]
  rfl

variable [IsProbabilityMeasure μ]

theorem det_step (hB : BridgeLaw B) (t r : ℝ) {p : ℝ≥0∞}
    (h : ∀ a l, μ (smallDet B (t/2) a l (2*r)) ≤ p) (a l : ℝ) :
    μ (smallDet B t a l r) ≤ p^2 := by
  rw [← small_track B,← sewn_identical B hB,small_track]
  have hm := small_meas (joined B) t a l r
  change (midLaw.prod (μ.prod μ)) (smallDet (joined B) t a l r) ≤ _
  rw [Measure.prod_apply hm]
  calc
    _ ≤ ∫⁻ _ : ℝ, p^2 ∂midLaw := by
      apply lintegral_mono
      intro v
      refine (measure_mono (μ := μ.prod μ) (section_subset B t a l r v)).trans ?_
      rw [Measure.prod_prod,sq]
      exact mul_le_mul' (h _ _) (h _ _)
    _ = p^2 := by simp

/-- Iterating the time split amplifies a uniform one-step bound on the lower tail. -/
theorem det_iterate (hB : BridgeLaw B) (k : ℕ) (t r : ℝ) {p : ℝ≥0∞}
    (h : ∀ a l, μ (smallDet B (t/2^k) a l (2^k*r)) ≤ p) (a l : ℝ) :
    μ (smallDet B t a l r) ≤ p^(2^k) := by
  induction k generalizing t r a l with
  | zero => simpa using (show μ (smallDet B t a l r) ≤ p from by simpa using h a l)
  | succ k ih =>
    rw [pow_succ,pow_mul]
    apply det_step B hB
    intro b u
    apply ih
    intro c v
    rw [div_div,show 2*(2:ℝ)^k=2^(k+1) by ring,show (2:ℝ)^k*(2*r)=2^(k+1)*r by ring]
    exact h c v

end Sew

end Lift
end Vision
end BridgeSpectrum

