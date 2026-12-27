import FlowSample

/-! Convergence of the normalised displacement and a time-independent envelope. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology
namespace BridgeSpectrum
namespace Vision
namespace Lift
open Pair.Rotating
namespace Sew
open scoped ENNReal
namespace Regularity
open Metric

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (A : Wiener μ)

theorem gram_cont (ω : Ω) (f : ℝ → ℝ) (hf : Continuous f) (hb : ∀ x, |f x| ≤ 1) :
    Continuous (fun t => ∫ u in unitTime, f (√t*A.W ω u)) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (Eventually.of_forall fun r => (hf.comp (continuous_const.mul (A.cont ω))).aestronglyMeasurable)
    (Eventually.of_forall fun _ => Eventually.of_forall fun x => ?_)
    continuous_const.integrableOn_Icc (Eventually.of_forall fun u => ?_)
  · rw [Real.norm_eq_abs]; exact hb _
  · exact (hf.comp (show Continuous (fun r => √r*A.W ω u) by fun_prop)).tendsto t

theorem gram_zero (ω : Ω) : gram A 0 ω = ⟨1,0,0⟩ := by
  apply sym_eq <;> simp [gram,covariance,unitTime,Real.volume_real_Icc]

theorem speed_zero (z : Pose) (w : Ω × Point) :
    speed A 0 z.2.2 w = w.2.1 • direction 0 z + A.W w.1 1 • direction 1 z := by
  ext <;> simp [speed,spin,pose,hor,tri,gram_zero,Sym.det,direction,mul_comm]

theorem speed_cont (a : ℝ) (w : Ω × Point) : ContinuousAt (fun t => speed A t a w) 0 := by
  let M := fun t => gram A t w.1
  have ha : Continuous (fun r => (M r).a) := gram_cont A w.1 (fun x => cos x^2)
    (by fun_prop) (by intro x; rw [abs_pow]; exact pow_le_one₀ (by positivity) (abs_cos_le_one _))
  have hb : Continuous (fun r => (M r).b) := gram_cont A w.1 (fun x => sin x*cos x)
    (by fun_prop) (by intro x; rw [abs_mul]; exact mul_le_one₀ (abs_sin_le_one _) (by positivity) (abs_cos_le_one _))
  have hd : Continuous (fun r => (M r).d) := gram_cont A w.1 (fun x => sin x^2)
    (by fun_prop) (by intro x; rw [abs_pow]; exact pow_le_one₀ (by positivity) (abs_sin_le_one _))
  have he : Continuous (fun r => (M r).det) := (ha.mul hd).sub (hb.pow 2)
  have hm : (M 0).a ≠ 0 := by simp [M,gram_zero]
  change ContinuousAt (fun t => pose (spin a (tri (M t) w.2)) (A.W w.1 1)) 0
  have hv : ContinuousAt (fun t => tri (M t) w.2) 0 :=
    (ha.continuousAt.sqrt.mul continuousAt_const).prodMk_nhds
      (((hb.continuousAt.div ha.continuousAt hm).mul
        (ha.continuousAt.sqrt.mul continuousAt_const)).add
        ((he.continuousAt.div ha.continuousAt hm).sqrt.mul continuousAt_const))
  exact (show Continuous (fun q => pose (spin a q) (A.W w.1 1)) by
    unfold pose spin; fun_prop).continuousAt.comp hv

theorem spin_bound {M : Sym} (hm : good M) (he : M.a+M.d=1) (a : ℝ) (w : Point) :
    ‖spin a (tri M w)‖ ≤ 4*max |w.1| |w.2| := by
  obtain ⟨ha,hd,h⟩ := hm
  have hx : √M.a ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have hy : √(M.det/M.a) ≤ 1 := Real.sqrt_le_one.mpr ((div_le_one ha).mpr (by
    unfold Sym.det; nlinarith [sq_nonneg M.b]))
  have hb : |M.b/M.a*√M.a| ≤ 1 := by
    have e : (M.b/M.a*√M.a)^2 = M.b^2/M.a := by
      rw [mul_pow,sq_sqrt ha.le]; field_simp; ring
    have h' : M.b^2/M.a ≤ 1 := (div_le_one ha).mpr (by unfold Sym.det at h; nlinarith)
    nlinarith [sq_abs (M.b/M.a*√M.a)]
  let m := max |w.1| |w.2|
  have x : |(tri M w).1| ≤ m := by
    simp only [tri,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) hx).trans (le_max_left _ _)
  have y : |(tri M w).2| ≤ 2*m := by
    simp only [tri,← mul_assoc]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul _ w.1,abs_mul _ w.2,abs_of_nonneg (Real.sqrt_nonneg _),two_mul]
    exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) hb).trans (le_max_left _ _))
      ((mul_le_of_le_one_left (abs_nonneg _) hy).trans (le_max_right _ _))
  have ha' (b x : ℝ) (hh : |b| ≤ 1) : |b*x| ≤ |x| := by
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hh
  have hm : 0 ≤ m := (abs_nonneg _).trans (le_max_left _ _)
  change max |cos a*(tri M w).1 - sin a*(tri M w).2| |sin a*(tri M w).1 + cos a*(tri M w).2| ≤ 4*m
  apply max_le
  · exact (abs_sub _ _).trans (by linarith [ha' _ (tri M w).1 (abs_cos_le_one a),ha' _ (tri M w).2 (abs_sin_le_one a)])
  · exact (abs_add_le _ _).trans (by linarith [ha' _ (tri M w).1 (abs_sin_le_one a),ha' _ (tri M w).2 (abs_cos_le_one a)])

def envelope (w : Ω × Point) := max 1 (max (4*max |w.2.1| |w.2.2|) |A.W w.1 1|)
theorem env_one (w : Ω × Point) : 1 ≤ envelope A w := le_max_left _ _

theorem speed_le {t : ℝ} (ht : 0 < t) (a : ℝ) :
    ∀ᵐ w ∂sampleLaw μ, ‖speed A t a w‖ ≤ envelope A w := by
  have hh : ∀ᵐ w ∂sampleLaw μ, good (gram A t w.1) :=
    Measure.quasiMeasurePreserving_fst.ae (gram_good A ht)
  filter_upwards [hh] with w hw
  have h := spin_bound hw (unit_trace (φ := fun u => √t*A.W w.1 u) (continuous_const.mul (A.cont w.1))) a w.2
  simp only [speed,pose,hor,Prod.norm_def,norm_eq_abs] at *
  rw [← max_assoc]
  exact le_trans (max_le_max h le_rfl) (le_max_right _ _)

end Regularity
end Sew
end Lift
end Vision
end BridgeSpectrum
