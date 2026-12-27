import Anchors

/-! A sufficient geometric and variational criterion on the original measure. All four analytic inputs are explicit. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology
namespace BridgeSpectrum
namespace Vision
namespace Lift
open Pair.Rotating

open Pair
variable {K : Kernel Pose} {p : Parameters K}
  {hvol : K.vol = (volume : Measure Pose).restrict fundamental} {hK : SmoothKernel K}
  {C ε s : ℝ}

abbrev frame (hvol : K.vol = (volume : Measure Pose).restrict fundamental)
    (hK : SmoothKernel K) (p : Parameters K) := closedFrame (p.regular hvol hK)

def discrepancy (C ε : ℝ) (p : Parameters K) :=
  |ε| + driftError C p + scaleError p

/-- No spectral data, sector asymptotics or closability certificate are fields here.
The local and gate inequalities remain to be proved for the concrete kernel. -/
structure Passage (hvol : K.vol = (volume : Measure Pose).restrict fundamental)
    (hK : SmoothKernel K) (p : Parameters K) (C ε s : ℝ) where
  plus : Anchor
  minus : Anchor
  D : Set Pose
  measurable : MeasurableSet D
  u : (frame hvol hK p).domain
  flat : Plateau p ((frame hvol hK p).evaluation u)
  tail : ∀ x : (frame hvol hK p).domain,
    squareOn Dᶜ ((frame hvol hK p).evaluation x) ≤ C*p.T*‖(frame hvol hK p).evaluation x‖^2 +
      C*√(‖(frame hvol hK p).evaluation x‖^2 * ∑ i, ‖(frame hvol hK p).derivative i x‖^2)
  chain : ∀ f : smooth, squareOn D ((frame hvol hK p).eval f -
    coarse p.law (sector_measurable p.angle) (plus.mean f) (minus.mean f)) ≤
      (exp (s/p.T)/4) * dirichlet p f
  lower : ∀ f : smooth, p.data.gate * (plus.mean f - minus.mean f)^2 ≤ (1+ε)*dirichlet p f
  upper : (∑ i, ‖(frame hvol hK p).derivative i u‖^2) ≤ (1+ε)*p.data.gate

theorem estimates_of_passage (H : Passage hvol hK p C ε s)
    (hc : 0 ≤ C) (hsize : 2*C^2 ≤ exp (s/p.T)*p.T) (hη : leak C p ≤ 1/8) :
    Nonempty (Estimates (hvol := hvol) (p.regular hvol hK) (discrepancy C ε p) s) := by
  let R := p.regular hvol hK
  let F := frame hvol hK p
  have hn : 0 ≤ driftError C p := sqrt_nonneg _
  have hv : 0 ≤ scaleError p := sqrt_nonneg _
  have hd : ε ≤ discrepancy C ε p := by unfold discrepancy; linarith [le_abs_self ε]
  have he : driftError C p ≤ discrepancy C ε p := by unfold discrepancy; linarith [abs_nonneg ε]
  have hl : scaleError p ≤ discrepancy C ε p := by unfold discrepancy; linarith [abs_nonneg ε]
  have hE (f : smooth) : 0 ≤ dirichlet p f := by
    rw [dirichlet_eq (hvol := hvol) R]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨⟨H.plus.functional p hvol hK,H.minus.functional p hvol hK,H.u,hn.trans he,?_,?_,?_,?_⟩⟩
  · intro f
    have ho := H.tail (F.test f)
    simp only [F,frame,Core.test_value,Core.test_derivative,← dirichlet_eq (hvol := hvol) R] at ho
    have ht := tail_constant (hvol := hvol) R H.Dᶜ C H.tail
    have hloc := global_from_cylinder p (F.eval f) H.measurable hc (exp_pos _).le (hE f)
      hsize hη ht (H.chain f) ho
    rw [Anchor.functional_test,Anchor.functional_test,← dirichlet_eq (hvol := hvol) R]
    exact hloc.trans (add_le_add (mul_le_mul_of_nonneg_right he (norm_nonneg _)) le_rfl)
  · intro f
    rw [Anchor.functional_test,Anchor.functional_test,← dirichlet_eq (hvol := hvol) R]
    exact (H.lower f).trans (mul_le_mul_of_nonneg_right (by linarith) (hE f))
  · have hV : 0 ≤ Pair.variance p.data.m p.data.n := by
      have := p.data.m0; have := p.data.n0
      unfold Pair.variance; positivity
    exact (plateau_error p _ H.flat).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hv hl 2) hV)
  · exact H.upper.trans (mul_le_mul_of_nonneg_right (by linarith) p.data.gate_pos.le)

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : Noise μ}

/-- Application to the projective chart. The finite-time representation and
the construction of the passages are separate mathematical obligations. -/
theorem projective_limit
    (hvol : K.vol = (volume : Measure Pose).restrict fundamental)
    (hK : SmoothKernel K) (D : Disintegration K B) (p : ι → Parameters K)
    {ρ : ℝ} {ε : ι → ℝ} (hc : 0 ≤ C) (hs : 0 < s) (hs' : s < π^2/8)
    (ht : Tendsto (fun i => (p i).T) l (𝓝[>] (0:ℝ)))
    (hr : Tendsto (fun i => (p i).tilt) l (𝓝 ρ))
    (he : Tendsto ε l (𝓝 0))
    (A : ∀ᶠ i in l, Nonempty (Passage hvol hK (p i) C (ε i) s)) :
    let F := fun i => frame hvol hK (p i)
    let gapT := fun i => gap (F i).evaluation (F i).derivative
    Tendsto (fun i => (p i).T ^ ((3:ℝ)/2) * exp (π^2/(8*(p i).T)) * gapT i)
      l (𝓝 (16*√(2*(π^2-4)/(π*(3*π^2-4))) * Real.cosh (π*ρ/2))) ∧
    ∀ᶠ i in l, 0 < gapT i ∧
      IsLeast (quotients (F i).evaluation (F i).derivative) (gapT i) ∧
      (∀ f, gapT i * integratedVariance ((F i).evaluation f) ≤ horizontal (F i).derivative f) ∧
      gapT i = lowValue (F i).evaluation 1 := by
  obtain ⟨hp,hm⟩ := both_masses D p ht hr
  obtain ⟨hl,hd⟩ := drift_limit D ht hr C
  have hδ : Tendsto (fun i => discrepancy C (ε i) (p i)) l (𝓝 0) := by
    simpa only [discrepancy,abs_zero,zero_add] using (he.abs.add hd).add (error_limit D p ht hr)
  apply Vision.projective hvol p (fun i => (p i).regular hvol hK) hs' ht hr hp hm hδ
  filter_upwards [A,exponential_budget hs ht C,
    hl.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/8))] with i hi hb hl'
  exact estimates_of_passage hi.some hc hb (le_of_lt hl')

end Lift
end Vision
end BridgeSpectrum

