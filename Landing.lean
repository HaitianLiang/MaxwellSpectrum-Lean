import SlabError

/-! A weighted minimizing point in a slab, including the shift to the appropriate lift. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology
namespace BridgeSpectrum
namespace Vision
namespace Lift
namespace Trial
open Pair
open Sew Sew.Regularity
open scoped ENNReal

open Radial

variable {K : Kernel Pose} (p : Parameters K)

/-- A condition on the density only. On an angular interval in the designated
sector the line carries at least weight w divided by the loss parameter τ. -/
def landing (q : Point) (w τ a b : ℝ) (positive : Bool) : Prop :=
  ∃ l r : ℝ, ∃ n : ℤ, l < r ∧ Icc l r ⊆ Ico 0 π ∧
    (∀ x ∈ Icc l r, x+n*π ∈ Icc a b ∧ pose q x ∈ outsideᶜ ∧
      (pose q x ∈ sectorPlus p.angle ↔ positive = true)) ∧
    w ≤ τ * ∫ x in Icc l r, p.density (pose q x)

variable (f : smooth) (u v : ℝ) (hK : SmoothKernel K)
    {q : Point} {w τ a b : ℝ}

theorem along_nn (q : Point) : 0 ≤ alongCost p f u v q :=
  integral_nonneg fun _ => slab_nn _ _ _ _ _

theorem f_shift (q : Point) (x : ℝ) (n : ℤ) : f.val (pose q (x+n*π)) = f.val (pose q x) := by
  have h : Function.Periodic (fun x => f.val (pose q x)) π :=
    fun x => f.property.2.1 (pose q x)
  simpa only [zsmul_eq_mul] using h.zsmul n x

include hK

theorem choose_landing (hi : IntegrableOn (fun x => slabCost p f u v (pose q x)) (Ico 0 π))
    (ht : 0 ≤ τ) {s : Bool} (hl : landing p q w τ a b s) :
    ∃ y ∈ Icc a b, w*(f.val (pose q y)-(if s then u else v))^2 ≤ τ*alongCost p f u v q := by
  obtain ⟨l,r,n,hlr,hsub,hsec,hw⟩ := hl
  let F := fun x => (f.val (pose q x)-(if s then u else v))^2
  have hc : Continuous F :=
    (((test_C1 f).continuous.comp (pose_cont q)).sub continuous_const).pow 2
  obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hlr.le) hc.continuousOn
  refine ⟨x+n*π,(hsec x hx).1,?_⟩
  rw [f_shift]
  have hn : 0 ≤ F x := sq_nonneg _
  have hab : (∫ y in Icc l r, p.density (pose q y))*F x ≤ alongCost p f u v q := by
    rw [← integral_mul_const]
    have hint : IntegrableOn (fun y => p.density (pose q y)*F x) (Icc l r) :=
      (((p.weight hK).C1.continuous.comp (pose_cont q)).mul continuous_const).integrableOn_Icc
    have hi' := hi.mono_set hsub
    refine (setIntegral_mono_on hint hi' measurableSet_Icc ?_).trans
      (setIntegral_mono_set hi (Eventually.of_forall fun _ => slab_nn p f u v _) (Eventually.of_forall hsub))
    intro y hy
    obtain ⟨_,h₁,h₂⟩ := hsec y hy
    have he : targetMean p u v (pose q y) = if s then u else v := by
      by_cases h : s = true
      · simp [targetMean,h,h₂.mpr h]
      · simp [targetMean,h,mt h₂.mp h]
    rw [slabCost,residualSq,indicator_of_mem h₁,he]
    exact mul_le_mul_of_nonneg_left (hmin hy) (p.density_pos _).le
  exact (mul_le_mul_of_nonneg_right hw hn).trans ((mul_assoc _ _ _).le.trans
    (mul_le_mul_of_nonneg_left hab ht))

/-- Each choice is made on its own spatial fiber. Bounds below are pointwise,
so no measurable choice of the minimizing angles is needed. -/
theorem landing_pair (hi : IntegrableOn (fun x => slabCost p f u v (pose q x)) (Ico 0 π))
    (ht : 0 ≤ τ) {s : Bool} {x y : ℝ} (hxy : x < y)
    (hf : landing p q w τ a x s) (hg : landing p q w τ y b (!s)) :
    ∃ r t : ℝ, a ≤ r ∧ r < t ∧ t ≤ b ∧
      w*(f.val (pose q r)-(if s then u else v))^2 ≤ τ*alongCost p f u v q ∧
      w*(f.val (pose q t)-(if s then v else u))^2 ≤ τ*alongCost p f u v q := by
  obtain ⟨r,hr,h₁⟩ := choose_landing p f u v hK hi ht hf
  obtain ⟨t,ht',h₂⟩ := choose_landing p f u v hK hi ht hg
  refine ⟨r,t,hr.1,hr.2.trans_lt (hxy.trans_le ht'.1),ht'.2,h₁,?_⟩
  cases s <;> simpa using h₂

end Trial
end Lift
end Vision
end BridgeSpectrum
