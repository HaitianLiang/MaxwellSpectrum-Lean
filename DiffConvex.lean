import DiffPoincare

/-! Canonical recovery near each well by Hilbert projection. The energy constraint is convex even for the relaxed graph. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


open scoped RealInnerProductSpace

theorem unique_nearest_zero {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
    [CompleteSpace D] {S : Set D} (hc : IsClosed S) (hv : Convex ℝ S) (hne : S.Nonempty) :
    ∃! x, x ∈ S ∧ ∀ y ∈ S, ‖x‖ ≤ ‖y‖ := by
  obtain ⟨x,hx,he⟩ := exists_norm_eq_iInf_of_complete_convex hne hc.isComplete hv 0
  have h (y : D) (hy : y ∈ S) : ‖x‖ ≤ ‖y‖ := by
    have hh := le_of_eq_of_le he (ciInf_le (show BddBelow (Set.range
      (fun w : S => ‖(0 : D) - w.val‖)) from ⟨0,by rintro _ ⟨w,rfl⟩; exact norm_nonneg _⟩)
        (⟨y,hy⟩ : S))
    simpa only [zero_sub,norm_neg] using hh
  refine ⟨x,⟨hx,h⟩,?_⟩
  rintro y ⟨hy,hy'⟩
  have hp := (norm_eq_iInf_iff_real_inner_le_zero hv hx).mp he y hy
  rw [zero_sub,inner_neg_left,inner_sub_right,real_inner_self_eq_norm_sq] at hp
  have hxy := le_antisymm (hy' _ hx) (h _ hy)
  have hz : ‖y-x‖^2 ≤ 0 := by
    rw [norm_sub_sq_real,real_inner_comm,hxy]
    linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (y-x)]))

variable (hn : 3 ≤ n) {T : ℝ} (ht : 0 < T)

def candidates (r ε A : ℝ) (i : Fin n) : Set (formDomain hn T) :=
  {x | ‖inclusion hn T x - unitWell hn ht r i‖ ≤ ε ∧ energy (inclusion hn T) x ≤ A}

theorem candidates_closed (r ε A : ℝ) (i : Fin n) : IsClosed (candidates hn ht r ε A i) :=
  (isClosed_le (by fun_prop : Continuous fun x => ‖inclusion hn T x - unitWell hn ht r i‖)
    continuous_const).inter
    (isClosed_le (show Continuous (energy (inclusion hn T)) by unfold energy; fun_prop)
      continuous_const)

theorem candidates_convex (r ε A : ℝ) (i : Fin n) : Convex ℝ (candidates hn ht r ε A i) := by
  intro x hx y hy a b ha hb hab
  constructor
  · have h := (convex_closedBall (unitWell hn ht r i) ε).linear_preimage
      (inclusion hn T).toLinearMap
    rw [← dist_eq_norm]
    exact h (show inclusion hn T x ∈ Metric.closedBall _ _ by
      rw [Metric.mem_closedBall,dist_eq_norm]; exact hx.1)
      (show inclusion hn T y ∈ Metric.closedBall _ _ by
        rw [Metric.mem_closedBall,dist_eq_norm]; exact hy.1) ha hb hab
  · let L := inclusion hn T
    have he : energy L (a • x + b • y) =
        a * energy L x + b * energy L y - a*b*energy L (x-y) := by
      simp only [energy,map_add,map_smul,map_sub,norm_add_sq_real,norm_sub_sq_real,
        norm_smul,real_inner_smul_left,real_inner_smul_right,mul_pow,Real.norm_eq_abs,sq_abs]
      rw [show b = 1-a by linarith]
      ring
    change energy L _ ≤ _
    rw [he]
    exact (sub_le_self _ (mul_nonneg (mul_nonneg ha hb) (energy_positive hn T (x-y)))).trans
      ((add_le_add (mul_le_mul_of_nonneg_left hx.2 ha) (mul_le_mul_of_nonneg_left hy.2 hb)).trans
        (by rw [← add_mul,hab,one_mul]))

end Roots
end MaxwellNetwork
