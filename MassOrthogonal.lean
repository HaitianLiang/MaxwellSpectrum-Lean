import MassCoordinates

/-! Orthogonality of minimizing gradients to the zero-average fiber and the variational comparison in both directions. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


open scoped RealInnerProductSpace

theorem norm_stationary {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    {x y : G} (h : ∀ t : ℝ, ‖x‖^2 ≤ ‖x + t • y‖^2) : ⟪x,y⟫ = 0 := by
  by_cases hy : y = 0
  · rw [hy,inner_zero_right]
  have hp := norm_pos_iff.mpr hy
  have he := h (-⟪x,y⟫ / ‖y‖^2)
  rw [norm_add_sq_real,real_inner_smul_right,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs] at he
  have hh : ‖x‖^2 ≤ ‖x‖^2 - ⟪x,y⟫^2 / ‖y‖^2 :=
    he.trans (le_of_eq (by field_simp; ring))
  have h' : ⟪x,y⟫^2 / ‖y‖^2 ≤ 0 := by linarith
  rw [div_le_iff₀ (by positivity),zero_mul] at h'
  exact sq_eq_zero_iff.mp (le_antisymm h' (sq_nonneg _))

variable (hn : 3 ≤ n) {T r δ : ℝ} (ht : 0 < T)

theorem minimal_orthogonal {a : Vertices n} {x y : formDomain hn T}
    (hx : minimalRead hn ht r a x) (hy : readWells hn ht r y = 0) :
    ⟪horizontalSlots hn T x,horizontalSlots hn T y⟫ = 0 := by
  apply norm_stationary
  intro t
  rw [← map_smul,← map_add,slots_sq,slots_sq]
  exact hx.2 _ (by rw [map_add,map_smul,hx.1,hy,smul_zero,add_zero])

theorem minimal_synthesis {v : Fin n → formDomain hn T}
    (hv : ∀ i, minimalRead hn ht r (mark i) (v i)) (a : Vertices n) :
    minimalRead hn ht r a (synthesis v a) := by
  let u := synthesis v a
  let A := horizontalSlots hn T
  refine ⟨read_synthesis hn ht hv a,?_⟩
  intro y hy
  have h₀ : readWells hn ht r (y-u) = 0 := by
    rw [map_sub,hy,read_synthesis hn ht hv a,sub_self]
  have h : ⟪A u,A (y-u)⟫ = 0 := by
    change ⟪A (∑ i, a i • v i),A (y-u)⟫ = 0
    rw [map_sum,sum_inner]
    exact sum_eq_zero fun i _ => by
      rw [map_smul,real_inner_smul_left,minimal_orthogonal hn ht (hv i) h₀,mul_zero]
  rw [map_sub,inner_sub_right,real_inner_self_eq_norm_sq] at h
  rw [← slots_sq,← slots_sq]
  change ‖A u‖^2 ≤ ‖A y‖^2
  have hp := sq_nonneg ‖A u - A y‖
  rw [norm_sub_sq_real] at hp
  linarith

theorem minimal_flat (hr : 0 < r) {v : Fin n → formDomain hn T}
    (hv : ∀ i, minimalRead hn ht r (mark i) (v i)) :
    energy (inclusion hn T) (∑ i, v i) = 0 := by
  let a : Vertices n := (WithLp.equiv 2 _).symm (fun _ => 1)
  have he : synthesis v a = ∑ i, v i := by
    change (∑ i, a i • v i) = _
    simp [show ∀ i, a i = 1 from fun _ => rfl]
  have h : readWells hn ht r ((massCoeff hn ht r)⁻¹ • constantMode hn ht) = a := by
    ext i
    rw [map_smul,PiLp.smul_apply,smul_eq_mul,read_constant,inv_mul_cancel₀ (overlap_pos hn ht hr).ne']
    rfl
  have hu := (minimal_synthesis hn ht hv a).2 _ h
  rw [he,← zero_add ((massCoeff hn ht r)⁻¹ • constantMode hn ht),add_constant_energy] at hu
  simpa [energy] using le_antisymm hu (by simpa [energy] using energy_positive hn T (∑ i, v i))

end Roots
end MaxwellNetwork
