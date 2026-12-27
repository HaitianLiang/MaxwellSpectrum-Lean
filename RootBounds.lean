import RootGraph

/-! Explicit bounds for every positive moving graph level by rescaling the trial vectors. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open BridgeSpectrum
variable {c T a A p P : ℝ} {d : Coord n} (hc : 0 < c)

def rescale (T : ℝ) (d : Coord n) : Vertices n →ₗ[ℝ] Vertices n where
  toFun x := (WithLp.equiv 2 (Fin n → ℝ)).symm fun i => x i / amp T d i
  map_add' := by
    intro x y; ext i
    change (x i + y i)/_ = x i / amp T d i + y i / amp T d i
    rw [add_div]
  map_smul' := by
    intro z x; ext i
    change (z*x i)/_ = z*(x i / amp T d i)
    ring

theorem rescale_inj (T : ℝ) (d : Coord n) : Function.Injective (rescale T d) := by
  intro x y h
  ext i
  have he : x i/amp T d i = y i/amp T d i := congrArg (fun z : Vertices n => z i) h
  exact (div_left_inj' (show amp T d i ≠ 0 from (exp_pos _).ne')).mp he

theorem mass_bounds (h : ∀ i, p ≤ (amp T d i)⁻¹ ^ 2 ∧ (amp T d i)⁻¹ ^ 2 ≤ P)
    (x : Vertices n) :
    p*‖x‖^2 ≤ ‖rescale T d x‖^2 ∧ ‖rescale T d x‖^2 ≤ P*‖x‖^2 := by
  have he (i) : rescale T d x i = (amp T d i)⁻¹ * x i := div_eq_inv_mul _ _
  simp only [PiLp.norm_sq_eq_of_L2,he,Real.norm_eq_abs,sq_abs,mul_pow,mul_sum]
  exact ⟨sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i).1 (sq_nonneg _),
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i).2 (sq_nonneg _)⟩

theorem energy_bounds (h : ∀ i j, a/2 ≤ conductance c T d i j ∧ conductance c T d i j ≤ A/2)
    (x : Vertices n) :
    completeForm n a (rescale T d x) ≤ (network hc T d).q x ∧
    (network hc T d).q x ≤ completeForm n A (rescale T d x) := by
  have he (r : ℝ) : completeForm n r (rescale T d x) =
      ∑ i, ∑ j, (r/2)*(x j/amp T d j-x i/amp T d i)^2 := by
    rw [completeForm,sum_comm]
    simp only [← mul_sum]
    change r * ((∑ i, ∑ j, (x j / amp T d j - x i / amp T d i)^2) / 2) = _
    ring
  rw [network_sum,he,he]
  exact ⟨sum_le_sum fun i _ => sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right (h i j).1 (sq_nonneg _),
    sum_le_sum fun i _ => sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right (h i j).2 (sq_nonneg _)⟩

theorem level_bounds {k : ℕ} (hk : 2 ≤ k) (hn : k ≤ n)
    (ha : 0 ≤ a) (hA : 0 ≤ A) (hp : 0 < p) (hP : 0 ≤ P)
    (hm : ∀ i, p ≤ (amp T d i)⁻¹ ^ 2 ∧ (amp T d i)⁻¹ ^ 2 ≤ P)
    (hg : ∀ i j, a/2 ≤ conductance c T d i j ∧ conductance c T d i j ≤ A/2) :
    n*a*p ≤ (network hc T d).gamma k ∧ (network hc T d).gamma k ≤ n*A*P := by
  constructor
  · refine le_csInf ⟨_,(network hc T d).trial hn⟩ ?_
    rintro r ⟨hr,U,hU,hb⟩
    have ht : r/p ∈ bounds LinearMap.id (completeForm n a) k := by
      refine ⟨by positivity,(rescale T d).comp U,(rescale_inj T d).comp hU,fun x => ?_⟩
      refine (energy_bounds hc hg (U x)).1.trans ((hb x).trans ?_)
      rw [LinearMap.id_apply,LinearMap.id_apply,LinearMap.comp_apply,div_mul_eq_mul_div,
        le_div_iff₀ hp]
      have he := mul_le_mul_of_nonneg_left (mass_bounds hm (U x)).1 hr
      linarith
    have hl := level_le ht
    rw [graph_level ha hk hn] at hl
    exact (le_div_iff₀ hp).mp hl
  · apply level_le
    refine ⟨by positivity,pad n k,pad_injective hn,fun x => ?_⟩
    have he := (energy_bounds hc hg (pad n k x)).2
    rw [complete_identity] at he
    refine he.trans ?_
    rw [LinearMap.id_apply]
    have h := mul_le_mul_of_nonneg_left (mass_bounds hm (pad n k x)).2
      (show 0 ≤ n*A by positivity)
    linarith [mul_nonneg hA (sq_nonneg (total n (rescale T d (pad n k x))))]

end Roots
end MaxwellNetwork
