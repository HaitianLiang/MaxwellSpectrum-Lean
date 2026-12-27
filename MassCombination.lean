import MassBarrier

/-! Simultaneous upper bounds on the Rayleigh quotient of the full n-dimensional trial space. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


open scoped RealInnerProductSpace

variable (hn : 3 ≤ n) {T r ρ : ℝ} (ht : 0 < T)

theorem trial_read (hp : 0 < ρ) (hr : ρ < 1/2) (hs : n*r^2 < ρ^2/2)
    {v : Fin n → formDomain hn T}
    (hv : ∀ i, ⇑(inclusion hn T (v i)) =ᵐ[maxwellMeasure hn T] (fun x => plateau ρ i x.val))
    (a : Vertices n) (j : Fin n) :
    ⟪rawWell hn ht r j,inclusion hn T (synthesis v a)⟫ =
      a j * (maxwellMeasure hn T).real (well r j) := by
  haveI := maxwell_probability hn ht
  have h (i : Fin n) : ⟪rawWell hn ht r j,inclusion hn T (v i)⟫ =
      (maxwellMeasure hn T).real (well r j) * (if j=i then (1:ℝ) else 0) := by
    rw [raw_integral]
    refine Eq.trans (b := ∫ _x in well r j, (if j=i then (1:ℝ) else 0) ∂maxwellMeasure hn T)
      (setIntegral_congr_ae (well_meas hn r j) ?_) (by rw [setIntegral_const,smul_eq_mul])
    filter_upwards [hv i] with x hx
    exact fun hj => hx.trans (plateau_value (margin_pos hp hr) i j _ (well_bright hp hr hs j hj))
  change ⟪rawWell hn ht r j,inclusion hn T (∑ i, a i • v i)⟫ = _
  simp [map_sum,inner_sum,map_smul,real_inner_smul_right,h]

include ht in
theorem trial_control (hp : 0 < ρ) (hr : ρ < 1/2) (hs : n*r^2 < ρ^2/2)
    (hr₀ : 0 < r) (hr₁ : r ≤ 1/4) {v : Fin n → formDomain hn T}
    (hv : ∀ i, ⇑(inclusion hn T (v i)) =ᵐ[maxwellMeasure hn T] (fun x => plateau ρ i x.val))
    (a : Vertices n) (j : Fin n) :
    (maxwellMeasure hn T).real (well r j) * ‖a‖^2 ≤ ‖inclusion hn T (synthesis v a)‖^2 := by
  haveI := maxwell_probability hn ht
  let m := (maxwellMeasure hn T).real (well r j)
  have hm : 0 < m := ENNReal.toReal_pos (well_mass_pos hn ht hr₀ j).ne' (measure_ne_top _ _)
  let w := (synthesis v a).val
  have hw (i : Fin n) : scoreMap hn ht r w i = √m * a i := by
    have he : (maxwellMeasure hn T).real (well r i) = m :=
      congrArg ENNReal.toReal (well_mass_eq hn ht r i j)
    change wellCoordinates hn ht r (inclusion hn T (synthesis v a)) i = _
    rw [coordinates_apply,real_inner_comm,unitWell,real_inner_smul_left,
      trial_read hn ht hp hr hs hv,norm_raw,he]
    rw [← mul_assoc,mul_comm (√m)⁻¹,mul_assoc]
    have h : (√m)⁻¹ * m = √m := by
      rw [← div_eq_inv_mul,div_eq_iff (Real.sqrt_pos.mpr hm).ne',← sq,Real.sq_sqrt hm.le]
    rw [h,mul_comm]
  have h : ‖scoreMap hn ht r w‖^2 = m * ‖a‖^2 := by
    rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,mul_sum]
    simp only [hw,norm_mul,mul_pow,Real.norm_eq_abs,sq_abs,Real.sq_sqrt hm.le]
  have hl := residual_identity hn ht hr₀ hr₁ w
  rw [h] at hl
  exact sub_nonneg.mp (le_trans (sq_nonneg _) hl.le)

def horizontalSlots (T : ℝ) : formDomain hn T →ₗ[ℝ] PiLp 2 (fun _ : Dir n => Physical hn T) where
  toFun x := (WithLp.equiv 2 _).symm fun u => x.val (some u)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem slots_sq (x : formDomain hn T) :
    ‖horizontalSlots hn T x‖^2 = energy (inclusion hn T) x := by
  rw [PiLp.norm_sq_eq_of_L2,energy_formula]
  rfl

theorem combination_cost (v : Fin n → formDomain hn T) (a : Vertices n) :
    energy (inclusion hn T) (synthesis v a) ≤ ‖a‖^2 * ∑ i, energy (inclusion hn T) (v i) := by
  simp_rw [← slots_sq]
  change ‖horizontalSlots hn T (∑ i, a i • v i)‖^2 ≤ _
  rw [map_sum,PiLp.norm_sq_eq_of_L2 (x := a)]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _).trans ?_
  simp only [map_smul,norm_smul]
  exact sum_mul_sq_le_sq_mul_sq _ _ _

end Roots
end MaxwellNetwork
