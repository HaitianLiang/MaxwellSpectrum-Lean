import MassExtension

/-! A sharp one-sided comparison with all low variational levels of the actual continuous operator. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


open scoped RealInnerProductSpace
variable (hn : 3 ≤ n) {T r : ℝ}

theorem prescribed_norm (ht : 0 < T) (hr : 0 < r) (hr' : r ≤ 1/4)
    {u : formDomain hn T} {a : Vertices n} (hu : prescribes hn r (fun k => a k) u)
    (j : Fin n) :
    (maxwellMeasure hn T).real (well r j) * ‖a‖^2 ≤ ‖inclusion hn T u‖^2 := by
  haveI := maxwell_probability hn ht
  let m := (maxwellMeasure hn T).real (well r j)
  have hm : 0 < m := ENNReal.toReal_pos (well_mass_pos hn ht hr j).ne' (measure_ne_top _ _)
  have hw (i : Fin n) : scoreMap hn ht r u.val i = √m * a i := by
    have he : (maxwellMeasure hn T).real (well r i) = m :=
      congrArg ENNReal.toReal (well_mass_eq hn ht r i j)
    have h : ⟪rawWell hn ht r i,inclusion hn T u⟫ = m * a i := by
      rw [raw_integral]
      refine Eq.trans (b := ∫ _x in well r i, a i ∂maxwellMeasure hn T)
        (setIntegral_congr_ae (well_meas hn r i) (hu i)) ?_
      rw [setIntegral_const,smul_eq_mul,he]
    change wellCoordinates hn ht r (inclusion hn T u) i = _
    rw [coordinates_apply,real_inner_comm,unitWell,real_inner_smul_left,h,norm_raw,he,← mul_assoc]
    have hh : (√m)⁻¹ * m = √m := by
      rw [← div_eq_inv_mul,div_eq_iff (Real.sqrt_pos.mpr hm).ne',← sq,Real.sq_sqrt hm.le]
    rw [hh]
  have h : ‖scoreMap hn ht r u.val‖^2 = m * ‖a‖^2 := by
    rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,mul_sum]
    simp only [hw,norm_mul,mul_pow,Real.norm_eq_abs,sq_abs,Real.sqrt_sq,Real.sq_sqrt hm.le]
  have hl := residual_identity hn ht hr hr' u.val
  rw [h] at hl
  exact sub_nonneg.mp (le_trans (sq_nonneg _) hl.le)

theorem physical_trace_upper (ht : 0 < T) (hr : 0 < r) (hr' : r ≤ 1/4)
    (hs : n*r^2 < 1/32) {j : ℕ} (hj : j < n) (i : Fin n) :
    (maxwellMeasure hn T).real (well r i) * lowValue (inclusion hn T) j ≤
      n * traceConductance hn T r := by
  haveI := maxwell_probability hn ht
  let m := (maxwellMeasure hn T).real (well r i)
  have hm : 0 < m := ENNReal.toReal_pos (well_mass_pos hn ht hr i).ne' (measure_ne_top _ _)
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨v,hv,he⟩ := extension_space hn ht hs hε
  have h (a : Vertices n) : m * ‖a‖^2 ≤ ‖inclusion hn T (synthesis v a)‖^2 :=
    prescribed_norm hn ht hr hr' (prescribed_synthesis hn hv a) i
  have hi : Function.Injective (synthesis v) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro a ha
    by_contra hx
    have h' := h a
    rw [ha,map_zero,norm_zero,zero_pow (by decide : 2 ≠ 0)] at h'
    exact (not_le.mpr (mul_pos hm (pow_pos (norm_pos_iff.mpr hx) 2))) h'
  let c := n * traceConductance hn T r + ε
  have hp : 0 ≤ c/m := div_nonneg
    (add_nonneg (mul_nonneg (by positivity) (trace_conductance_nn hn ht hs)) hε.le) hm.le
  rw [mul_comm]
  apply (le_div_iff₀ hm).mp
  apply level_le
  refine ⟨hp,(synthesis v).comp (pad n (j+1)),hi.comp (pad_injective hj),?_⟩
  intro x
  let a := pad n (j+1) x
  refine (he a).trans ?_
  calc
    _ = c/m * (m * ‖a‖^2) := by unfold c; field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (h a) hp

theorem gap_trace_upper (ht : 0 < T) (hr : 0 < r) (hr' : r ≤ 1/4)
    (hs : n*r^2 < 1/32) (i : Fin n) :
    (maxwellMeasure hn T).real (well r i) * physicalGap hn T ≤
      level LinearMap.id (wellTrace hn T r) 2 := by
  rw [gap_value hn ht,trace_level hn ht hs le_rfl (by omega)]
  exact physical_trace_upper hn ht hr hr' hs (by omega) i

end Roots
end MaxwellNetwork
