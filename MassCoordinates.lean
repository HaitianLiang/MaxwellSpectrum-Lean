import MassMinimum

/-! Exact well readouts and an upper bound for the relaxed diagonal energy by the hard Dirichlet trace. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


open scoped RealInnerProductSpace
variable (hn : 3 ≤ n) {T r δ : ℝ} (ht : 0 < T)

def mark (i : Fin n) : Vertices n := (WithLp.equiv 2 _).symm (axis i)

theorem read_prescribed (hr : 0 < r) (i : Fin n) {x : formDomain hn T}
    (hv : prescribes hn r (axis i) x) :
    readWells hn ht r x = √((maxwellMeasure hn T).real (well r i)) • mark i := by
  haveI := maxwell_probability hn ht
  let m := (maxwellMeasure hn T).real (well r i)
  have hm : 0 < m := ENNReal.toReal_pos (well_mass_pos hn ht hr i).ne' (measure_ne_top _ _)
  apply PiLp.ext
  intro k
  have he : (maxwellMeasure hn T).real (well r k) = m :=
    congrArg ENNReal.toReal (well_mass_eq hn ht r k i)
  have hh : ⟪rawWell hn ht r k,inclusion hn T x⟫ = m * axis i k := by
    rw [raw_integral]
    refine Eq.trans (b := ∫ _z in well r k, axis i k ∂maxwellMeasure hn T)
      (setIntegral_congr_ae (well_meas hn r k) (hv k)) ?_
    rw [setIntegral_const,smul_eq_mul,he]
  change wellCoordinates hn ht r (inclusion hn T x) k = √m * axis i k
  rw [coordinates_apply,real_inner_comm,unitWell,real_inner_smul_left,hh,norm_raw,he,← mul_assoc]
  have h : (√m)⁻¹ * m = √m := by
    rw [← div_eq_inv_mul,div_eq_iff (Real.sqrt_pos.mpr hm).ne',← sq,Real.sq_sqrt hm.le]
  rw [h]

theorem mark_minimizer (hr : 0 < r) (hs : n*r^2 < 1/32)
    (h : Localizes hn T r δ) (hd : exp (-δ/T) ≤ 1/2) (i : Fin n) :
    ∃! x, minimalRead hn ht r (mark i) x := by
  haveI := maxwell_probability hn ht
  have hm : 0 < (maxwellMeasure hn T).real (well r i) :=
    ENNReal.toReal_pos (well_mass_pos hn ht hr i).ne' (measure_ne_top _ _)
  obtain ⟨x,hx⟩ := prescribed_trial hn (r := r) ht (by norm_num : (0:ℝ) < 1/4)
    (by norm_num) (by linarith) i
  apply exists_minimalRead hn ht h hd
  refine ⟨(√((maxwellMeasure hn T).real (well r i)))⁻¹ • x,?_⟩
  rw [map_smul,read_prescribed hn ht hr i hx,inv_smul_smul₀ (sqrt_pos.mpr hm).ne']

theorem minimal_upper (hr : 0 < r) (hs : n*r^2 < 1/32) (i : Fin n)
    {x : formDomain hn T} (hx : minimalRead hn ht r (mark i) x) :
    (maxwellMeasure hn T).real (well r i) * energy (inclusion hn T) x ≤
      traceEnergy hn T r (axis i) := by
  haveI := maxwell_probability hn ht
  let m := (maxwellMeasure hn T).real (well r i)
  have hm : 0 < m := ENNReal.toReal_pos (well_mass_pos hn ht hr i).ne' (measure_ne_top _ _)
  obtain ⟨v,hv⟩ := prescribed_trial hn (r := r) ht (by norm_num : (0:ℝ) < 1/4)
    (by norm_num) (by linarith) i
  refine le_csInf (show (traceSet hn T r (axis i)).Nonempty from ⟨_,v,hv,rfl⟩) ?_
  rintro _ ⟨w,hw,rfl⟩
  have he := hx.2 ((√m)⁻¹ • w) (by
    rw [map_smul,read_prescribed hn ht hr i hw,inv_smul_smul₀ (sqrt_pos.mpr hm).ne'])
  rw [← slots_sq hn ((√m)⁻¹ • w),map_smul,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,
    inv_pow,Real.sq_sqrt hm.le,slots_sq,← div_eq_inv_mul,le_div_iff₀ hm,mul_comm] at he
  exact he

theorem read_synthesis {v : Fin n → formDomain hn T}
    (hv : ∀ i, minimalRead hn ht r (mark i) (v i)) (a : Vertices n) :
    readWells hn ht r (synthesis v a) = a := by
  apply PiLp.ext
  intro j
  let p := PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin n => ℝ) j
  change p (readWells hn ht r (∑ i, a i • v i)) = _
  simp only [map_sum,map_smul,fun i => (hv i).1,smul_eq_mul]
  change (∑ i, a i * axis i j) = a j
  simp [axis]

theorem read_constant (r : ℝ) (i : Fin n) :
    readWells hn ht r (constantMode hn ht) i = massCoeff hn ht r :=
  (coordinates_apply hn ht r (unitMass hn ht) i).trans (mass_overlap hn ht r i)

end Roots
end MaxwellNetwork
