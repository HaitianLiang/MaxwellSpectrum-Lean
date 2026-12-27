import WindPatch

/-! Application of the product estimate to all physical test functions and to their full set of angular derivatives. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


open Metric

def windSlice (f : Full n → ℝ) (q : Space n) (a : Torus n) := f (a,q)

theorem windSlice_smooth {f : Full n → ℝ} (hf : testClass f) (q : Space n) :
    WindSmooth (windSlice f q) := by
  have h : ContDiff ℝ 1 (f ∘ quotientPoint) := hf.1.of_le (by simp)
  have hu : ContDiff ℝ 1 (fun x : Coord n => (x,q)) := contDiff_id.prodMk contDiff_const
  exact h.comp hu

theorem windSlice_grad (hn : 3 ≤ n) {f : Full n → ℝ} (hf : testClass f)
    (q : Space n) (a : Torus n) (i : Fin n) :
    windGradient hn (windSlice f q) a i = raySlope hn f i (a,q) := by
  let z := liftState hn (a,q)
  let y := representative (originIndex hn) a
  have h : HasDerivAt (fun s : ℝ => z + s • tangent z (.inl i)) (tangent z (.inl i)) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const (tangent z (.inl i))).const_add z
  have hh : HasDerivAt (fun s : ℝ => y + s • ray i) (ray i) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const (ray i)).const_add y
  have hc : ContDiff ℝ 1 (windSlice f q ∘ project) := windSlice_smooth hf q
  have h₁ := ((hf.1.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 h).deriv
  have h₂ := ((hc.differentiable le_rfl _).hasFDerivAt.comp_hasDerivAt 0 hh).deriv
  simp only [Function.comp_def,zero_smul,add_zero] at h₁ h₂
  refine h₂.symm.trans (Eq.trans ?_ h₁)
  congr 1
  funext s
  change f (project (y+s • ray i),q) = f (project (y+s • ray i),q + s • (0 : Space n))
  rw [smul_zero,add_zero]

def windFees (hn : 3 ≤ n) (f : Full n → ℝ) (z : Full n) :=
  ∑ i, slopeFee hn f i z

theorem windFees_meas (hn : 3 ≤ n) {f : Full n → ℝ} (hf : testClass f) :
    Measurable (windFees hn f) := Finset.measurable_sum _ fun i _ => slope_meas hn hf i

theorem windSlice_energy_eq (hn : 3 ≤ n) (T : ℝ) {f : Full n → ℝ} (hf : testClass f) (q : Space n) :
    windEnergy hn T (windSlice f q) = windObservable hn T (fun a => windFees hn f (a,q)) := by
  unfold windEnergy
  congr 1
  funext a
  rw [windFee,lengthSq,ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  simp only [windSlice_grad hn hf,windFees,slopeFee]

theorem windSlice_energy (hn : 3 ≤ n) {T : ℝ} (ht : 0 < T) (hu : T/2 ≤ 1) (hv : speed n (T/2) ≤ 1)
    {f : Full n → ℝ} (hf : testClass f) :
    (∫⁻ q in ball (0:Space n) (T/2), windEnergy hn T (windSlice f q)) ≤
      windPatchConst n * (n * ENNReal.ofReal (physicalEnergy hn T f)) := by
  simp_rw [windSlice_energy_eq hn T hf]
  refine (wind_patch hn ht hu hv (windFees_meas hn hf)).trans (mul_le_mul_left' ?_ _)
  unfold windFees
  have hm (i) : Measurable (fun z : State n => slopeFee hn f i z.val) :=
    (slope_meas hn hf i).comp measurable_subtype_coe
  rw [lintegral_finset_sum _ (fun i _ => hm i)]
  have h := sum_le_sum (s := Finset.univ) fun i _ => slope_fee hn ht hf i
  rwa [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h

theorem windSlice_norm (hn : 3 ≤ n) {T : ℝ} (ht : 0 < T) (hu : T/2 ≤ 1) (hv : speed n (T/2) ≤ 1)
    {f : Full n → ℝ} (hf : testClass f) :
    (∫⁻ q in ball (0:Space n) (T/2), windNorm hn T (windSlice f q)) ≤
      windPatchConst n * ENNReal.ofReal (secondMoment hn T f) := by
  have hm : Integrable (fun z => (f z.val)^2) (maxwellMeasure hn T) :=
    (entry_mem hn ht hf none).integrable_sq
  rw [secondMoment,ofReal_integral_eq_lintegral_ofReal hm (ae_of_all _ fun _ => sq_nonneg _)]
  exact wind_patch hn ht hu hv (g := fun z => ENNReal.ofReal ((f z)^2))
    (((full_test_meas hn hf).pow_const (2:ℕ)).ennreal_ofReal)

end Roots
end MaxwellNetwork
