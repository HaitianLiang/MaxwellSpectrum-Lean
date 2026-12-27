import DriftControl

/-! The work of a controlled horizontal velocity is estimated by the original sum of squared derivatives, including the quotient change of lift. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


def driftSlot (hn : 3 ≤ n) (f : Full n → ℝ) (u : Dir n) (z : Full n) :=
  liftedEntry f (liftState hn z) (some u)

def driftFee (hn : 3 ≤ n) (f : Full n → ℝ) (z : Full n) :=
  ENNReal.ofReal (∑ u, (driftSlot hn f u z)^2)

theorem driftSlot_lift (hn : 3 ≤ n) {f : Full n → ℝ} (hf : testClass f)
    (u : Dir n) (z : Cover n) :
    driftSlot hn f u (quotientPoint z) = liftedEntry f z (some u) := by
  have h (x : Cover n) :
      deriv (fun s => f (quotientPoint (runField x s u))) 0 = liftedEntry f x (some u) := by
    have hh : HasDerivAt (fun s : ℝ => x + s • tangent x u) (tangent x u) 0 := by
      simpa using (((hasDerivAt_id' (0:ℝ)).smul_const (tangent x u)).const_add x)
    have hd := ((hf.1.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 hh).deriv
    simp only [run_line,liftedEntry]
    simpa only [Function.comp_def,zero_smul,add_zero] using hd
  unfold driftSlot
  rw [← h,← h]
  simp_rw [run_respects (liftState_spec hn (quotientPoint z))]

theorem driftFee_meas (hn : 3 ≤ n) {f : Full n → ℝ} (hf : testClass f) :
    Measurable (driftFee hn f) :=
  (Finset.measurable_sum _ fun u _ =>
    (((entry_cont hf (some u)).measurable.comp (liftState_meas hn)).pow_const (2:ℕ))).ennreal_ofReal

theorem driftFee_integral (hn : 3 ≤ n) {T : ℝ} (ht : 0 < T) {f : Full n → ℝ} (hf : testClass f) :
    (∫⁻ z, driftFee hn f z.val ∂maxwellMeasure hn T) = ENNReal.ofReal (physicalEnergy hn T f) := by
  let G (u : Dir n) (z : State n) := driftSlot hn f u z.val ^ 2
  have hi (u) : Integrable (G u) (maxwellMeasure hn T) := by
    have h := (entry_mem hn ht hf (some u)).integrable_sq
    simp_rw [lifted_eq hn hf] at h
    exact h
  let F (z : State n) := ∑ u, G u z
  have hh : Integrable F (maxwellMeasure hn T) := integrable_finset_sum _ fun i _ => hi i
  have he : (∫ z, F z ∂maxwellMeasure hn T) = physicalEnergy hn T f := by
    unfold F
    rw [integral_finset_sum _ fun i _ => hi i]
    refine sum_congr rfl fun u _ => integral_congr_ae (ae_of_all _ fun z => ?_)
    exact congrArg (fun v : ℝ => v^2) (lifted_eq hn hf (some u) z).symm
  rw [← he,ofReal_integral_eq_lintegral_ofReal hh
    (ae_of_all _ fun z => sum_nonneg fun _ _ => sq_nonneg _)]
  rfl

def Steerable (z v : Cover n) :=
  ∃ a : Dir n → ℝ, (∀ u, |a u| ≤ 1) ∧ v = ∑ u, a u • tangent z u

def driftDim (n : ℕ) : ℝ≥0∞ := Fintype.card (Dir n)

theorem drift_work (hn : 3 ≤ n) {f : Full n → ℝ} (hf : testClass f)
    (z v : Cover n) (hv : Steerable z v) :
    ENNReal.ofReal ((fderiv ℝ (f ∘ quotientPoint) z v)^2) ≤ driftDim n * driftFee hn f (quotientPoint z) := by
  obtain ⟨a,ha,rfl⟩ := hv
  let g := fun u => driftSlot hn f u (quotientPoint z)
  have h : (∑ u, (a u)^2) ≤ (Fintype.card (Dir n) : ℝ) := by
    have hh := sum_le_sum (s := Finset.univ) (fun i _ => (sq_le_one_iff_abs_le_one _).mpr (ha i))
    simpa using hh
  have he : fderiv ℝ (f ∘ quotientPoint) z (∑ u, a u • tangent z u) = ∑ u, a u * g u := by
    simp only [g,driftSlot_lift hn hf,liftedEntry,map_sum,map_smul,smul_eq_mul]
  rw [he,driftDim,driftFee,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal ((sum_mul_sq_le_sq_mul_sq _ a g).trans
    (mul_le_mul_of_nonneg_right h (sum_nonneg fun _ _ => sq_nonneg _)))

theorem steer_angle (z : Cover n) {b : Coord n} (hb : ∑ i, b i = 0)
    (ha : ∀ i, |b i| ≤ 1) : Steerable z (b,0) := by
  refine ⟨Sum.elim b (fun _ => 0),by rintro (i|i) <;> simp [ha i],?_⟩
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,zero_smul,sum_const_zero,add_zero,tangent]
  apply Prod.ext
  · simp [Prod.fst_sum,decompose_rays b hb]
  · simp [Prod.snd_sum]

theorem steer_space (z : Cover n) {a : Coord n} (ha : ∀ i, |a i| ≤ 1) :
    Steerable z (0,field (0,a) z.1) := by
  refine ⟨Sum.elim (fun _ => 0) a,by rintro (i|i) <;> simp [ha i],?_⟩
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,zero_smul,sum_const_zero,zero_add,tangent]
  ext <;> simp [Prod.fst_sum,Prod.snd_sum,field,axis,sum_apply,ite_mul,mul_ite]

end Roots
end MaxwellNetwork
