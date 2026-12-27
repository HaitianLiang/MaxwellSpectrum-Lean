import WindClassical

/-! The angular gap is the largest rate for the original physical variance and horizontal derivative integrals, restricted to C¹ functions of angle alone. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


theorem windEnergy_real (hn : 3 ≤ n) {T : ℝ} (ht : 0 < T) {f : Torus n → ℝ} (hf : WindSmooth f) :
    windEnergy hn T f = ENNReal.ofReal (physicalEnergy hn T (fun z => f z.1)) := by
  have h : ContDiff ℝ 1 (f ∘ project) := hf
  have hc (i : Fin n) : Continuous ((fun a => windGradient hn f a i) ∘ project) := by
    simp only [Function.comp_def,windGradient_lift hn hf]
    exact (h.continuous_fderiv le_rfl).clm_apply continuous_const
  have hi (i : Fin n) : Integrable (fun x : State n => (windGradient hn f x.val.1 i)^2)
      (maxwellMeasure hn T) :=
    (wind_mem hn ht (f := fun a => windGradient hn f a i) (hc i)).integrable_sq
  have he (z : State n) : windFee hn f z.val.1 =
      ∑ i, ENNReal.ofReal ((windGradient hn f z.val.1 i)^2) :=
    ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _
  have hm (i : Fin n) : Measurable (fun x : State n =>
      ENNReal.ofReal ((windGradient hn f x.val.1 i)^2)) :=
    ((((h.continuous_fderiv le_rfl).clm_apply (continuous_const (y := ray i))).measurable.comp
      ((rep_meas _).comp measurable_subtype_coe.fst)).pow_const (2:ℕ)).ennreal_ofReal
  have h₀ (x : State n) (i : Fin n) :
      deriv (fun s => f (curve hn x (.inr i) s).1) 0 = 0 := by
    change deriv (fun _ : ℝ => f (project (liftState hn x.val).1)) (0:ℝ) = 0
    rw [deriv_const]
  have h₁ (x : State n) (i : Fin n) :
      deriv (fun s => f (curve hn x (.inl i) s).1) 0 = windGradient hn f x.val.1 i :=
    wind_component hn hf x i
  unfold windEnergy windObservable physicalEnergy
  simp_rw [he]
  rw [lintegral_finset_sum _ (fun i _ => hm i),Fintype.sum_sum_type]
  simp only [h₀,h₁,zero_pow (by decide : 2 ≠ 0),integral_zero,sum_const_zero,add_zero]
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => integral_nonneg fun _ => sq_nonneg _)]
  exact sum_congr rfl fun i _ => (ofReal_integral_eq_lintegral_ofReal (hi i)
    (ae_of_all _ fun _ => sq_nonneg _)).symm

def angularRates (hn : 3 ≤ n) (T : ℝ) :=
  {l : ℝ | ∀ f : Torus n → ℝ, WindSmooth f →
    l * physicalVariance hn T (fun z => f z.1) ≤ physicalEnergy hn T (fun z => f z.1)}

theorem angular_rates_iff (hn : 3 ≤ n) {T l : ℝ} (ht : 0 < T) (hl : 0 ≤ l) :
    l ∈ windRates hn T ↔ l ∈ angularRates hn T := by
  have hh (f : Torus n → ℝ) (hf : WindSmooth f) :
      ENNReal.ofReal l * windOsc hn T f ≤ 2 * windEnergy hn T f ↔
      l * physicalVariance hn T (fun z => f z.1) ≤ physicalEnergy hn T (fun z => f z.1) := by
    have he : 0 ≤ physicalEnergy hn T (fun z => f z.1) :=
      sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
    rw [windOsc_real hn ht hf,windEnergy_real hn ht hf,← ENNReal.ofReal_mul hl,
      ← ENNReal.ofReal_ofNat (n := 2),← ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_le_ofReal_iff (by positivity),mul_left_comm]
    constructor <;> intro h <;> linarith
  exact ⟨fun h f hf => (hh f hf).mp (h.2 f hf),fun h => ⟨hl,fun f hf => (hh f hf).mpr (h f hf)⟩⟩

theorem angular_closed (hn : 3 ≤ n) (T : ℝ) : IsClosed (angularRates hn T) := by
  unfold angularRates
  simp_rw [Set.setOf_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_le (continuous_id.mul continuous_const) continuous_const

theorem angular_optimal (hn : 3 ≤ n) :
    ∀ᶠ T : ℝ in 𝓝[>] 0, 0 < angularGap hn T ∧ IsGreatest (angularRates hn T) (angularGap hn T) := by
  filter_upwards [self_mem_nhdsWithin,wind_bdd hn,angularGap_positive hn] with T ht hb hp
  have hc : IsClosed (windRates hn T) := by
    have h : windRates hn T = Set.Ici 0 ∩ angularRates hn T := by
      ext l
      exact ⟨fun hl => ⟨hl.1,(angular_rates_iff hn ht hl.1).mp hl⟩,
        fun hl => (angular_rates_iff hn ht hl.1).mpr hl.2⟩
    rw [h]
    exact isClosed_Ici.inter (angular_closed hn T)
  refine ⟨hp,(angular_rates_iff hn ht hp.le).mp (hc.csSup_mem ⟨_,wind_zero hn T⟩ hb),?_⟩
  intro l hl
  by_cases h : 0 ≤ l
  · exact le_csSup hb ((angular_rates_iff hn ht h).mpr hl)
  exact (le_of_not_ge h).trans hp.le

theorem angular_end_to_end (hn : 3 ≤ n) :
    (∀ᶠ T : ℝ in 𝓝[>] 0, 0 < angularGap hn T ∧
      IsGreatest {l : ℝ | ∀ f : Torus n → ℝ, ContDiff ℝ 1 (f ∘ project) →
        l * physicalVariance hn T (fun z => f z.1) ≤ physicalEnergy hn T (fun z => f z.1)}
        (angularGap hn T)) ∧
    Tendsto (fun T => T * log (angularGap hn T)) (𝓝[>] 0) (𝓝 (-(1/4))) :=
  ⟨angular_optimal hn,angularGap_log hn⟩

end Roots
end MaxwellNetwork
