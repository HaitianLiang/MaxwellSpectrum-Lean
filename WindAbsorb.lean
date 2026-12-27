import WindReverse

/-! Uniform absorption of all dimension-dependent polynomial losses. The criterion is stated directly on physical test functions. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


def windAllowance (hn : 3 ≤ n) (T δ : ℝ) (f : Full n → ℝ) :=
  ENNReal.ofReal (exp (-δ/T)) * ENNReal.ofReal (secondMoment hn T f) +
  ENNReal.ofReal (exp ((1/4-δ)/T)) * ENNReal.ofReal (physicalEnergy hn T f)

def SpatialOscillation (hn : 3 ≤ n) (T δ : ℝ) :=
  ∀ f, testClass f → windSpatial hn T f ≤ windAllowance hn T δ f

theorem wind_iff (hn : 3 ≤ n) (T r δ : ℝ) :
    Localizes hn T r δ ↔ ∀ f, testClass f → windResidual hn T r f ≤ windAllowance hn T δ f := by
  unfold Localizes
  apply forall_congr'
  intro f
  have hm : 0 ≤ secondMoment hn T f := integral_nonneg fun _ => sq_nonneg _
  have he : 0 ≤ physicalEnergy hn T f :=
    sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  rw [windResidual,windAllowance,← ENNReal.ofReal_mul (exp_pos _).le,
    ← ENNReal.ofReal_mul (exp_pos _).le,← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)]

theorem wind_absorb {C V : ℝ≥0∞} (hc : C < ⊤) (hp : 0 < V) (hv : V < ⊤)
    (d : ℕ) {x y : ℝ} (h : x < y) :
    ∀ᶠ T : ℝ in 𝓝[>] 0, C * ENNReal.ofReal (exp (x/T)) ≤
      V * ENNReal.ofReal (T/2)^d * ENNReal.ofReal (exp (y/T)) := by
  have hh := (halfpower_decay d (sub_neg.mpr h)).const_mul C.toReal
  rw [mul_zero] at hh
  filter_upwards [self_mem_nhdsWithin,hh.eventually (ge_mem_nhds (ENNReal.toReal_pos hp.ne' hv.ne))]
    with T ht he
  have ht' : 0 < T := ht
  change C.toReal * (exp ((x-y)/T) / (T/2)^d) ≤ V.toReal at he
  rw [← mul_div_assoc,div_le_iff₀ (by positivity),sub_div,Real.exp_sub,← mul_div_assoc,
    div_le_iff₀ (exp_pos _)] at he
  have ha := ENNReal.ofReal_le_ofReal he
  rwa [ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hc.ne,
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hv.ne,ENNReal.ofReal_pow (by positivity)] at ha

theorem wind_absorb_both (hn : 3 ≤ n) {C V : ℝ≥0∞} (hc : C < ⊤) (hp : 0 < V)
    (hv : V < ⊤) (d : ℕ) {δ ε : ℝ} (h : ε < δ) :
    ∀ᶠ T : ℝ in 𝓝[>] 0, ∀ f : Full n → ℝ,
      C * windAllowance hn T δ f ≤ V * ENNReal.ofReal (T/2)^d * windAllowance hn T ε f := by
  filter_upwards [wind_absorb hc hp hv d (neg_lt_neg h),
    wind_absorb hc hp hv d (sub_lt_sub_left h (1/4))] with T ha hb
  intro f
  unfold windAllowance
  rw [mul_add,mul_add (V * _),← mul_assoc C,← mul_assoc C,
    ← mul_assoc (V * _),← mul_assoc (V * _)]
  exact add_le_add (mul_le_mul_right' ha _) (mul_le_mul_right' hb _)

theorem wind_allowance_mono (hn : 3 ≤ n) {T δ ε : ℝ} (ht : 0 < T) (h : ε ≤ δ) (f : Full n → ℝ) :
    windAllowance hn T δ f ≤ windAllowance hn T ε f := by
  refine add_le_add (mul_le_mul_right' ?_ _) (mul_le_mul_right' ?_ _)
  · exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg h) ht.le))
  · exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr
      (div_le_div_of_nonneg_right (sub_le_sub_left h (1/4)) ht.le))

end Roots
end MaxwellNetwork
