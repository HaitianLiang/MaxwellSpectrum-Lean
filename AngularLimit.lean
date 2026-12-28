import CoreReduction
import RootLimit

/-! From the fixed-duration test estimates to a subexponential threshold
and the sharp logarithmic limit. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal RealInnerProductSpace
namespace MaxwellNetwork.Roots
open BridgeSpectrum
variable {n : ℕ}
namespace Angular
variable {d : ℕ}
open scoped Manifold ContDiff
variable {Q : Type*} [MetricSpace Q] [ChartedSpace (Coord d) Q] {ℓ T : ℝ}

open Averaging
variable {k : ℝ → ℝ}
def SubexpLoss (k : ℝ → ℝ) :=
  (∀ᶠ t in 𝓝[>] (0:ℝ), 1 ≤ k t) ∧
  Tendsto (fun t => t*log (k t)) (𝓝[>] 0) (𝓝 0)

theorem SubexpLoss.scaled (hk : SubexpLoss k) {a : ℝ} (ha : 0 < a) (p : ℕ) (b : ℝ) :
    Tendsto (fun t => t*log (a*k t^p*exp (b/t))) (𝓝[>] 0) (𝓝 b) := by
  have h0 : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h := ((h0.mul_const (log a)).add (hk.2.const_mul (p:ℝ))).add_const b
  rw [zero_mul,mul_zero,add_zero,zero_add] at h
  refine h.congr' ?_
  filter_upwards [hk.1,self_mem_nhdsWithin] with t ht ht'
  have hpos : 0 < t := ht'
  have hp : 0 < k t := lt_of_lt_of_le one_pos ht
  rw [log_mul (by positivity) (by positivity),log_mul ha.ne' (by positivity),log_pow,log_exp]
  field_simp
  ring

def threshold (n d : ℕ) (ℓ : ℝ) (k : ℝ → ℝ) (t : ℝ) := 4*(Averaging.loss n d ℓ*k t^2)
theorem subexp_threshold (hk : SubexpLoss k) : SubexpLoss (threshold n d ℓ k) := by
  have h : 1 ≤ Averaging.loss n d ℓ := loss_one
  constructor
  · filter_upwards [hk.1] with t ht
    unfold threshold
    nlinarith [one_le_mul_of_one_le_of_one_le h (show 1 ≤ k t^2 by nlinarith)]
  · have hh := hk.scaled (show 0 < 4*Averaging.loss n d ℓ by linarith) 2 0
    simpa [threshold,mul_assoc] using hh

variable (A : Cover Q d n ℓ) [CompactSpace Q] [IsManifold 𝓘(ℝ,Coord d) ∞ Q]
variable {D H : ℝ → Type*} [∀ t, NormedAddCommGroup (D t)] [∀ t, InnerProductSpace ℝ (D t)]
  [∀ t, CompleteSpace (D t)] [∀ t, NormedAddCommGroup (H t)] [∀ t, InnerProductSpace ℝ (H t)]
  (L : ∀ t, D t →L[ℝ] H t)

theorem bounds_eventually (hn : 2 ≤ n) (hl : 0 < ℓ) (hk : SubexpLoss k)
    (hA : ∀ᶠ t in 𝓝[>] (0:ℝ), Nonempty (Averaging A (L t) t (k t)))
    {u : ℝ} (hu : 0 < u) (hu' : u < ℓ^2/2) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ t in 𝓝[>] (0:ℝ),
      IsolatedCluster (L t) n (1 / threshold n d ℓ k t) ∧
      1 ≤ Averaging.loss n d ℓ ^ 2*k t^3*exp ((ℓ^2/2)/t)*lowValue (L t) 1 ∧
      lowValue (L t) 1 ≤ B*k t^2*exp (-u/t) := by
  obtain ⟨C,U,hC,hU⟩ := A.trial hl hu hu'
  have hc : 0 < Averaging.loss n d ℓ := lt_of_lt_of_le one_pos loss_one
  let a := 8*C*Averaging.loss n d ℓ
  have ha : 0 < a := by unfold a; positivity
  have hdec := MaxwellNetwork.Roots.decay (neg_neg_of_pos hu)
    (hk.1.mono fun t ht => show 0 < a*k t^4*exp (-u/t) from by
      have hh := lt_of_lt_of_le one_pos ht
      positivity) (hk.scaled ha 4 (-u))
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos),
    hk.1,hA,hU,hdec.eventually (gt_mem_nhds one_pos)] with t ht ht1 hkt hV hUt hsmall
  obtain ⟨V⟩ := hV
  have hp := lt_of_lt_of_le one_pos hkt
  apply V.fixed hn ht (le_of_lt ht1) hkt (V.recover_trial hC hkt U hUt)
  apply (lt_div_iff₀ (by positivity)).mpr
  change a*k t^4*exp (-u/t) < 1 at hsmall
  unfold a at hsmall
  linarith only [hsmall]

/-- The abstract reduction with an explicit spectral cutoff. -/
theorem spectral_reduction (hn : 2 ≤ n) (hl : 0 < ℓ) (hk : SubexpLoss k)
    (hA : ∀ᶠ t in 𝓝[>] (0:ℝ), Nonempty (Averaging A (L t) t (k t))) :
    SubexpLoss (threshold n d ℓ k) ∧
    (∀ᶠ t in 𝓝[>] (0:ℝ), IsolatedCluster (L t) n (1 / threshold n d ℓ k t)) ∧
    Tendsto (fun t => t*log (lowValue (L t) 1)) (𝓝[>] 0) (𝓝 (-(ℓ^2/2))) := by
  have he : 0 < ℓ^2/2 := by positivity
  have hc : 0 < Averaging.loss n d ℓ := lt_of_lt_of_le one_pos loss_one
  obtain ⟨u,hu,hu'⟩ := exists_between he
  obtain ⟨_,_,hb⟩ := bounds_eventually A L hn hl hk hA hu hu'
  refine ⟨subexp_threshold hk,hb.mono fun _ h => h.1,tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro r hr
    have h := (hk.scaled (pow_pos hc 2) 3 (ℓ^2/2)).neg
    filter_upwards [self_mem_nhdsWithin,hk.1,hb,h.eventually (lt_mem_nhds hr)] with t ht hkt hbt hrt
    have h0 : 0 < t := ht
    have h1 := lt_of_lt_of_le one_pos hkt
    have h2 := hbt.1.2.1
    have hh := log_nonneg hbt.2.1
    rw [log_mul (by positivity) h2.ne'] at hh
    exact lt_of_lt_of_le hrt (by nlinarith [mul_nonneg h0.le hh])
  · intro r hr
    obtain ⟨v,hv,hv'⟩ := exists_between (show max 0 (-r) < ℓ^2/2 by exact max_lt he (by linarith))
    obtain ⟨hv0,hvr⟩ := max_lt_iff.mp hv
    obtain ⟨B,hB,hb'⟩ := bounds_eventually A L hn hl hk hA hv0 hv'
    have h := hk.scaled hB 2 (-v)
    filter_upwards [self_mem_nhdsWithin,hb',h.eventually (gt_mem_nhds (show -v < r by linarith))]
      with t ht hbt hrt
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (log_le_log hbt.1.2.1 hbt.2.2)
      (show 0 < t from ht).le) hrt
end Angular
end MaxwellNetwork.Roots
