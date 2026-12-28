import SignalModes

/-! Localization in the first *positive* eigenspace at the physical normalization. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal RealInnerProductSpace
namespace MaxwellNetwork.Roots
open BridgeSpectrum
variable {n : ℕ}

variable (hn : 3 ≤ n) {T r δ : ℝ} (ht : 0 < T) (hr : 0 < r) (hs : r ≤ 1/4)

def leakageFactor (T δ : ℝ) :=
  exp (-δ/T) + exp ((1/4-δ)/T) * lowValue (inclusion hn T) 1

theorem leakage_limit (hd : 0 < δ) :
    Tendsto (fun T => leakageFactor hn T δ) (𝓝[>] 0) (𝓝 0) := by
  have he := halfpower_decay 0 (neg_lt_zero.mpr hd)
  simp only [pow_zero,div_one] at he
  have h := slow_exponential hn (show 1/4-δ < 1/4 by linarith)
    (j := fun _ => 1) (Eventually.of_forall fun _ => show 1 < n by omega)
  simpa only [zero_add] using he.add h

set_option maxHeartbeats 1500000 in
theorem signal_recover (hg : 0 < physicalGap hn T)
    (he : ∀ j : Fin n, 0 < j.val → lowValue (inclusion hn T) j.val = physicalGap hn T)
    (hL : Localizes hn T r δ) (hq : leakageFactor hn T δ ≤ 1/2)
    {c : ℝ} (hc : 0 < c) (hb : exp ((1/4-δ)/T) * (n*c) ≤ 1/512)
    (C : Comparison (inclusion hn T).toLinearMap (energy (inclusion hn T))
      (completeForm n c) (1/8) (exp ((1/4-δ)/T)))
    (hC : ∀ x, C.P x = readWells hn ht r x)
    (a : Vertices n) (ha : ∑ i, a i = 0) :
    ∃ y, WeakMode (inclusion hn T) (physicalGap hn T) y ∧
      ‖inclusion hn T y - wellEmbedding hn ht hr hs (normalizedSignal a)‖ ≤
        √(2 * leakageFactor hn T δ * ‖normalizedSignal a‖^2) := by
  let L := inclusion hn T
  obtain ⟨B,h0,_,_⟩ := complete_band C (energy_positive hn T) hc (by omega) le_rfl
    (hb.trans (by norm_num))
  let F := B.family
  have hdim : Module.finrank ℝ (Vertices n) = n := by simp [Vertices]
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  have hgain : 0 < gain (1/8)*(n*c) :=
    mul_pos (gain_pos (by norm_num) (by norm_num)) (by positivity)
  have hsmall : 1/8 + √(exp ((1/4-δ)/T) * (gain (1/8)*(n*c))) ≤ 1/2 := by
    have hh := mul_le_mul_of_nonneg_right (gain_le_two (by norm_num) (le_rfl : (1:ℝ)/8 ≤ _))
      (show 0 ≤ exp ((1/4-δ)/T)*(n*c) by positivity)
    have hsq : √(exp ((1/4-δ)/T) * (gain (1/8)*(n*c))) ≤ 1/4 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
    linarith
  obtain ⟨u,hu⟩ := F.onto C hgain.le hdim hsmall (normalizedSignal a)
  let x := BridgeSpectrum.combine F.v u
  have hx : readWells hn ht r x = normalizedSignal a := (hC _).symm.trans hu
  let k : Fin n := ⟨0,by omega⟩
  have hk (i : Fin n) (hi : i ≠ k) : lowValue L i.val = physicalGap hn T :=
    he i (Nat.pos_of_ne_zero fun e => hi (Fin.ext e))
  have hfix := B.captures (constant_weak hn ht) (by positivity)
  have hOrth := step_centered hn ht hr hs a ha
  rw [← constant_value hn ht] at hOrth
  obtain ⟨y,hy,hy'⟩ := positive_signal F k h0 hk hg (constant_weak hn ht)
    (constant_nonzero hn ht) hfix hOrth u
  refine ⟨y,hy,hy'.trans (Real.le_sqrt_of_sq_le ?_)⟩
  have he' : energy L x ≤ lowValue L 1 * ‖L x‖^2 := by
    unfold x
    rw [F.energy_sum,combine_mass F.orth,Finset.mul_sum]
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [← gap_value hn ht]
    by_cases hi : i = k
    · subst i; exact h0.le.trans hg.le
    exact (hk i hi).le
  have hp : 0 < lowValue L 1 := by rw [← gap_value hn ht];exact hg
  have hm : ‖L x - wellEmbedding hn ht hr hs (normalizedSignal a)‖^2 =
      ‖L x‖^2 - ‖normalizedSignal a‖^2 := by
    rw [← hx];exact residual_identity hn ht hr hs x.val
  have hleft := localizes_domain hn ht hL x
  have hx' : scoreMap hn ht r x.val = normalizedSignal a := hx
  rw [hx'] at hleft
  refine response_fit (sq_nonneg ‖L x‖) ?_ hm ?_ hq
  · rw [hm,leakageFactor,add_mul,mul_assoc]
    exact hleft.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left he' (exp_pos _).le))
  exact add_nonneg (exp_pos _).le (mul_nonneg (exp_pos _).le hp.le)

include hr hs in
theorem signal_recover_eventually (hw : n*r^2 < 1/32) (hd : 0 < δ)
    (hl : ∀ᶠ T : ℝ in 𝓝[>] 0, Localizes hn T r δ) :
    ∀ᶠ T : ℝ in 𝓝[>] 0, ∀ ht : 0 < T, ∀ a : Vertices n, (∑ i, a i) = 0 →
      ∃ y, WeakMode (inclusion hn T) (physicalGap hn T) y ∧
        ‖inclusion hn T y - wellEmbedding hn ht hr hs (normalizedSignal a)‖ ≤
          √(2 * leakageFactor hn T δ * ‖normalizedSignal a‖^2) := by
  have hu := halfpower_decay 0 (neg_lt_zero.mpr hd)
  simp only [pow_zero,div_one] at hu
  filter_upwards [hl,(maxwell_continuous_spectrum hn).1,small_minimum hn hr hs hw hd,
    hu.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/512)),
    (leakage_limit hn hd).eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2))]
    with T hL hg hsmall hu' hq
  intro ht
  have hd' : exp (-δ/T) ≤ 1/512 := hu'
  obtain ⟨v,ho,hv⟩ := canonical_orbit hn ht hr hw hL (by linarith)
  let c := energy (inclusion hn T) (v (originIndex hn)) / ((n:ℝ)-1)
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hc : 0 < c := div_pos (mark_energy_pos hn ht hg.1 (hv _).1) (by linarith)
  have hb : exp ((1/4-δ)/T) * (n*c) ≤ 1/512 := hsmall ht _ (hv _)
  let C := canonicalComparison hn ht hr hs hL hd' hc hb ho hv rfl
  exact signal_recover hn ht hr hs hg.1 hg.2.1 hL hq hc hb C (fun _ => rfl)

end MaxwellNetwork.Roots
