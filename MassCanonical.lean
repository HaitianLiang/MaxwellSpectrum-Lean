import MassPermutation

/-! Converting a single localization estimate into a spectral comparison at the intrinsic conductance of constrained averages. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


variable (hn : 3 ≤ n) {T r δ c : ℝ} (ht : 0 < T)

theorem localized_approx (hr : 0 < r) (hs : r ≤ 1/4) (h : Localizes hn T r δ)
    (hd : exp (-δ/T) ≤ 1/512) (x : formDomain hn T) :
    ‖inclusion hn T x - wellEmbedding hn ht hr hs (readWells hn ht r x)‖ ≤
      (1/8) * ‖inclusion hn T x‖ + √(exp ((1/4-δ)/T) * energy (inclusion hn T) x) := by
  have hp := energy_positive hn T x
  apply le_of_sq_le_sq _ (by positivity)
  have he : ‖inclusion hn T x - wellEmbedding hn ht hr hs (readWells hn ht r x)‖^2 =
      ‖inclusion hn T x‖^2 - ‖scoreMap hn ht r x.val‖^2 := residual_identity hn ht hr hs x.val
  rw [he]
  refine (localizes_domain hn ht h x).trans ?_
  rw [add_sq,Real.sq_sqrt (by positivity)]
  linarith [mul_le_mul_of_nonneg_right hd (sq_nonneg ‖inclusion hn T x‖),
    sq_nonneg ‖inclusion hn T x‖,show 0 ≤ ‖inclusion hn T x‖ *
      √(exp ((1/4-δ)/T) * energy (inclusion hn T) x) by positivity]

theorem localized_recover (hr : 0 < r) (hs : r ≤ 1/4) (h : Localizes hn T r δ)
    (hd : exp (-δ/T) ≤ 1/512) (hc : 0 < c) (hb : exp ((1/4-δ)/T) * (n*c) ≤ 1/512)
    {x : formDomain hn T} {a : Vertices n} (hx : readWells hn ht r x = a)
    (he : energy (inclusion hn T) x = completeForm n c a) :
    ‖inclusion hn T x - wellEmbedding hn ht hr hs a‖ ≤ (1/8) * ‖a‖ := by
  have ha : scoreMap hn ht r x.val = a := hx
  have h' := localizes_domain hn ht h x
  rw [ha,he,complete_identity] at h'
  have hu : exp ((1/4-δ)/T) * (c * (n*‖a‖^2-(total n a)^2)) ≤ (1/512)*‖a‖^2 := by
    linarith [mul_le_mul_of_nonneg_right hb (sq_nonneg ‖a‖),
      show 0 ≤ exp ((1/4-δ)/T)*c*(total n a)^2 by positivity]
  have hm := mul_le_mul_of_nonneg_right hd (sq_nonneg ‖inclusion hn T x‖)
  have hl := residual_identity hn ht hr hs x.val
  rw [ha] at hl
  apply le_of_sq_le_sq _ (by positivity)
  change ‖valueMap hn T x.val - wellEmbedding hn ht hr hs a‖^2 ≤ _
  rw [hl,show valueMap hn T x.val = inclusion hn T x from rfl]
  linarith [sq_nonneg ‖a‖]

def canonicalComparison (hr : 0 < r) (hs : r ≤ 1/4) (h : Localizes hn T r δ)
    (hd : exp (-δ/T) ≤ 1/512) (hc : 0 < c) (hb : exp ((1/4-δ)/T) * (n*c) ≤ 1/512)
    {v : Fin n → formDomain hn T} (ho : trialOrbit hn ht v)
    (hv : ∀ i, minimalRead hn ht r (mark i) (v i))
    (he : c = energy (inclusion hn T) (v (originIndex hn)) / ((n:ℝ)-1)) :
    Comparison (inclusion hn T).toLinearMap (energy (inclusion hn T))
      (completeForm n c) (1/8) (exp ((1/4-δ)/T)) where
  P := (readWells hn ht r).toLinearMap
  I := synthesis v
  J := wellEmbedding hn ht hr hs
  incl := inclusion_inj hn T
  d0 := by norm_num
  b0 := exp_pos _
  approx := localized_approx hn ht hr hs h hd
  down := by
    intro x
    rw [he,← trial_exact hn ht ho (minimal_flat hn ht hr hv)]
    exact ((minimal_synthesis hn ht hv _).2 x rfl).trans
      (le_mul_of_one_le_left (energy_positive hn T x) (by norm_num))
  recover := fun a => localized_recover hn ht hr hs h hd hc hb (read_synthesis hn ht hv a)
    (by rw [he,trial_exact hn ht ho (minimal_flat hn ht hr hv)])
  up := by
    intro a
    rw [he,← trial_exact hn ht ho (minimal_flat hn ht hr hv)]
    exact le_mul_of_one_le_left (energy_positive hn T _) (by norm_num)

end Roots
end MaxwellNetwork
