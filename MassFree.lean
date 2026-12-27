import MassRelax

/-! A lower bound for unrestricted functions, comparing to arbitrary constant boundary values on two wells. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


open Metric

theorem free_normalized (hn : 3 ≤ n) {T η l r H d a b : ℝ}
    (ht : 0 < T) (hu : speed n (T/2) ≤ 1) (he : 0 < η) (he' : η ≤ 1)
    (hs : T/2 ≤ η) (ha : l = (1-η)*actionMin n)
    (hc' : ∀ k : Fin n, ∀ x ∈ ball (0:Coord n) d,
      lengthSq (x+halfRay k) + lengthSq (ray k - (x+halfRay k)) ≤ H-1/4)
    {i j : Fin n} (hr : d ≤ r)
    (hc : ∀ s ∈ Set.Icc (0:ℝ) 1, ∃ k : Fin n, ∀ x ∈ ball (0:Coord n) d, routeCost i j k (x,s) ≤ H)
    (v : formDomain hn T) {w : Physical hn T} (hi : boundaryData hn r i a w)
    (hj : boundaryData hn r j b w) :
    passageBase n d * ((T/2)^spatialDim n * exp ((l-H)/T)) * (a-b)^2 ≤
      18 * (angularLoss n η).toReal * (energy (inclusion hn T) v + discount T * ‖inclusion hn T v - w‖^2) := by
  have h := relaxed_trace_form hn ht hu he he' hs ha hc' hr hc v hi hj
  rw [channelCeiling,ENNReal.toReal_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (exp_pos _).le,mul_left_comm _ ((a-b)^2)] at h
  have h₁ := (mul_le_mul_of_nonneg_left (passage_factor (d := d) (H := H)
    hn ht (hs.trans he')) (sq_nonneg (a-b))).trans h
  have hp := ENNReal.toReal_pos (prefloor_pos n (half_pos ht)).ne' (prefloor_finite n _).ne
  apply le_of_mul_le_mul_left _ (mul_pos hp (exp_pos (-l/T)))
  rw [show (l-H)/T = -H/T - (-l/T) by ring,Real.exp_sub]
  convert h₁ using 1
  · field_simp
    ring
  · ring

theorem free_exponential (hn : 3 ≤ n) {r u : ℝ} (hr : 0 < r) (hu : 1/4 < u)
    {i j : Fin n} (hij : i ≠ j) :
    ∀ᶠ T : ℝ in 𝓝[>] 0, ∀ (v : formDomain hn T) (w : Physical hn T) (a b : ℝ),
      boundaryData hn r i a w → boundaryData hn r j b w →
      exp (-u/T) * (a-b)^2 ≤ (energy (inclusion hn T) v + discount T * ‖inclusion hn T v - w‖^2) := by
  have hp : 0 < actionMin n := by unfold actionMin; linarith [(reciprocal hn).2]
  obtain ⟨H,hH,hH'⟩ := exists_between (show actionMin n + 1/4 < actionMin n + u by linarith)
  obtain ⟨d,hd,hc⟩ := route_tube hij hH
  obtain ⟨e,he₀,hcent⟩ := center_cost hH
  let D := min d (min r e)
  have hD : 0 < D := lt_min hd (lt_min hr he₀)
  obtain ⟨l,hl,hl'⟩ := exists_between (show max 0 (H-u) < actionMin n from
    max_lt hp (by linarith))
  let η := (actionMin n-l)/actionMin n
  have he : 0 < η := div_pos (sub_pos.mpr hl') hp
  have he' : η ≤ 1 := (div_le_iff₀ hp).mpr (by linarith [le_max_left (0:ℝ) (H-u)])
  have ha : l = (1-η)*actionMin n := by unfold η; field_simp
  let K := 18 * (angularLoss n η).toReal + 1
  have hK : 0 < K := by unfold K; positivity
  have h := (halfpower_decay (spatialDim n) (show -u - (l-H) < 0 by
    linarith [le_max_right (0:ℝ) (H-u)])).const_mul K
  rw [mul_zero] at h
  filter_upwards [short_time_speed (n := n) he,h.eventually (ge_mem_nhds (passage_base_pos (n := n) hD))]
    with T hT hL
  obtain ⟨ht,hs,hs'⟩ := hT
  have hcost : ∀ s ∈ Set.Icc (0:ℝ) 1, ∃ k : Fin n,
      ∀ x ∈ ball (0:Coord n) D, routeCost i j k (x,s) ≤ H := by
    intro s hs
    obtain ⟨k,hk⟩ := hc s hs
    exact ⟨k,fun x hx => hk x (ball_subset_ball (min_le_left _ _) hx)⟩
  intro v w a b hi hj
  have hdr : D ≤ r := (min_le_right _ _).trans (min_le_left _ _)
  have hde : D ≤ e := (min_le_right _ _).trans (min_le_right _ _)
  have h₁ := free_normalized hn ht hs' he he' hs ha
    (fun k x hx => hcent k x (ball_subset_ball hde hx)) hdr hcost v hi hj
  have hnon : 0 ≤ energy (inclusion hn T) v + discount T * ‖inclusion hn T v - w‖^2 :=
    add_nonneg (energy_positive hn T v) (mul_nonneg (exp_pos _).le (sq_nonneg _))
  have h₂ : K * exp (-u/T) ≤ passageBase n D * ((T/2)^spatialDim n * exp ((l-H)/T)) := by
    change K * (exp ((-u-(l-H))/T) / (T/2)^spatialDim n) ≤ passageBase n D at hL
    rw [sub_div,exp_sub,← div_mul_eq_div_div,← mul_div_assoc,div_le_iff₀ (by positivity),
      mul_comm (exp _)] at hL
    exact hL
  apply le_of_mul_le_mul_left _ hK
  rw [← mul_assoc]
  exact ((mul_le_mul_of_nonneg_right h₂ (sq_nonneg _)).trans h₁).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hnon)

end Roots
end MaxwellNetwork
