import ArcLeg

/-! One pair of opposite transports for all coordinates of a pinned leg. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree

open Pair.Rotating Regularity


theorem arc_couple (hn : 3 ≤ n) {t : ℝ} (ht : 0 < t) (hu : t ≤ 1)
    (b : Bool) (e : Coord n) (x : Cover n) (s : ℝ) (u : Dir n) :
    ∃ A : ArcMove (batch n), A.fee ≤ 2*pulseSize x.2 ∧
    ∀ᵐ w ∂batch n, let K := arcBill n t s (pulseSize x.2) (arcTotal hn t b e x w)
    K ≤ 1 → ∀ j, ArcWeight (arcAtom hn t b e x w j)
      (arcAtom hn t b e (runField x s u) (A.step (s/√t) w) j)
      (arcAtom hn t b e (runField x (-s) u) (A.step (-(s/√t)) w) j) K := by
  have hr := pulseSize_ge hn x.2
  have hg (y : Coord n) : ∀ᵐ w ∂batch n, ∀ j, good (arcMatrix hn t b e y w j) :=
    pinned_good hn ht _ _
  cases u with
  | inr i =>
    refine ⟨arcStatic _,by change 0 ≤ _; linarith,?_⟩
    filter_upwards [hg x.1] with w hw
    intro K hk j
    have hv : (field (0,axis i) x.1 j).1^2+(field (0,axis i) x.1 j).2^2 ≤ 1 := by
      simp only [field,axis]
      split
      · simp only [one_mul,cos_sq_add_sin_sq,le_refl]
      · norm_num
    exact arc_block_space (hw j) (block_trace hn t _ _ w j) ht (x.2 j) _ s hv
      (arc_component hn ht hu b e x w hw s j).2
  | inl i =>
    obtain ⟨m,hm,hm'⟩ := arc_scale hr
    obtain ⟨A,ha,h⟩ := arc_paths ht b e x.1 i m s
    refine ⟨A,by linarith,?_⟩
    filter_upwards [hg x.1,A.full (s/√t) (hg (x.1+s • ray i)),
      A.full (-(s/√t)) (hg (x.1+(-s) • ray i)),h] with w hw hw₁ hw₂ hw₃
    intro K hk j
    have H := arc_block_angle (arc_pin_cont ..) (arc_pin_cont ..) (arc_pin_cont ..)
      (arc_phase_cont m b i j s) (hw₃ j) (by rw [pinned_phase_eq hn];exact hw j)
      (by rw [pinned_phase_eq hn];exact hw₁ j) (by rw [pinned_phase_eq hn];exact hw₂ j) ht (x.2 j) hk
    simp only [pinned_phase_eq hn] at H
    refine H (le_trans ?_ (arc_component hn ht hu b e x w hw s j).1)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (arc_phase_cost hn hr hm b i j s) (by norm_num))
      (add_nonneg zero_le_one (pulseAction_nn ht (hw j) (block_trace hn _ _ _ _ _) _))

theorem arc_weight_prod {x y z : Fin n → ℝ≥0∞} {K : ℝ} (h : ∀ j, ArcWeight (x j) (y j) (z j) K) :
    ArcWeight (∏ j, x j) (∏ j, y j) (∏ j, z j) (n*K) := by
  unfold ArcWeight at h
  have hh := prod_le_prod' (s := Finset.univ) (fun j _ => h j)
  rw [prod_mul_distrib,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,Finset.prod_pow,
    ← ENNReal.ofReal_pow (exp_pos _).le,← Real.exp_nat_mul,mul_neg] at hh
  exact hh

end Roots
end MaxwellNetwork
