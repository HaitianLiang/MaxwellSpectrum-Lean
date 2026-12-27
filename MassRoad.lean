import MassSlow

/-! The full angular segment is covered by two short action sublevels. The radius is uniform in the path parameter. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


open Metric

def route (i j : Fin n) (s : ℝ) := halfRay i + s • (halfRay j - halfRay i)

theorem route_sum (i j : Fin n) (s : ℝ) : ∑ k, route i j s k = 0 := by
  simp only [route,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,sum_add_distrib,
    ← mul_sum,sum_sub_distrib,half_sum,sub_zero,mul_zero,add_zero]

theorem route_flip (i j : Fin n) (s : ℝ) : route i j s = route j i (1-s) := by
  unfold route
  module

theorem route_cost {i j : Fin n} (hij : i ≠ j) (s : ℝ) :
    lengthSq (route i j s) + lengthSq (ray i - route i j s) = actionMin n + s^2 := by
  have he : route i j s - halfway (ray i) = s • halfRoot j i := by
    have hr : halfRay j - halfRay i = halfRoot j i := by
      ext k
      simp only [halfRay,halfRoot,ray,root,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      ring
    change halfRay i + s • (halfRay j - halfRay i) - halfRay i = _
    rw [hr,add_sub_cancel_left]
  have h (z : Coord n) : lengthSq (s • z) = s^2 * lengthSq z := by
    simp only [lengthSq,Pi.smul_apply,smul_eq_mul,mul_pow,← mul_sum]
  rw [len_mid,he,h,root_length hij.symm,ray_length,actionMin]
  ring

def routeCost (i j k : Fin n) (p : Coord n × ℝ) :=
  lengthSq (p.1 + route i j p.2) + lengthSq (ray k - (p.1 + route i j p.2))

theorem route_tube {i j : Fin n} (hij : i ≠ j) {H : ℝ} (hH : actionMin n + 1/4 < H) :
    ∃ r : ℝ, 0 < r ∧ ∀ s ∈ Set.Icc (0:ℝ) 1, ∃ k : Fin n,
      ∀ x ∈ ball (0:Coord n) r, routeCost i j k (x,s) ≤ H := by
  have hu {a b : Fin n} (hab : a ≠ b) : ∃ u ∈ 𝓝 (0:Coord n),
      ∀ s ∈ Set.Icc (0:ℝ) (1/2), ∀ x ∈ u, routeCost a b a (x,s) ≤ H := by
    have hc : Continuous (routeCost a b a) := by unfold routeCost lengthSq route; fun_prop
    have hs : ({0} : Set (Coord n)) ×ˢ Set.Icc (0:ℝ) (1/2) ⊆ {p | routeCost a b a p < H} := by
      rintro ⟨x,s⟩ ⟨hx,hl,hr⟩
      change x = 0 at hx
      change (0:ℝ) ≤ s at hl
      change s ≤ 1/2 at hr
      change routeCost a b a (x,s) < H
      simp only [routeCost,hx,zero_add,route_cost hab]
      nlinarith
    obtain ⟨u,v,ho,_,hm,hn,h⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc
      (isOpen_lt hc continuous_const) hs
    exact ⟨u,ho.mem_nhds (hm rfl),fun s hs x hx => le_of_lt (h (a := (x,s)) ⟨hx,hn hs⟩)⟩
  obtain ⟨u,hu',h₁⟩ := hu hij
  obtain ⟨v,hv',h₂⟩ := hu hij.symm
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp (inter_mem hu' hv')
  refine ⟨r,hr,?_⟩
  rintro s ⟨hl,hr⟩
  rcases le_total s (1/2) with hs|hs
  · exact ⟨i,fun x hx => h₁ s ⟨hl,hs⟩ x (h hx).1⟩
  refine ⟨j,fun x hx => ?_⟩
  simp only [routeCost,route_flip i j]
  exact h₂ (1-s) ⟨by linarith,by linarith⟩ x (h hx).2

end Roots
end MaxwellNetwork
