import FiberRule

/-! Convert a lower profile on the rescaled gate into the capped line conductance, for either gate. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology
namespace BridgeSpectrum
namespace Vision
namespace Lift
namespace Trial
open Pair
open Sew Sew.Regularity
open scoped ENNReal

open Pair.Rotating

def ctr (i : Bool) (t r : ℝ) := if i then π/2 else -(t*r)
def place (i : Bool) (t : ℝ) (y : Point) : Point :=
  if i then (t*y.2,√t*y.1) else (√t*y.1,t*y.2)

variable {K : Kernel Pose} (p : Parameters K) (hK : SmoothKernel K)
    (i : Bool) (y : Point) {δ γ η : ℝ}

def flowWeight (δ : ℝ) (q : Point) :=
  if i then bandHalf p (allowance p δ slack) q else bandZero p (allowance p δ slack) q

def scaledWeight (δ : ℝ) :=
  intensity p * p.T * flowWeight p i δ (place i p.T y)

def signalAt (v : ℝ) :=
  intensity p * p.density (pose (place i p.T y) (ctr i p.T p.tilt-p.T*v))

def dominates (γ η : ℝ) : Prop :=
  ∀ v : ℝ, |p.T*v| ≤ π/3 → (1+8*η)*γ ≤ wide η v * signalAt p i y v

theorem profile_of_dominates {a b : ℝ} (h : dominates p i y γ η)
    (hx : ∀ x ∈ Icc a b, |ctr i p.T p.tilt-x| ≤ π/3) :
    lineProfile p (place i p.T y) γ η (ctr i p.T p.tilt) a b := by
  intro x hz
  let d := ctr i p.T p.tilt
  have he : p.T*((d-x)/p.T) = d-x := mul_div_cancel₀ _ p.time.ne'
  have hh := h ((d-x)/p.T) (by rw [he]; exact hx x hz)
  unfold signalAt at hh
  rw [he,show ctr i p.T p.tilt-(d-x) = x from sub_sub_cancel _ _] at hh
  exact hh

theorem capped_lower {τ a b l r m n : ℝ} {q : Point} (hq : q ∈ inside)
    (h₁ : γ ≤ intensity p * p.T * (resistance p q a b)⁻¹)
    (h₂ : γ ≤ intensity p * p.T * (τ * slabMass p l r q))
    (h₃ : γ ≤ intensity p * p.T * (τ * slabMass p m n q)) :
    γ ≤ intensity p * p.T * capped p τ a b l r m n q := by
  have hh := (mul_pos (intensity_pos p) p.time).le
  rw [capped,indicator_of_mem hq,mul_min_of_nonneg _ _ hh,mul_min_of_nonneg _ _ hh]
  exact le_min h₁ (le_min h₂ h₃)

include hK in
theorem weight_lower (hδ : 0 < δ) (he : 0 < η) (hg : 0 ≤ γ)
    (h : dominates p i y γ η) (hq : place i p.T y ∈ inside) (hr : |p.T*p.tilt| ≤ π/24)
    (hu : 16/δ^2 ≤ exp (slack/p.T)*p.T) : γ ≤ scaledWeight p i y δ := by
  rcases abs_le.mp hr with ⟨hr₁,hr₂⟩
  cases i
  · have hc := profile_of_dominates p false y (a := -(π/4)) (b := π/4) h (by
      rintro x ⟨hx,hy⟩
      simp only [ctr,Bool.false_eq_true,if_false,abs_le]
      constructor <;> linarith [pi_pos])
    apply capped_lower p hq (profile_resistance p hK he zero_range hc)
    · apply profile_window p hK he hg hc hδ hu (by linarith [pi_gt_three]) (-1)
      rintro x ⟨hx,hy⟩
      simp only [ctr,Bool.false_eq_true,if_false,Int.cast_neg,Int.cast_one,mem_Icc]
      exact ⟨⟨by linarith,by linarith⟩,le_trans (by linarith) (le_abs_self _)⟩
    · apply profile_window p hK he hg hc hδ hu (by linarith [pi_gt_three]) 0
      rintro x ⟨hx,hy⟩
      simp only [ctr,Bool.false_eq_true,if_false,Int.cast_zero,zero_mul,add_zero,mem_Icc]
      exact ⟨⟨by linarith,by linarith⟩,le_trans (by linarith) (neg_le_abs _)⟩
  · have hc := profile_of_dominates p true y (a := π/4) (b := 3*π/4) h (by
      rintro x ⟨hx,hy⟩
      simp only [ctr,if_true,abs_le]
      constructor <;> linarith [pi_pos])
    apply capped_lower p hq (profile_resistance p hK he half_range hc)
    · apply profile_window p hK he hg hc hδ hu (by linarith [pi_gt_three]) 0
      rintro x ⟨hx,hy⟩
      simp only [ctr,if_true,Int.cast_zero,zero_mul,add_zero,mem_Icc]
      exact ⟨⟨by linarith,by linarith⟩,le_trans (by linarith) (le_abs_self _)⟩
    · apply profile_window p hK he hg hc hδ hu (by linarith [pi_gt_three]) 0
      rintro x ⟨hx,hy⟩
      simp only [ctr,if_true,Int.cast_zero,zero_mul,add_zero,mem_Icc]
      exact ⟨⟨by linarith,by linarith⟩,le_trans (by linarith) (neg_le_abs _)⟩

end Trial
end Lift
end Vision
end BridgeSpectrum
