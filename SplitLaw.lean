import BridgeIdent
import ShiftSemigroup

/-! Joint law of a bridge cut at any deterministic interior fraction. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology
namespace BridgeSpectrum
namespace Vision
namespace Lift
open Pair.Rotating
namespace Sew
open scoped ENNReal
namespace Cut
open Offset

open ProbabilityTheory
open scoped NNReal

structure Ratio where
  r : ℝ
  h : ℝ
  rp : 0 < r
  hp : 0 < h
  total : r+h = 1

variable (C : Ratio)
def L (s : ℝ) := if s ≤ C.r then s/C.r else 0
def R (s : ℝ) := if s ≤ C.r then 0 else (1-s)/C.h
def hat (s : ℝ) := (L C s + R C s)*√(C.r*C.h)

theorem lr_mem {s : ℝ} (hs : s ∈ unitTime) : L C s ∈ unitTime ∧ R C s ∈ unitTime := by
  unfold L R
  rcases hs with ⟨ha,hb⟩
  split
  · exact ⟨⟨div_nonneg ha C.rp.le, (div_le_one C.rp).mpr (by assumption)⟩, ⟨le_rfl,zero_le_one⟩⟩
  · exact ⟨⟨le_rfl,zero_le_one⟩,div_nonneg (sub_nonneg.mpr hb) C.hp.le,
      (div_le_one C.hp).mpr (by linarith [C.total])⟩

theorem split_block {s u : ℝ} (hs : s ∈ unitTime) (hu : u ∈ unitTime) :
    block s u = hat C s * hat C u + C.r*block (L C s) (L C u) + C.h*block (R C s) (R C u) := by
  have hr := C.rp
  have hh := C.hp
  have aux (x y : ℝ) (hx : x ∈ unitTime) (hy : y ∈ unitTime) (h : x ≤ y) :
      block x y = hat C x * hat C y + C.r*block (L C x) (L C y) + C.h*block (R C x) (R C y) := by
    unfold hat block L R
    rw [min_eq_left h,mul_mul_mul_comm,mul_self_sqrt (mul_nonneg hr.le hh.le)]
    by_cases ey : y ≤ C.r
    · rw [if_pos ey,if_pos (h.trans ey),if_pos ey,if_pos (h.trans ey),
        min_eq_left (div_le_div_of_nonneg_right h hr.le),min_self]
      field_simp
      rw [show C.h = 1-C.r by linarith [C.total]]; ring
    · by_cases ex : x ≤ C.r
      · rw [if_neg ey,if_pos ex,if_neg ey,if_pos ex,min_eq_right (div_nonneg hx.1 hr.le),
          min_eq_left (div_nonneg (sub_nonneg.mpr hy.2) hh.le)]
        field_simp; ring
      · rw [if_neg ey,if_neg ex,if_neg ey,if_neg ex,min_self,
          min_eq_right (div_le_div_of_nonneg_right (sub_le_sub_left h 1) hh.le)]
        field_simp
        rw [show C.r = 1-C.h by linarith [C.total]]; ring
  rcases le_total s u with h|h
  · exact aux _ _ hs hu h
  · have comm (x y : ℝ) : block x y = block y x := by unfold block; rw [min_comm,mul_comm]
    rw [comm s u,aux _ _ hu hs h,comm (L C u),comm (R C u),mul_comm (hat C u)]

variable {n : ℕ}

def scale (r : ℝ) (c : Fin n → ℝ) (i : Fin n) := √r*c i

theorem split_var (u c : Fin n → ℝ) (hu : ∀ i, u i ∈ unitTime) :
    pinVar u c = coord (hat C ∘ u) c ^ 2 +
      (pinVar (L C ∘ u) (scale C.r c) + pinVar (R C ∘ u) (scale C.h c)) := by
  simp only [pinVar,coord,sq,Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hb := split_block C (hu i) (hu j)
  unfold block at hb
  rw [hb]
  have e (r : ℝ) (hr : 0 < r) : scale r c i * scale r c j = r*(c i*c j) := by
    rw [scale,scale,mul_mul_mul_comm,mul_self_sqrt hr.le]
  simp only [Function.comp_apply,e _ C.rp,e _ C.hp]
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (B : PinnedGaussian μ)

def paste (z : ℝ × Ω × Ω) (u : ℝ) :=
  hat C u * z.1 + (√C.r * B.path z.2.1 (L C u) + √C.h * B.path z.2.2 (R C u))

theorem linear_paste (u c : Fin n → ℝ) (z : ℝ × Ω × Ω) :
    linearObs u c (paste C B z) = coord (hat C ∘ u) c * z.1 +
      (linearObs (L C ∘ u) (scale C.r c) (B.path z.2.1) + linearObs (R C ∘ u) (scale C.h c) (B.path z.2.2)) := by
  simp only [linearObs,coord,Finset.sum_mul,← Finset.sum_add_distrib,Function.comp_apply]
  apply Finset.sum_congr rfl
  intro i _
  unfold paste scale
  ring

def law (μ : Measure Ω) := stdLaw.prod (μ.prod μ)
instance [IsProbabilityMeasure μ] : IsProbabilityMeasure (law μ) := by unfold law; infer_instance

theorem paste_law [IsProbabilityMeasure μ] (hB : BridgeLaw B)
    (u c : Fin n → ℝ) (hu : ∀ i, u i ∈ unitTime) :
    ∃ v : ℝ≥0, (v:ℝ) = pinVar u c ∧
      (law μ).map (fun z => linearObs u c (paste C B z)) = gaussianReal 0 v := by
  obtain ⟨v,hv,h₁⟩ := hB n (L C ∘ u) (scale C.r c) (fun i => (lr_mem C (hu i)).1)
  obtain ⟨w,hw,h₂⟩ := hB n (R C ∘ u) (scale C.h c) (fun i => (lr_mem C (hu i)).2)
  have hh := sum_normal (linear_meas B _ _) (linear_meas B _ _) h₁ h₂
  let d := coord (hat C ∘ u) c
  have hz := gaussianReal_map_const_mul (μ := 0) (v := 1) d
  rw [mul_zero,mul_one] at hz
  have hm : Measurable (fun z : Ω × Ω =>
      linearObs (L C ∘ u) (scale C.r c) (B.path z.1) + linearObs (R C ∘ u) (scale C.h c) (B.path z.2)) :=
    ((linear_meas B _ _).comp measurable_fst).add ((linear_meas B _ _).comp measurable_snd)
  have h := sum_normal (m := stdLaw) (f := fun x => d*x) (by fun_prop) hm hz hh
  refine ⟨_,?_,Eq.trans (congrArg (Measure.map · (law μ)) (funext (linear_paste C B u c))) h⟩
  simp only [NNReal.coe_add,hv,hw]
  exact (split_var C u c hu).symm

end Cut
end Sew
end Lift
end Vision
end BridgeSpectrum
