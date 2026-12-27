import WienerPin
import SewPath

/-! Covariance across the two half intervals and the full joint law of the pasted path. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology
namespace BridgeSpectrum
namespace Vision
namespace Lift
open Pair.Rotating

namespace Sew
open scoped ENNReal

open ProbabilityTheory
open scoped NNReal

def L (s : ℝ) := if s ≤ 1/2 then 2*s else 0
def R (s : ℝ) := if s ≤ 1/2 then 0 else 2-2*s
def hat (s : ℝ) := L s + R s

theorem lr_mem {s : ℝ} (hs : s ∈ unitTime) : L s ∈ unitTime ∧ R s ∈ unitTime := by
  unfold L R
  rcases hs with ⟨ha,hb⟩
  split <;> constructor <;> constructor <;> linarith

def block (s u : ℝ) := min s u - s*u
theorem split_block {s u : ℝ} (hs : s ∈ unitTime) (hu : u ∈ unitTime) :
    block s u = hat s * hat u/4 + block (L s) (L u)/2 + block (R s) (R u)/2 := by
  have aux (x y : ℝ) (hx : x ∈ unitTime) (hy : y ∈ unitTime) (h : x ≤ y) :
      block x y = hat x * hat y/4 + block (L x) (L y)/2 + block (R x) (R y)/2 := by
    rcases hx with ⟨hx,hx'⟩
    rcases hy with ⟨hy,hy'⟩
    unfold hat block L R
    rw [min_eq_left h]
    split_ifs <;> simp only [min_def] <;> split_ifs <;> first | ring1 | linarith
  rcases le_total s u with h|h
  · exact aux _ _ hs hu h
  · have comm (x y : ℝ) : block x y = block y x := by unfold block; rw [min_comm,mul_comm]
    rw [comm s u,aux _ _ hu hs h,comm (L u),comm (R u),mul_comm (hat u)]

variable {n : ℕ}

def halfC (c : Fin n → ℝ) (i : Fin n) := √(1/2)*c i

theorem split_var (u c : Fin n → ℝ) (hu : ∀ i, u i ∈ unitTime) :
    pinVar u c = coord (hat ∘ u) c ^ 2 * (1/4) +
      (pinVar (L ∘ u) (halfC c) + pinVar (R ∘ u) (halfC c)) := by
  simp only [pinVar,coord,sq,Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hb := split_block (hu i) (hu j)
  unfold block at hb
  rw [hb]
  have e : halfC c i * halfC c j = 1/2*(c i*c j) := by
    rw [halfC,halfC,mul_mul_mul_comm,mul_self_sqrt (by norm_num)]
  simp only [Function.comp_apply,e]
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (B : PinnedGaussian μ)

theorem linear_paste (u c : Fin n → ℝ) (z : ℝ × Ω × Ω) :
    linearObs u c (paste B z) = coord (hat ∘ u) c * z.1 +
      (linearObs (L ∘ u) (halfC c) (B.path z.2.1) + linearObs (R ∘ u) (halfC c) (B.path z.2.2)) := by
  simp only [linearObs,coord,Finset.sum_mul,← Finset.sum_add_distrib,Function.comp_apply]
  apply Finset.sum_congr rfl
  intro i _
  unfold paste half halfC hat L R
  split <;> simp only [B.pin0] <;> ring

def BridgeLaw (B : PinnedGaussian μ) : Prop :=
  ∀ (n : ℕ) (u c : Fin n → ℝ), (∀ i, u i ∈ unitTime) →
    ∃ v : ℝ≥0, (v:ℝ) = pinVar u c ∧
      μ.map (fun ω => linearObs u c (B.path ω)) = gaussianReal 0 v

theorem pinned_law (A : Wiener μ) : BridgeLaw (pinned A) :=
  fun _ u c hu => fluctuation_law A u c hu

theorem linear_meas (u c : Fin n → ℝ) : Measurable (fun ω => linearObs u c (B.path ω)) :=
  Finset.measurable_sum _ (fun i _ => measurable_const.mul (B.noise.at_time (u i)))


theorem joined_law [IsProbabilityMeasure μ] (hB : BridgeLaw B) : BridgeLaw (joined B) := by
  intro k u c hu
  obtain ⟨v,hv,h₁⟩ := hB k (L ∘ u) (halfC c) (fun i => (lr_mem (hu i)).1)
  obtain ⟨w,hw,h₂⟩ := hB k (R ∘ u) (halfC c) (fun i => (lr_mem (hu i)).2)
  have hh := sum_normal (linear_meas B _ _) (linear_meas B _ _) h₁ h₂
  let d := coord (hat ∘ u) c
  have hz := gaussianReal_map_const_mul (μ := 0) (v := 1/4) d
  rw [mul_zero] at hz
  have hm : Measurable (fun z : Ω × Ω =>
      linearObs (L ∘ u) (halfC c) (B.path z.1) + linearObs (R ∘ u) (halfC c) (B.path z.2)) :=
    ((linear_meas B _ _).comp measurable_fst).add ((linear_meas B _ _).comp measurable_snd)
  have h := sum_normal (m := midLaw) (f := fun x => d*x) (by fun_prop) hm hz hh
  refine ⟨_,?_,Eq.trans (congrArg (Measure.map · (space μ)) (funext (linear_paste B u c))) h⟩
  simp only [NNReal.coe_add,NNReal.coe_mul,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat,hv,hw]
  exact (split_var u c hu).symm

end Sew

end Lift
end Vision
end BridgeSpectrum

