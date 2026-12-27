import SewNormal

/-! Pinning a continuous standard Wiener process and reinstating an independent endpoint at all finite time sets. -/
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

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}

def linearObs (u c : Fin n → ℝ) (w : ℝ → ℝ) := ∑ i, c i * w (u i)
def coord (u c : Fin n → ℝ) := ∑ i, c i * u i
def brownVar (u c : Fin n → ℝ) := ∑ i, ∑ j, c i * c j * min (u i) (u j)
def pinVar (u c : Fin n → ℝ) := ∑ i, ∑ j, c i * c j * (min (u i) (u j) - u i * u j)

/-- Continuous Wiener motion on the unit interval specified by its finite-dimensional
laws. The scalar b is the coefficient of the endpoint at time one. -/
structure Wiener (μ : Measure Ω) where
  W : Ω → ℝ → ℝ
  joint : Measurable (Function.uncurry W)
  cont : ∀ ω, Continuous (W ω)
  start : ∀ ω, W ω 0 = 0
  finite : ∀ (n : ℕ) (u c : Fin n → ℝ), (∀ i, u i ∈ unitTime) → ∀ b : ℝ,
    ∃ v : ℝ≥0, (v:ℝ) = brownVar u c + 2*b*coord u c + b^2 ∧
      μ.map (fun ω => linearObs u c (W ω) + b * W ω 1) = gaussianReal 0 v

theorem pin_identity (u c : Fin n → ℝ) :
    pinVar u c = brownVar u c - coord u c ^ 2 := by
  unfold pinVar brownVar coord
  simp only [mul_sub,Finset.sum_sub_distrib,sq,Finset.sum_mul,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

variable (A : Wiener μ)

def fluctuation (ω : Ω) (s : ℝ) := A.W ω s - s*A.W ω 1

theorem fluctuation_joint : Measurable (Function.uncurry (fluctuation A)) :=
  A.joint.sub (measurable_snd.mul (A.joint.comp (measurable_fst.prodMk measurable_const)))

theorem fluctuation_law (u c : Fin n → ℝ) (hu : ∀ i, u i ∈ unitTime) :
    ∃ v : ℝ≥0, (v:ℝ) = pinVar u c ∧
      μ.map (fun ω => linearObs u c (fluctuation A ω)) = gaussianReal 0 v := by
  obtain ⟨v,hv,he⟩ := A.finite n u c hu (-coord u c)
  have h (ω : Ω) : linearObs u c (fluctuation A ω) =
      linearObs u c (A.W ω) + -coord u c * A.W ω 1 := by
    simp only [fluctuation,linearObs,coord,mul_sub,Finset.sum_sub_distrib,
      neg_mul,← sub_eq_add_neg,Finset.sum_mul,mul_assoc]
  refine ⟨v,?_,?_⟩
  · rw [hv,pin_identity]; ring
  · simp_rw [h,he]

def pinned : PinnedGaussian μ where
  path := fluctuation A
  joint := fluctuation_joint A
  cont := fun ω => (A.cont ω).sub (continuous_id.mul continuous_const)
  pin0 := by intro ω; simp [fluctuation,A.start]
  pin1 := by intro ω; simp [fluctuation]
  marginal := by
    intro s hs
    obtain ⟨v,hv,he⟩ := fluctuation_law A (fun _ : Fin 1 => s) (fun _ => 1) (fun _ => hs)
    simp [linearObs] at he
    simp [pinVar] at hv
    rw [he]
    congr 1
    ext
    change (v:ℝ) = s*(1-s)
    rw [hv]; ring

def stdLaw := gaussianReal 0 1
instance stdProbability : IsProbabilityMeasure stdLaw := by unfold stdLaw; infer_instance

def restore (B : PinnedGaussian μ) (z : ℝ × Ω) (s : ℝ) := B.path z.2 s + s*z.1

theorem restore_cont (B : PinnedGaussian μ) (z : ℝ × Ω) : Continuous (restore B z) :=
  (B.cont _).add (continuous_id.mul continuous_const)

theorem restore_joint (B : PinnedGaussian μ) : Measurable (Function.uncurry (restore B)) :=
  (B.joint.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).add
    (measurable_snd.mul (measurable_fst.comp measurable_fst))

theorem restore_end (B : PinnedGaussian μ) (z : ℝ × Ω) : restore B z 1 = z.1 := by
  simp [restore,B.pin1]


variable [IsProbabilityMeasure μ]

/-- The independent endpoint and the pinned process reconstruct the full Wiener
finite-dimensional distributions. This includes the endpoint at time one. -/
def reconstructed : Wiener (stdLaw.prod μ) where
  W := restore (pinned A)
  joint := restore_joint _
  cont := restore_cont _
  start := by intro z; simp [restore,(pinned A).pin0]
  finite := by
    intro k u c hu b
    obtain ⟨v,hv,he⟩ := fluctuation_law A u c hu
    let d := coord u c + b
    have hd := gaussianReal_map_const_mul (μ := 0) (v := 1) d
    rw [mul_zero] at hd
    have hm : Measurable (fun ω => linearObs u c (fluctuation A ω)) := by
      unfold linearObs
      exact Finset.measurable_sum _ (fun i _ =>
        measurable_const.mul ((pinned A).noise.at_time (u i)))
    have hr := sum_normal (m := stdLaw) (n := μ) (f := fun a => d*a)
      (g := fun ω => linearObs u c (fluctuation A ω)) (by fun_prop) hm hd he
    refine ⟨_,?_,Eq.trans (congrArg (Measure.map · (stdLaw.prod μ)) ?_) hr⟩
    · simp only [NNReal.coe_add,NNReal.coe_mul,NNReal.coe_one,hv,pin_identity]
      change d^2*1+(brownVar u c - coord u c ^ 2) = _
      unfold d
      ring
    · funext z
      rw [restore_end]
      simp only [linearObs,restore,mul_add,Finset.sum_add_distrib]
      change _ + _ + _ = (coord u c + b)*z.1 + ∑ i, c i * (pinned A).path z.2 (u i)
      simp only [coord,add_mul,Finset.sum_mul,mul_assoc]
      ring

end Sew

end Lift
end Vision
end BridgeSpectrum

