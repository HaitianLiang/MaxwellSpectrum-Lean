import SpeedLaw
import TreeLimit

/-! Finite Brownian observations and the deterministic step-function isometry. -/
noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal
namespace BridgeSpectrum
namespace Vision
namespace Lift
namespace Sew
namespace SpatialIto

def IsRow (P : (ℝ → ℝ) → ℝ) : Prop :=
  ∃ n : ℕ, ∃ u c : Fin n → ℝ, (∀ i, u i ∈ unitTime) ∧ ∀ w, P w = linearObs u c w

variable {P Q : (ℝ → ℝ) → ℝ}

theorem row_eval {a : ℝ} (ha : a ∈ unitTime) : IsRow (fun w => w a) :=
  ⟨1,fun _ => a,fun _ => 1,fun _ => ha,fun w => by simp [linearObs]⟩

theorem IsRow.add (hP : IsRow P) (hQ : IsRow Q) : IsRow (fun w => P w + Q w) := by
  obtain ⟨n,u,c,hu,h⟩ := hP
  obtain ⟨m,v,d,hv,k⟩ := hQ
  refine ⟨n+m,Fin.append u v,Fin.append c d,?_,fun w => ?_⟩
  · intro i
    cases i using Fin.addCases with
    | left j => simpa using hu j
    | right j => simpa using hv j
  · simp only [h,k]
    unfold linearObs
    rw [Fin.sum_univ_add]
    simp

theorem IsRow.smul (hP : IsRow P) (r : ℝ) : IsRow (fun w => r * P w) := by
  obtain ⟨n,u,c,hu,h⟩ := hP
  refine ⟨n,u,fun i => r*c i,hu,fun w => ?_⟩
  simp [h,linearObs,Finset.mul_sum,mul_assoc]

theorem IsRow.sub (hP : IsRow P) (hQ : IsRow Q) : IsRow (fun w => P w - Q w) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using hP.add (hQ.smul (-1))

def atom (s a : ℝ) : ℝ := if s ≤ a then 1 else 0

theorem atom_meas (a : ℝ) : Measurable (fun s => atom s a) :=
  Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const measurable_const

theorem atom_product {a b : ℝ} (ha : a ∈ unitTime) (hb : b ∈ unitTime) (c d : ℝ) :
    IntegrableOn (fun s => c * atom s a * (d * atom s b)) unitTime ∧
    (∫ s in unitTime, c * atom s a * (d * atom s b)) = c*d*min a b := by
  have h : (fun s => c * atom s a * (d * atom s b)) =
      (Iic (min a b)).indicator (fun _ => c*d) := by
    funext s
    by_cases ha' : s ≤ a <;> by_cases hb' : s ≤ b <;>
      simp [atom,Set.indicator,le_min_iff,ha',hb']
  rw [h]
  refine ⟨(integrable_const _).indicator measurableSet_Iic,?_⟩
  have he : unitTime ∩ Iic (min a b) = Icc 0 (min a b) := by
    ext s
    exact ⟨fun h => ⟨h.1.1,h.2⟩,
      fun h => ⟨⟨h.1,le_trans h.2 ((min_le_left _ _).trans ha.2)⟩,h.2⟩⟩
  rw [setIntegral_indicator measurableSet_Iic,he,setIntegral_const,
    Real.volume_real_Icc_of_le (le_min ha.1 hb.1),smul_eq_mul]
  ring

theorem row_energy {n : ℕ} {u : Fin n → ℝ} (hu : ∀ i, u i ∈ unitTime) (c : Fin n → ℝ) :
    (∫ s in unitTime, (linearObs u c (atom s))^2) = brownVar u c := by
  unfold linearObs brownVar
  simp only [sq,Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ fun j _ =>
    (atom_product (hu i) (hu j) (c i) (c j)).1)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finset_sum _ (fun j _ => (atom_product (hu i) (hu j) (c i) (c j)).1)]
  exact Finset.sum_congr rfl fun j _ => (atom_product (hu i) (hu j) (c i) (c j)).2

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (A : Wiener μ)

theorem row_gauss (hP : IsRow P) :
    ∃ v : ℝ≥0, (v:ℝ) = (∫ s in unitTime, (P (atom s))^2) ∧
      μ.map (fun ξ => P (A.W ξ)) = gaussianReal 0 v := by
  obtain ⟨n,u,c,hu,h⟩ := hP
  obtain ⟨v,hv,he⟩ := A.finite n u c hu 0
  exact ⟨v,by simp [h,row_energy hu]; simpa using hv,by simpa [h] using he⟩

theorem row_iso (hP : IsRow P) :
    Integrable (fun ξ => (P (A.W ξ))^2) μ ∧
    (∫ ξ, (P (A.W ξ))^2 ∂μ) = ∫ s in unitTime, (P (atom s))^2 := by
  obtain ⟨v,hv,he⟩ := row_gauss A hP
  obtain ⟨hi,hm⟩ := (Regularity.gauss_moments he).2.2
  exact ⟨hi,hm.trans hv⟩

end SpatialIto
end Sew
end Lift
end Vision
end BridgeSpectrum
