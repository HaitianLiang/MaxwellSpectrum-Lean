import MassComparison

/-! Endpoint penalties carry a smaller action than the interior derivative. Separating their integrals keeps this exponential improvement. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree

open Metric

def pathSlope (hn : 3 ≤ n) (f : Full n → ℝ) (i j : Fin n) (z : Full n) :=
  slopeFee hn f i z + slopeFee hn f j z

theorem split_traverse (hn : 3 ≤ n) {r : ℝ} {f : Full n → ℝ} (hf : testClass f)
    (i j : Fin n) (a b : ℝ) {x : Coord n} (hx : x ∈ ball 0 r) (q : Space n) :
    ENNReal.ofReal ((a-b)^2) ≤ (3:ℝ≥0∞) *
      (boxFee r f i a (quotientPoint (x+halfRay i,q)) +
       boxFee r f j b (quotientPoint (x+halfRay j,q)) +
       ∫⁻ s in Set.Icc (0:ℝ) 1, pathSlope hn f i j (quotientPoint (passage i j x q s))) := by
  let z := passage i j x q
  let u := fun k s => liftedEntry f (z s) (some (.inl k))
  let v := fun s => (u j s - u i s)/2
  have hc : Continuous z := by unfold z passage route; fun_prop
  have hu (k) : Continuous (u k) := (entry_cont hf (some (.inl k))).comp hc
  have hv : Continuous v := ((hu j).sub (hu i)).div_const _
  have h := ENNReal.ofReal_le_ofReal (unit_jump (passage_deriv hf i j x q) hv a b)
  rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat,
    ENNReal.ofReal_add (add_nonneg (sq_nonneg _) (sq_nonneg _))
      (integral_nonneg fun _ => sq_nonneg _),ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
    ofReal_integral_eq_lintegral_ofReal ((hv.pow 2).integrableOn_Icc) (ae_of_all _ fun _ => sq_nonneg _)] at h
  refine h.trans (mul_le_mul_left' (add_le_add (add_le_add ?_ ?_) (lintegral_mono ?_)) _)
  · have h₀ : passage i j x q 0 = (x+halfRay i,q) := by simp [passage,route]
    rw [h₀,box_fee_eq hx]
  · have h₁ : passage i j x q 1 = (x+halfRay j,q) := by simp [passage,route]
    rw [h₁,box_fee_eq hx]
  intro s
  simp only [pathSlope,slopeFee]
  rw [raySlope_lift hn hf,raySlope_lift hn hf]
  rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  change ((u j s - u i s) / 2)^2 ≤ (u i s)^2 + (u j s)^2
  nlinarith [sq_nonneg (u i s + u j s),sq_nonneg (u i s),sq_nonneg (u j s)]

theorem split_average {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {G : X → ℝ → ℝ≥0∞} (hm : Measurable (Function.uncurry G))
    {g₀ g₁ : X → ℝ≥0∞} (h₀ : Measurable g₀) (h₁ : Measurable g₁)
    {D A B : ℝ≥0∞}
    (hleft : A * (∫⁻ z, g₀ z ∂μ) ≤ B)
    (hright : A * (∫⁻ z, g₁ z ∂μ) ≤ B)
    (h : ∀ᵐ z ∂μ, D ≤ 3 * (g₀ z + g₁ z + ∫⁻ s in Set.Icc (0:ℝ) 1, G z s))
    (hu : ∀ s ∈ Set.Icc (0:ℝ) 1, A * (∫⁻ z, G z s ∂μ) ≤ B) :
    A * (D * μ Set.univ) ≤ 9 * B := by
  have hv := lintegral_mono_ae (f := fun _ => D) h
  have hvol : volume (Set.Icc (0:ℝ) 1) = 1 := by simp
  rw [lintegral_const,lintegral_const_mul' _ _ (by norm_num),
    lintegral_add_left (h₀.add h₁),lintegral_add_left h₀,
    lintegral_lintegral_swap hm.aemeasurable] at hv
  have hl : A * (∫⁻ s in Set.Icc (0:ℝ) 1, ∫⁻ z, G z s ∂μ) ≤ B := by
    have he : Measurable (fun s => ∫⁻ z, G z s ∂μ) := hm.lintegral_prod_left'
    rw [← lintegral_const_mul _ he]
    refine (setLIntegral_mono' measurableSet_Icc (g := fun _ => B) hu).trans (le_of_eq ?_)
    simp [hvol]
  refine (mul_le_mul_left' hv A).trans ?_
  rw [mul_left_comm,mul_add A,mul_add A]
  refine (mul_le_mul_left' (add_le_add (add_le_add hleft hright) hl) 3).trans (le_of_eq ?_)
  ring

end Roots
end MaxwellNetwork
