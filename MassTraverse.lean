import MassDirichlet

/-! An interval Dirichlet estimate with boundary errors. The angular part is an actual horizontal derivative. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


open Metric

theorem unit_jump {F v : ℝ → ℝ} (hd : ∀ s, HasDerivAt F (v s) s) (hc : Continuous v)
    (a b : ℝ) :
    (a-b)^2 ≤ 3 * ((F 0-a)^2 + (F 1-b)^2 +
      ∫ s in Set.Icc (0:ℝ) 1, (v s)^2) := by
  let D := F 1 - F 0
  have he : (∫ s in Set.Icc (0:ℝ) 1, v s) = D := by
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hc.intervalIntegrable _ _)]
  have hu : D^2 ≤ ∫ s in Set.Icc (0:ℝ) 1, (v s)^2 := by
    have h : (∫ s in Set.Icc (0:ℝ) 1, 2*D*v s - D^2) ≤ ∫ s in Set.Icc (0:ℝ) 1, (v s)^2 :=
      integral_mono (((continuous_const.mul hc).sub continuous_const).integrableOn_Icc)
        ((hc.pow 2).integrableOn_Icc) (fun s => by dsimp; nlinarith [sq_nonneg (v s-D)])
    rw [integral_sub ((continuous_const.mul hc).integrableOn_Icc)
      (continuous_const.integrableOn_Icc),integral_const_mul,he,setIntegral_const,
      Real.volume_real_Icc] at h
    norm_num at h
    linarith
  unfold D at hu
  linarith [sq_nonneg ((F 0-a) + (F 1-b)),sq_nonneg ((F 0-a)-(F 1-F 0)),
    sq_nonneg ((F 1-b)+(F 1-F 0))]

theorem traverse (hn : 3 ≤ n) {r : ℝ} {f : Full n → ℝ} (hf : testClass f)
    (i j : Fin n) (a b : ℝ) {x : Coord n} (hx : x ∈ ball 0 r) (q : Space n) :
    ENNReal.ofReal ((a-b)^2) ≤ (3:ℝ≥0∞) *
      (routeFee hn r f i j a b (quotientPoint (passage i j x q 0)) +
       routeFee hn r f i j a b (quotientPoint (passage i j x q 1)) +
       ∫⁻ s in Set.Icc (0:ℝ) 1, routeFee hn r f i j a b (quotientPoint (passage i j x q s))) := by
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
    rw [h₀,← box_fee_eq hx]
    unfold routeFee
    exact le_add_left (le_add_right le_rfl)
  · have h₁ : passage i j x q 1 = (x+halfRay j,q) := by simp [passage,route]
    rw [h₁,← box_fee_eq hx]
    unfold routeFee
    exact le_add_left (le_add_left le_rfl)
  intro s
  simp only [routeFee,slopeFee]
  rw [raySlope_lift hn hf,raySlope_lift hn hf]
  apply le_add_right
  rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  change ((u j s - u i s) / 2)^2 ≤ (u i s)^2 + (u j s)^2
  nlinarith [sq_nonneg (u i s + u j s),sq_nonneg (u i s),sq_nonneg (u j s)]

end Roots
end MaxwellNetwork
