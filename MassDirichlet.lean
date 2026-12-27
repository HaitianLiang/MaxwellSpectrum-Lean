import MassSlope

/-! Simultaneous control of a transition derivative and the boundary errors of a smooth approximant. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


open Metric

def boundaryData (hn : 3 ≤ n) {T : ℝ} (r : ℝ) (i : Fin n) (a : ℝ) (w : Physical hn T) :=
  ∀ᵐ x ∂maxwellMeasure hn T, x ∈ well r i → w x = a

def boxFee (r : ℝ) (f : Full n → ℝ) (i : Fin n) (a : ℝ) :=
  ((fun z : Full n => (z.1,(0:Space n))) ⁻¹' tube (halfRay i,0) r).indicator
    (fun z => ENNReal.ofReal ((f z - a)^2))

theorem full_test_meas (hn : 3 ≤ n) {f : Full n → ℝ} (hf : testClass f) :
    Measurable f := by
  have h := hf.1.continuous.measurable.comp (liftState_meas hn)
  simpa only [Function.comp_def,liftState_spec] using h

theorem box_fee_meas (hn : 3 ≤ n) (r : ℝ) {f : Full n → ℝ} (hf : testClass f)
    (i : Fin n) (a : ℝ) : Measurable (boxFee r f i a) :=
  (((full_test_meas hn hf).sub_const a).pow_const (2:ℕ)).ennreal_ofReal.indicator
    ((measurable_fst.prodMk measurable_const) (tube_meas hn (halfRay i,0) r))

theorem box_fee_eq {r : ℝ} {x : Coord n} (hx : x ∈ ball 0 r)
    (q : Space n) (i : Fin n) (a : ℝ) (f : Full n → ℝ) :
    boxFee r f i a (quotientPoint (x+halfRay i,q)) =
      ENNReal.ofReal ((f (quotientPoint (x+halfRay i,q))-a)^2) := by
  unfold boxFee
  refine Set.indicator_of_mem ?_ _
  refine ⟨(x+halfRay i,0),?_,rfl⟩
  rw [← ball_prod_same]
  exact ⟨by simpa only [mem_ball,dist_add_self_left,dist_zero_right] using hx,
    mem_ball_self (dist_nonneg.trans_lt (mem_ball.mp hx))⟩

theorem box_fee_le (hn : 3 ≤ n) {T r a : ℝ} {f : Full n → ℝ}
    {v : Jet hn T} (hv : ∀ᵐ x ∂maxwellMeasure hn T, v none x = component hn f x none)
    {i : Fin n} {w : Physical hn T} (hw : boundaryData hn r i a w) :
    (∫⁻ x, boxFee r f i a x.val ∂maxwellMeasure hn T) ≤
      ENNReal.ofReal (‖valueMap hn T v - w‖^2) := by
  rw [value_apply,Pair.l2_square,ofReal_integral_eq_lintegral_ofReal
    (Lp.memLp _).integrable_sq (ae_of_all _ fun _ => sq_nonneg _)]
  apply lintegral_mono_ae
  filter_upwards [hv,hw,Lp.coeFn_sub (v none) w] with x hx hx' h
  rw [h,Pi.sub_apply,hx,component]
  by_cases hh : x ∈ well r i
  · rw [hx' hh]
    exact le_of_eq (Set.indicator_of_mem (show x.val ∈
      ((fun z : Full n => (z.1,(0:Space n))) ⁻¹' tube (halfRay i,0) r) from hh) _)
  rw [boxFee,Set.indicator_of_not_mem (show x.val ∉
    ((fun z : Full n => (z.1,(0:Space n))) ⁻¹' tube (halfRay i,0) r) from hh)]
  exact bot_le

def routeFee (hn : 3 ≤ n) (r : ℝ) (f : Full n → ℝ) (i j : Fin n) (a b : ℝ) (z : Full n) :=
  (slopeFee hn f i z + slopeFee hn f j z) + (boxFee r f i a z + boxFee r f j b z)

theorem route_fee_meas (hn : 3 ≤ n) (r : ℝ) {f : Full n → ℝ} (hf : testClass f)
    (i j : Fin n) (a b : ℝ) : Measurable (routeFee hn r f i j a b) :=
  ((slope_meas hn hf i).add (slope_meas hn hf j)).add
    ((box_fee_meas hn r hf i a).add (box_fee_meas hn r hf j b))

theorem route_fee_bound (hn : 3 ≤ n) {T r a b : ℝ} (ht : 0 < T) {f : Full n → ℝ}
    (hf : testClass f) {v : Jet hn T}
    (hv : ∀ u, ∀ᵐ x ∂maxwellMeasure hn T, v u x = component hn f x u)
    {i j : Fin n} {w : Physical hn T} (hi : boundaryData hn r i a w)
    (hj : boundaryData hn r j b w) :
    (∫⁻ x, routeFee hn r f i j a b x.val ∂maxwellMeasure hn T) ≤
      ENNReal.ofReal (2*(jetCost hn v + ‖valueMap hn T v - w‖^2)) := by
  have hp : 0 ≤ jetCost hn v := sum_nonneg fun _ _ => sq_nonneg _
  have h₁ : Measurable (fun x : State n => slopeFee hn f i x.val) :=
    (slope_meas hn hf i).comp measurable_subtype_coe
  have h₂ : Measurable (fun x : State n => slopeFee hn f j x.val) :=
    (slope_meas hn hf j).comp measurable_subtype_coe
  have h₃ : Measurable (fun x : State n => boxFee r f i a x.val) :=
    (box_fee_meas hn r hf i a).comp measurable_subtype_coe
  unfold routeFee
  rw [lintegral_add_left (h₁.add h₂),lintegral_add_left h₁,lintegral_add_left h₃,
    mul_add,two_mul,two_mul,ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add hp hp,ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),test_energy hn hv]
  exact add_le_add (add_le_add (slope_fee hn ht hf i) (slope_fee hn ht hf j))
    (add_le_add (box_fee_le hn (hv none) hi) (box_fee_le hn (hv none) hj))

end Roots
end MaxwellNetwork
