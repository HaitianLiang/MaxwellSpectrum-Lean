import ScalarLimit

/-! Horizontal translations with angle-dependent length preserve the full Lebesgue measure. -/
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

open Metric

def steer (i : Fin 2) (g : ℝ → ℝ) (t : ℝ) (x : Pose) :=
  travel x i (t*g x.2.2)

theorem steer_cont (i : Fin 2) {g : ℝ → ℝ} (hg : Continuous g) :
    Continuous (fun u : Pose × ℝ => steer i g u.2 u.1) := by
  unfold steer travel
  exact continuous_fst.add ((continuous_snd.mul (hg.comp continuous_fst.snd.snd)).smul
    ((direction_continuous i).comp continuous_fst))

theorem steer_fixed (i : Fin 2) {g : ℝ → ℝ} (hg : Continuous g) (t : ℝ) :
    Continuous (steer i g t) :=
  (steer_cont i hg).comp (continuous_id.prodMk continuous_const)

theorem steer_zero (i : Fin 2) (g : ℝ → ℝ) (x : Pose) : steer i g 0 x = x := by
  simp [steer,travel]

theorem steer_plane {g : ℝ → ℝ} (hg : Continuous g) (t : ℝ) :
    MeasurePreserving (steer 0 g t) volume volume := by
  let e := MeasurableEquiv.prodAssoc (α := ℝ) (β := ℝ) (γ := ℝ)
  have he : MeasurePreserving e ((volume : Measure Point).prod (volume : Measure ℝ)) volume :=
    measurePreserving_prodAssoc _ _ _
  have h₁ : MeasurePreserving Prod.swap ((volume : Measure Point).prod (volume : Measure ℝ))
      ((volume : Measure ℝ).prod (volume : Measure Point)) := Measure.measurePreserving_swap
  have h₂ : MeasurePreserving Prod.swap ((volume : Measure ℝ).prod (volume : Measure Point))
      ((volume : Measure Point).prod (volume : Measure ℝ)) := Measure.measurePreserving_swap
  let d : ℝ → Point := fun θ => (t*g θ*cos θ,t*g θ*sin θ)
  have hd : Continuous d := by unfold d; fun_prop
  have h := (MeasurePreserving.id (volume : Measure ℝ)).skew_product
    (g := fun θ q => q + d θ) (μc := (volume : Measure Point)) (μd := volume)
    (continuous_snd.add (hd.comp continuous_fst)).measurable
    (Eventually.of_forall fun θ => (measurePreserving_add_right volume (d θ)).map_eq)
  have H := he.comp (h₂.comp (h.comp (h₁.comp (he.symm e))))
  convert H using 1
  funext x
  change steer 0 g t x = (x.1+t*g x.2.2*cos x.2.2,x.2.1+t*g x.2.2*sin x.2.2,x.2.2)
  ext <;> simp [steer,travel,direction]

theorem translate_full (a : Pose) :
    MeasurePreserving (fun x : Pose => x+a) volume volume := by
  exact (measurePreserving_add_right (volume : Measure ℝ) a.1).skew_product
    (g := fun _ q => q+a.2) (μc := (volume : Measure Point)) (μd := volume)
    (continuous_snd.add continuous_const).measurable
    (Eventually.of_forall fun _ => (measurePreserving_add_right volume a.2).map_eq)

theorem steer_angle (a t : ℝ) :
    MeasurePreserving (steer 1 (fun _ => a) t) volume volume := by
  have he : steer 1 (fun _ => a) t = (fun x : Pose => x+(0,0,t*a)) := by
    ext x <;> simp [steer,travel,direction]
  rw [he]
  exact translate_full _

def flat (f : smooth) (x : Pose) :=
  (differentiate 0 f.val x)^2 + (differentiate 1 f.val x)^2

theorem flat_cont (f : smooth) : Continuous (flat f) :=
  ((continuous_diff (test_C1 f) 0).pow 2).add ((continuous_diff (test_C1 f) 1).pow 2)

theorem flat_nn (f : smooth) (x : Pose) : 0 ≤ flat f x :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem move_le {B K : Set Pose} (hB : IsCompact B) (hK : IsCompact K)
    {P : Pose → Pose} (hp : MeasurePreserving P volume volume) (hi : MapsTo P B K)
    (f : smooth) : (∫ x in B, flat f (P x)) ≤ ∫ x in K, flat f x := by
  let F := K.indicator (flat f)
  have hf : Integrable F := ((flat_cont f).continuousOn.integrableOn_compact hK).integrable_indicator hK.measurableSet
  have ht := (hp.integrable_comp hf.aestronglyMeasurable).mpr hf
  have hn : ∀ x, 0 ≤ F (P x) :=
    fun x => indicator_nonneg (fun y _ => flat_nn f y) _
  calc
    _ = ∫ x in B, F (P x) := by
      apply setIntegral_congr_fun hB.measurableSet
      exact fun x hx => (indicator_of_mem (hi hx) _).symm
    _ ≤ ∫ x, F (P x) := setIntegral_le_integral ht (Eventually.of_forall hn)
    _ = ∫ x, F x := by
      have he := integral_map hp.measurable.aemeasurable
        (show AEStronglyMeasurable F (volume.map P) by rw [hp.map_eq]; exact hf.aestronglyMeasurable)
      rw [hp.map_eq] at he
      exact he.symm
    _ = _ := integral_indicator hK.measurableSet

end Trial
end Lift
end Vision
end BridgeSpectrum
