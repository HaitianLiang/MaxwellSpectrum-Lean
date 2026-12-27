import DiffStep

/-! A fixed-time Markov kernel on the actual zero-sum quotient and its spatial disintegration. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


theorem update_meas (hn : 3 ≤ n) (t : ℝ) :
    Measurable (Function.uncurry (update hn t)) :=
  joint_apply (F := advance hn t) (a := fun z : Full n × Seeds n => liftState hn z.1)
    (b := Prod.snd) (advance_joint hn t) ((liftState_meas hn).comp measurable_fst) measurable_snd

def move (hn : 3 ≤ n) (t : ℝ) (x : State n) (z : Seeds n) : State n :=
  ⟨update hn t x.val z,(total_update hn t x.val z).trans x.property⟩

theorem move_joint (hn : 3 ≤ n) (t : ℝ) :
    Measurable (Function.uncurry (move hn t)) :=
  (joint_apply (update_meas hn t) (measurable_subtype_coe.comp measurable_fst)
    measurable_snd).subtype_mk

theorem move_meas (hn : 3 ≤ n) (t : ℝ) (x : State n) : Measurable (move hn t x) :=
  joint_apply (move_joint hn t) measurable_const measurable_id

def walk (hn : 3 ≤ n) (t : ℝ) : Kernel (State n) (State n) where
  toFun x := (sourceLaw n).map (move hn t x)
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    simp_rw [Measure.map_apply (move_meas hn t _) hs]
    exact measurable_measure_prodMk_left (ν := sourceLaw n) ((move_joint hn t) hs)

instance walk_markov (hn : 3 ≤ n) (t : ℝ) : IsMarkovKernel (walk hn t) where
  isProbabilityMeasure x := isProbabilityMeasure_map (move_meas hn t x).aemeasurable

theorem walk_project (hn : 3 ≤ n) (t : ℝ) (x : Cover n) (hx : ∑ i, x.1 i = 0) :
    ((walk hn t) ⟨quotientPoint x,hx⟩).map Subtype.val =
      (sourceLaw n).map (advance hn t x) := by
  change ((sourceLaw n).map (move hn t _)).map _ = _
  rw [Measure.map_map measurable_subtype_coe (move_meas hn t _)]
  exact congrArg (Measure.map · (sourceLaw n)) (funext (update_project hn t x))

theorem walk_spatial (hn : 3 ≤ n) {t : ℝ} (ht : 0 < t)
    (x : Cover n) (hx : ∑ i, x.1 i = 0) {f : Full n → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ b, f b.val ∂walk hn t ⟨quotientPoint x,hx⟩) =
      ∫⁻ w, ∫⁻ q, f (project (x.1 + jump t w),x.2 + q) ∂gaussianCloud t x.1 w ∂batch n := by
  have ha : Measurable (advance hn t x) :=
    joint_apply (advance_joint hn t) measurable_const measurable_id
  rw [← lintegral_map hf measurable_subtype_coe,walk_project,lintegral_map hf ha,
    sourceLaw,lintegral_prod (fun z => f (advance hn t x z)) (hf.comp ha).aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [cloud_law hn ht] with w hw
  have hm : Measurable (fun ξ => cloud hn t x.1 (w,ξ)) :=
    joint_apply (cloud_meas hn t) measurable_const (measurable_const.prodMk measurable_id)
  have hg : Measurable (fun q => f (project (x.1 + jump t w),x.2 + q)) :=
    hf.comp (measurable_const.prodMk (measurable_const.add measurable_id))
  rw [← hw,lintegral_map hg hm]
  rfl

end Roots
end MaxwellNetwork
