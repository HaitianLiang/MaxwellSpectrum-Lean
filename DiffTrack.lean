import DiffProduct

/-! A common measurable path space for integrating a correlated angle against a fresh independent spatial driver. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


def tracks : Measure Track := probability.map (track standard)
instance tracks_prob : IsProbabilityMeasure tracks :=
  isProbabilityMeasure_map (track_meas standard).aemeasurable

def readZero (w : Track) (s : ℝ) := readAt w s - readAt w 0

theorem readZero_meas : Measurable (Function.uncurry readZero) :=
  read_meas.sub (read_meas.comp (measurable_fst.prodMk (measurable_const (a := (0:ℝ)))))

theorem on_track {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (A : Wiener μ) (ω : Ω) {s : ℝ} (hs : s ∈ unitTime) :
    readZero (track A ω) s = A.W ω s := by
  rw [readZero,read_track _ _ hs,read_track _ _ (show (0:ℝ) ∈ unitTime from
    ⟨le_rfl,zero_le_one⟩),A.start,sub_zero]

def common : Wiener tracks where
  W := readZero
  joint := readZero_meas
  cont w := (w.continuous.comp continuous_projIcc).sub continuous_const
  start w := sub_self _
  finite k u c hu b := by
    obtain ⟨v,hv,h⟩ := standard.finite k u c hu b
    refine ⟨v,hv,?_⟩
    have hm (s : ℝ) : Measurable (fun w => readZero w s) :=
      readZero_meas.comp (measurable_id.prodMk measurable_const)
    have hg : Measurable (fun w => linearObs u c (readZero w) + b * readZero w 1) :=
      (Finset.measurable_sum _ (fun i _ => measurable_const.mul (hm _))).add
        (measurable_const.mul (hm _))
    rw [tracks,Measure.map_map hg (track_meas standard)]
    simp only [Function.comp_def,linearObs,on_track standard _ (hu _),
      on_track standard _ (show (1:ℝ) ∈ unitTime from ⟨zero_le_one,le_rfl⟩)]
    exact h

end Roots
end MaxwellNetwork
