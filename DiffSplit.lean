import DiffPi

/-! Exact endpoint and independent fluctuation splitting for the vector angle, before quotienting. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


abbrev Forest (n : ℕ) := Fin n → Tree
def forestLaw (n : ℕ) : Measure (Forest n) := Measure.pi (fun _ => source)
def vectorLaw (n : ℕ) : Measure (Coord n) := Measure.pi (fun _ => stdLaw)

instance forest_prob (n : ℕ) : IsProbabilityMeasure (forestLaw n) := by
  unfold forestLaw
  infer_instance
instance vector_prob (n : ℕ) : IsProbabilityMeasure (vectorLaw n) := by
  unfold vectorLaw
  infer_instance

def pack (z : Coord n × Forest n) : Drivers n := fun i => (z.1 i,z.2 i)
theorem pack_preserves : MeasurePreserving (pack (n := n))
    ((vectorLaw n).prod (forestLaw n)) (batch n) := by
  exact (measurePreserving_arrowProdEquivProdArrow ℝ Tree (Fin n)
    (fun _ => stdLaw) (fun _ => source)).symm

def offset (t : ℝ) (e : Coord n) : Coord n := fun i => √t * center e i
def fluct (w : Forest n) (s : ℝ) : Coord n := center (fun i => pinnedPath.path (w i) s)

theorem offset_meas (t : ℝ) : Measurable (offset (n := n) t) := by
  unfold offset center
  fun_prop

def angleLaw (n : ℕ) (t : ℝ) : Measure (Coord n) := (vectorLaw n).map (offset t)
instance angle_prob (n : ℕ) (t : ℝ) : IsProbabilityMeasure (angleLaw n t) :=
  isProbabilityMeasure_map (offset_meas _).aemeasurable

theorem angle_supported (t : ℝ) : ∀ᵐ d ∂angleLaw n t, ∑ i, d i = 0 := by
  apply (ae_map_iff (offset_meas t).aemeasurable
    (measurableSet_eq_fun (by fun_prop) measurable_const)).mpr
  exact Eventually.of_forall fun e => by simp only [offset,← mul_sum,center_sum,mul_zero]

theorem jump_pack (t : ℝ) (e : Coord n) (w : Forest n) : jump t (pack (e,w)) = offset t e := by
  funext i
  have h (j : Fin n) : standard.W (pack (e,w) j) 1 = e j :=
    restore_end pinnedPath (e j,w j)
  simp only [jump,noise,offset,h]

theorem noise_pack (e : Coord n) (w : Forest n) (s : ℝ) (i : Fin n) :
    noise (pack (e,w)) s i = fluct w s i + s * center e i := by
  have h (j : Fin n) : standard.W (pack (e,w) j) s = pinnedPath.path (w j) s + s * e j := rfl
  simp only [noise,fluct,center,h,sum_add_distrib,← mul_sum]
  ring

def pinnedPhase (t : ℝ) (y d : Coord n) (w : Forest n) (i : Fin n) (s : ℝ) :=
  2*π*(y i + s*d i + √t * fluct w s i)

theorem phase_pack (t : ℝ) (y e : Coord n) (w : Forest n) (i : Fin n) :
    phase t (y i) (pack (e,w)) i = pinnedPhase t y (offset t e) w i := by
  funext s
  rw [phase,noise_pack,pinnedPhase,offset]
  ring

end Roots
end MaxwellNetwork
