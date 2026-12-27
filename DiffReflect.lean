import DiffEqual

/-! Reflection in the spatial planes, volume preservation, and the exact reflected Gaussian leg. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


open Pair.Rotating Regularity

def flipY (q : Point) : Point := (q.1,-q.2)
def reflectPoint (a : ℝ) (q : Point) := spin (2*π*a) (flipY q)
def reflectSpace (c : Coord n) (x : Space n) : Space n := fun i => reflectPoint (c i) (x i)

theorem flip_volume : MeasurePreserving flipY volume volume := by
  have h : MeasurePreserving (fun x : ℝ => -x) volume volume :=
    ⟨measurable_neg,Measure.map_neg_eq_self _⟩
  exact (MeasurePreserving.id (volume : Measure ℝ)).prod h

theorem reflect_volume (a : ℝ) : MeasurePreserving (reflectPoint a) volume volume :=
  (spin_volume _).comp flip_volume

theorem space_volume (c : Coord n) : MeasurePreserving (reflectSpace c) volume volume := by
  have hm : Measurable (reflectSpace c) :=
    measurable_pi_lambda _ fun i => (reflect_volume (c i)).measurable.comp (measurable_pi_apply i)
  refine ⟨hm,?_⟩
  symm
  rw [volume_pi]
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  change (Measure.pi (fun _ : Fin n => (volume : Measure Point)))
    (Set.univ.pi (fun i => reflectPoint (c i) ⁻¹' s i)) = _
  rw [Measure.pi_pi]
  exact prod_congr rfl fun i _ => (reflect_volume _).measure_preimage (hs i).nullMeasurableSet

theorem flip_block (φ : ℝ → ℝ) (q : Point) :
    Sew.spatial 1 (covariance (fun s => -φ s)) (flipY q).1 (flipY q).2 =
    Sew.spatial 1 (covariance φ) q.1 q.2 := by
  simp only [Sew.spatial,covariance,Real.sin_neg,Real.cos_neg,neg_sq,neg_mul,integral_neg,
    Sym.det,dual,quadratic,flipY,neg_neg,mul_neg,neg_div]

theorem reflected_block (a d c : ℝ) (q : Point) :
    Sew.spatial 1 (block (c-a) (-d)) (reflectPoint c q).1 (reflectPoint c q).2 =
    Sew.spatial 1 (block a d) q.1 q.2 := by
  let φ := fun s : ℝ => 2*π*(a+s*d)
  have hc : Continuous (fun s => -φ s) := by unfold φ; fun_prop
  have he : block (c-a) (-d) = covariance (fun s => 2*π*c + -φ s) := by
    unfold block
    apply congrArg covariance
    funext s
    unfold φ
    ring
  rw [he,reflectPoint,spin_spatial hc]
  exact flip_block _ _

theorem reflected_leg (a d c : Coord n) (x : Space n) :
    legGaussian (c-a) (-d) (reflectSpace c x) = legGaussian a d x :=
  by
    unfold legGaussian spatialProduct
    refine prod_congr rfl fun i _ => ?_
    exact reflected_block (a i) (d i) (c i) (x i)

theorem reflection_field (a c : ℝ) :
    reflectPoint c (cos (2*π*a),sin (2*π*a)) =
      (cos (2*π*(c-a)),sin (2*π*(c-a))) := by
  simp only [reflectPoint,spin,flipY,mul_sub,cos_sub,sin_sub]
  congr 1 <;> ring

end Roots
end MaxwellNetwork
