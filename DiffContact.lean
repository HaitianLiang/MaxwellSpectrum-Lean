import DiffForm
import PlanePair

/-! Deterministic contact profiles, including their normalization, integrability, and the literal coefficient of the paper. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


open Pair.Rotating

def blockFamily (a d : Coord n) := fun i => block (a i) (d i)
def legGaussian (a d : Coord n) := spatialProduct 1 (blockFamily a d)

theorem blockFamily_good {d : Coord n} (hd : regular d) (a : Coord n) (i : Fin n) :
    good (blockFamily a d i) := regular_block hd _ _

theorem legGaussian_meas (a d : Coord n) : Measurable (legGaussian a d) :=
  spatialProduct_meas _ _

theorem legGaussian_pos {d : Coord n} (hd : regular d) (a : Coord n) (x : Space n) :
    0 < legGaussian a d x :=
  pos_iff_ne_zero.mpr ((prod_ne_zero_iff (s := univ)).mpr fun i _ =>
    (spatial_pos one_pos (blockFamily_good hd a i) (x i)).ne')

theorem legGaussian_finite (a d : Coord n) (x : Space n) : legGaussian a d x < ⊤ :=
  ENNReal.prod_lt_top (s := univ) fun i _ => lt_top_iff_ne_top.mpr (spatial_finite 1 (blockFamily a d i) (x i))

theorem legGaussian_unit {d : Coord n} (hd : regular d) (a : Coord n) :
    (∫⁻ x, legGaussian a d x) = 1 := by
  have h := full_density one_pos (blockFamily_good hd a)
  haveI : ∀ i, IsProbabilityMeasure (planar 1 (blockFamily a d i)) :=
    fun i => planar_prob one_pos (blockFamily_good hd a i)
  have he := congrArg (fun μ : Measure (Space n) => μ Set.univ) h
  simpa [withDensity_apply _ MeasurableSet.univ,legGaussian] using he.symm

def legPair (a d b e : Coord n) (x : Space n) := legGaussian a d x * legGaussian b e x

theorem legPair_meas (a d b e : Coord n) : Measurable (legPair a d b e) :=
  (legGaussian_meas a d).mul (legGaussian_meas b e)

theorem legPair_integral {d e : Coord n} (hd : regular d) (he : regular e) (a b : Coord n) :
    (∫⁻ x, legPair a d b e x) =
      ∏ i, ENNReal.ofReal (amplitude (midM (blockFamily a d i) (blockFamily b e i))) := by
  let f := fun i (x : Point) => Sew.spatial 1 (blockFamily a d i) x.1 x.2 *
    Sew.spatial 1 (blockFamily b e i) x.1 x.2
  have hm (M : Sym) : Measurable (fun x : Point => Sew.spatial 1 M x.1 x.2) := by
    have h : MeasSym (fun _ : Point => M) := ⟨measurable_const,measurable_const,measurable_const⟩
    exact h.spatialM _ measurable_id
  have hf (i) : Measurable (f i) := (hm _).mul (hm _)
  have h (x : Space n) : legPair a d b e x = ∏ i, f i (x i) := by
    simp only [legPair,legGaussian,spatialProduct,f,prod_mul_distrib]
  simp_rw [h]
  rw [volume_pi,lintegral_blocks _ _ hf]
  refine prod_congr rfl fun i _ => ?_
  simpa only [div_one] using spatial_integral (blockFamily_good hd a i)
    (blockFamily_good he b i) one_pos

def weightW (i : Fin n) := ∏ k, amplitude (block 0 (ray i k))
def gateSide (i j : Fin n) := legPair 0 (gate i j) (ray i) (gate i j - ray i)
def halfProduct (p q : ℝ≥0∞) := ENNReal.ofReal (√(p.toReal * q.toReal))
def overlap (P Q : Space n → ℝ≥0∞) :=
  ∫⁻ x, halfProduct (P x) (Q x)

def gateMass (i j : Fin n) := overlap (gateSide i j) (gateSide j i)
def weightK (i j : Fin n) := (2*√2/π) * (gateMass i j).toReal
def prefactorN (i j : Fin n) := 2*√(2/π) * weightK i j / weightW i

theorem gate_comm (i j : Fin n) : gate i j = gate j i := by rw [gate,gate,add_comm]

theorem halfProduct_le (p q : ℝ≥0∞) : halfProduct p q ≤ p+q := by
  have hp := ENNReal.toReal_nonneg (a := p)
  have hq := ENNReal.toReal_nonneg (a := q)
  have hh : √(p.toReal*q.toReal) ≤ p.toReal+q.toReal := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by nlinarith⟩
  refine (ENNReal.ofReal_le_ofReal hh).trans ?_
  rw [ENNReal.ofReal_add hp hq]
  exact add_le_add ENNReal.ofReal_toReal_le ENNReal.ofReal_toReal_le

end Roots
end MaxwellNetwork
