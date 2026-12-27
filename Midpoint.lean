import CoreBounds
import Mathlib.MeasureTheory.Measure.WithDensity
/-! Normalise the product of two legs by its actual integral. A semigroup is one source of such data. -/
noncomputable section
open MeasureTheory Real Filter Set
open scoped Topology ENNReal
namespace BridgeSpectrum

/-- A family of legs with nonzero finite pairings. No semigroup property is built in. -/
structure Kernel (X : Type*) [MeasurableSpace X] where
  vol : Measure X
  p : ℝ → X → X → ℝ≥0∞
  pos : ∀ t, 0 < t → ∀ a b, p t a b ≠ 0
  finite : ∀ t, 0 < t → ∀ a b, p t a b ≠ ⊤
  measurable : ∀ t, 0 < t → ∀ a, Measurable (p t a)
  pairing : ∀ t, 0 < t → ∀ a b,
    (∫⁻ z, p (t/2) a z * p (t/2) b z ∂vol) ∈ Ioo 0 ⊤

namespace Kernel
variable {X : Type*} [MeasurableSpace X] (K : Kernel X) {T : ℝ}

def weight (T : ℝ) (a b z : X) := K.p (T/2) a z * K.p (T/2) b z

theorem weight_measurable (h : 0 < T) (a b : X) : Measurable (K.weight T a b) :=
  (K.measurable _ (half_pos h) a).mul (K.measurable _ (half_pos h) b)

def normalizer (T : ℝ) (a b : X) := ∫⁻ z, K.weight T a b z ∂K.vol

theorem norm_pos (h : 0 < T) (a b : X) : K.normalizer T a b ≠ 0 :=
  (K.pairing T h a b).1.ne'

theorem norm_finite (h : 0 < T) (a b : X) : K.normalizer T a b ≠ ⊤ :=
  (K.pairing T h a b).2.ne

/-- The usual heat kernel hypothesis recovers the standard bridge denominator. -/
def ofSemigroup (vol : Measure X) (p : ℝ → X → X → ℝ≥0∞)
    (hp : ∀ t, 0 < t → ∀ a b, p t a b ≠ 0)
    (hf : ∀ t, 0 < t → ∀ a b, p t a b ≠ ⊤)
    (hm : ∀ t, 0 < t → ∀ a, Measurable (p t a))
    (hc : ∀ t, 0 < t → ∀ a b, (∫⁻ z, p (t/2) a z * p (t/2) b z ∂vol) = p t a b) :
    Kernel X where
  vol := vol
  p := p
  pos := hp
  finite := hf
  measurable := hm
  pairing := by
    intro t ht a b
    rw [hc t ht]
    exact ⟨pos_iff_ne_zero.mpr (hp _ ht _ _),lt_top_iff_ne_top.mpr (hf _ ht _ _)⟩

theorem normalizer_eq (h : 0 < T) (a b : X)
    (hc : ∀ t, 0 < t → ∀ x y, (∫⁻ z, K.p (t/2) x z * K.p (t/2) y z ∂K.vol) = K.p t x y) :
    K.normalizer T a b = K.p T a b := hc T h a b

def mid (_h : 0 < T) (a b : X) : Measure X :=
  (K.normalizer T a b)⁻¹ • K.vol.withDensity (K.weight T a b)

theorem mid_apply (h : 0 < T) (a b : X) {S : Set X} (hS : MeasurableSet S) :
    K.mid h a b S = (K.normalizer T a b)⁻¹ * ∫⁻ z in S, K.weight T a b z ∂K.vol := by
  rw [mid,Measure.smul_apply,withDensity_apply _ hS]
  rfl

instance probability (h : 0 < T) (a b : X) : IsProbabilityMeasure (K.mid h a b) := by
  constructor
  rw [K.mid_apply h a b MeasurableSet.univ,setLIntegral_univ]
  exact ENNReal.inv_mul_cancel (K.norm_pos h a b) (K.norm_finite h a b)

theorem real_mass (h : 0 < T) (a b : X) {S : Set X} (hS : MeasurableSet S) :
    (K.mid h a b).real S =
      (∫⁻ z in S, K.weight T a b z ∂K.vol).toReal / (K.normalizer T a b).toReal := by
  rw [measureReal_def,K.mid_apply h a b hS,ENNReal.toReal_mul,ENNReal.toReal_inv,div_eq_inv_mul]

end Kernel

namespace Vision
open Pair Pair.Rotating

/-- Position and a real lift of orientation. Use one period for integration. -/
abbrev Pose := ℝ × ℝ × ℝ

def origin : Pose := (0,0,0)
def target (d : ℝ) : Pose := (0,0,d)
def sectorPlus (d : ℝ) : Set Pose :=
  ⋃ j : ℤ, {x | d-π/2 < x.2.2 - j*π ∧ x.2.2 - j*π < π/2}

theorem sector_measurable (d : ℝ) : MeasurableSet (sectorPlus d) := by
  apply MeasurableSet.iUnion
  intro j
  have h : Measurable (fun x : Pose => x.2.2 - j*π) := by fun_prop
  exact (measurableSet_lt (measurable_const (a := d-π/2)) h).inter
    (measurableSet_lt h (measurable_const (a := π/2)))

structure Parameters (K : Kernel Pose) where
  T : ℝ
  tilt : ℝ
  time : 0 < T
  wp : 0 < well (π/2-T*tilt)
  wm : 0 < well (-(π/2+T*tilt))
  gate : 0 < Rotating.K (π/2-T*tilt)
  plus : 0 < (K.mid time origin (target (π/2-T*tilt))).real (sectorPlus (π/2-T*tilt))
  minus : 0 < (K.mid time origin (target (π/2-T*tilt))).real (sectorPlus (π/2-T*tilt))ᶜ

namespace Parameters
variable {K : Kernel Pose} (p : Parameters K)
def angle := π/2-p.T*p.tilt
def law := K.mid p.time origin (target p.angle)
instance probability : IsProbabilityMeasure p.law := Kernel.probability _ _ _ _

/-- Z is divided by the integral of both legs because the form and the masses use the probability law. -/
def data : Data where
  T := p.T
  d := p.angle
  e := π/2+p.T*p.tilt
  Z := 1/(π*p.T^2*(K.normalizer p.T origin (target p.angle)).toReal)
  Wp := well p.angle
  Wm := well (-(π/2+p.T*p.tilt))
  K := Rotating.K p.angle
  m := p.law.real (sectorPlus p.angle)
  n := p.law.real (sectorPlus p.angle)ᶜ
  t0 := p.time
  z0 := by
    have h := ENNReal.toReal_pos (K.norm_pos p.time origin (target p.angle))
      (K.norm_finite p.time origin (target p.angle))
    have := p.time
    positivity
  wp := p.wp
  wm := p.wm
  k0 := p.gate
  m0 := p.plus
  n0 := p.minus

theorem coefficient_identity : coefficients p.data := ⟨rfl,rfl,rfl⟩

end Parameters
end Vision
end BridgeSpectrum
