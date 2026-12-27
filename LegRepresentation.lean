import SewAngle

/-! A single-leg heat formula and joint measurability of spatial and angular densities. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology
namespace BridgeSpectrum
namespace Vision
namespace Lift
open Pair.Rotating

namespace Sew
open scoped ENNReal

abbrev Point := ℝ × ℝ
def pose (q : Point) (x : ℝ) : Pose := (q.1,q.2,x)

variable {X : Type*} [MeasurableSpace X] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

structure MeasSym (F : X → Sym) : Prop where
  a : Measurable (fun x => (F x).a)
  b : Measurable (fun x => (F x).b)
  d : Measurable (fun x => (F x).d)

theorem MeasSym.det {F : X → Sym} (h : MeasSym F) : Measurable (fun x => (F x).det) :=
  (h.a.mul h.d).sub (h.b.pow_const 2)

theorem MeasSym.dualM {F : X → Sym} (h : MeasSym F) : MeasSym (fun x => dual (F x)) :=
  ⟨h.d.div h.det,h.b.neg.div h.det,h.a.div h.det⟩

theorem MeasSym.middle {F G : X → Sym} (h : MeasSym F) (k : MeasSym G) :
    MeasSym (fun x => midM (F x) (G x)) :=
  ⟨(h.a.add k.a).div_const _,(h.b.add k.b).div_const _,(h.d.add k.d).div_const _⟩

theorem MeasSym.form {F : X → Sym} (h : MeasSym F) {q : X → Point} (hq : Measurable q) :
    Measurable (fun z => quadratic (F z) (q z).1 (q z).2) :=
  ((h.a.mul (hq.fst.pow_const 2)).add
    (((measurable_const.mul h.b).mul hq.fst).mul hq.snd)).add (h.d.mul (hq.snd.pow_const 2))

theorem MeasSym.spatialM {F : X → Sym} (h : MeasSym F) (T : ℝ) {q : X → Point} (hq : Measurable q) :
    Measurable (fun z => spatial T (F z) (q z).1 (q z).2) :=
  (measurable_const.div (measurable_const.mul h.det.sqrt)).ennreal_ofReal.mul
    (Real.measurable_exp.comp ((h.dualM.form hq).neg.div_const T)).ennreal_ofReal

variable (B : PinnedGaussian μ)

theorem matrix_measurable (t a : ℝ) {l : X → ℝ} {ω : X → Ω}
    (hl : Measurable l) (ho : Measurable ω) :
    MeasSym (fun z => matrix t a (l z) (B.path (ω z))) := by
  have hp : Measurable (fun z : X × ℝ => angle t a (l z.1) (B.path (ω z.1)) z.2) :=
    (measurable_const.add ((hl.comp measurable_fst).mul measurable_snd)).add
      (measurable_const.mul (B.joint.comp ((ho.comp measurable_fst).prodMk measurable_snd)))
  have h (g : ℝ → ℝ) (hg : Measurable g) :
      Measurable (fun z => ∫ u in unitTime, g (angle t a (l z) (B.path (ω z)) u)) :=
    (hg.comp hp).stronglyMeasurable.integral_prod_right'.measurable
  exact ⟨h (fun x => cos x^2) (by fun_prop),h (fun x => sin x*cos x) (by fun_prop),
    h (fun x => sin x^2) (by fun_prop)⟩

def plane (T a l : ℝ) (q : Point) (ω : Ω) : ℝ≥0∞ :=
  spatial T (matrix (T/2) a l (B.path ω)) q.1 q.2

def averaged (T a l : ℝ) (q : Point) := ∫⁻ ω, plane B T a l q ω ∂μ

def single (T a l : ℝ) (q : Point) := kernel1 T l * averaged B T a l q

def series (T a x : ℝ) (q : Point) := ∑' n : ℤ, single B T a (winding (x-a) n) q

/-- The independent input on a single heat kernel, at duration T/2. There is
no paired density, midpoint event, gate coefficient or limiting parameter here. -/
def Represents (K : Kernel Pose) (B : PinnedGaussian μ) : Prop :=
  ∀ T : ℝ, 0 < T → T ≤ 2 → ∀ a x : ℝ, ∀ q : Point,
    K.p (T/2) (target a) (pose q x) = series B T a x q

theorem plane_measurable (T a : ℝ) {l : X → ℝ} {q : X → Point} {ω : X → Ω}
    (hl : Measurable l) (hq : Measurable q) (hw : Measurable ω) :
    Measurable (fun x => plane B T a (l x) (q x) (ω x)) :=
  (matrix_measurable B _ a hl hw).spatialM T hq

variable [IsProbabilityMeasure μ]
theorem average_measurable (T a : ℝ) {l : X → ℝ} {q : X → Point}
    (hl : Measurable l) (hq : Measurable q) :
    Measurable (fun x => averaged B T a (l x) (q x)) :=
  (plane_measurable B T a (hl.comp measurable_fst) (hq.comp measurable_fst)
    measurable_snd).lintegral_prod_right'

theorem kernel1_measurable (T : ℝ) : Measurable (kernel1 T) := by
  exact (show Continuous (fun x => (√(π*T))⁻¹ * exp (-(x^2)/T)) by fun_prop).measurable.ennreal_ofReal

theorem single_measurable (T a : ℝ) {l : X → ℝ} {q : X → Point}
    (hl : Measurable l) (hq : Measurable q) :
    Measurable (fun x => single B T a (l x) (q x)) :=
  ((kernel1_measurable T).comp hl).mul (average_measurable B T a hl hq)

end Sew

end Lift
end Vision
end BridgeSpectrum

