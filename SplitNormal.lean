import SplitLaw

/-! Disintegration of angular bridges at an arbitrary cut and unequal-time spatial Gaussian convolution. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology
namespace BridgeSpectrum
namespace Vision
namespace Lift
open Pair.Rotating
namespace Sew
open scoped ENNReal
namespace Cut
open Offset

variable (C : Ratio)

def center (T l v : ℝ) := C.r*l+√(T*(C.r*C.h))*v

theorem product_angular {T : ℝ} (ht : 0 < T) (l x : ℝ) :
    kernel1 (2*(T*C.r)) x * kernel1 (2*(T*C.h)) (x-l) =
      kernel1 (2*T) l * kernel1 (2*(T*(C.r*C.h))) (x-C.r*l) := by
  have hr := C.rp
  have hh := C.hp
  have e : -(x^2)/(2*(T*C.r)) + -((x-l)^2)/(2*(T*C.h)) =
      -(l^2)/(2*T) + -((x-C.r*l)^2)/(2*(T*(C.r*C.h))) := by
    field_simp
    rw [show C.h = 1-C.r by linarith [C.total]]
    ring
  unfold kernel1
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
    mul_mul_mul_comm,mul_mul_mul_comm (√(π*(2*T)))⁻¹ (exp _),
    ← exp_add,← exp_add,e,← mul_inv,← mul_inv,← sqrt_mul (by positivity),
    ← sqrt_mul (by positivity)]
  congr 4; ring

theorem normal_integral {T : ℝ} (ht : 0 < T) (l : ℝ) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ x, kernel1 (2*(T*C.r)) x * kernel1 (2*(T*C.h)) (x-l) * g x) =
      kernel1 (2*T) l * ∫⁻ v, g (center C T l v) ∂stdLaw := by
  unfold center
  rw [← std_integral (mul_pos ht (mul_pos C.rp C.hp)) _ hg,
    ← lintegral_const_mul' _ _ (show kernel1 (2*T) l ≠ ⊤ from ENNReal.ofReal_ne_top)]
  apply lintegral_congr
  intro x
  rw [product_angular C ht,mul_assoc]

def dilate (k : ℝ) (M : Sym) : Sym := ⟨k*M.a,k*M.b,k*M.d⟩
def mix (M N : Sym) : Sym := ⟨C.r*M.a+C.h*N.a,C.r*M.b+C.h*N.b,C.r*M.d+C.h*N.d⟩

theorem det_dilate (k : ℝ) (M : Sym) : (dilate k M).det = k^2*M.det := by
  simp only [dilate,Sym.det]; ring

theorem good_dilate {k : ℝ} {M : Sym} (hk : 0 < k) (hm : good M) : good (dilate k M) :=
  ⟨mul_pos hk hm.1,mul_pos hk hm.2.1,by rw [det_dilate]; exact mul_pos (sq_pos_of_pos hk) hm.2.2⟩

theorem pdf_dilate {k : ℝ} {M : Sym} (hk : 0 < k) (hm : good M) (T : ℝ) (p : Point) :
    pdf T (dilate k M) p = pdf (k*T) M p := by
  have hd := hm.2.2
  have he : quadratic (dual (dilate k M)) p.1 p.2 = quadratic (dual M) p.1 p.2 / k := by
    simp only [quadratic,dual,det_dilate]
    simp only [dilate]
    field_simp; ring
  unfold pdf spatial
  rw [he,det_dilate,sqrt_mul (sq_nonneg _),Real.sqrt_sq hk.le,← neg_div,div_div,
    show π*T*(k*√M.det)=π*(k*T)*√M.det by ring]

theorem convolve {M N : Sym} (hm : good M) (hn : good N) {T : ℝ} (ht : 0 < T) (p : Point) :
    (∫⁻ x, pdf (2*(T*C.r)) M x * pdf (2*(T*C.h)) N (x-p)) = pdf (2*T) (mix C M N) p := by
  have hr := mul_pos two_pos C.rp
  have hh := mul_pos two_pos C.hp
  have e : midM (dilate (2*C.r) M) (dilate (2*C.h) N) = mix C M N := by
    apply sym_eq <;> simp only [midM,dilate,mix] <;> ring
  have h := convolution (good_dilate hr hm) (good_dilate hh hn) ht p
  simp only [pdf_dilate hr hm,pdf_dilate hh hn,e,show 2*C.r*T=2*(T*C.r) by ring,
    show 2*C.h*T=2*(T*C.h) by ring] at h
  exact h

theorem mix_meas {X : Type*} [MeasurableSpace X] {F G : X → Sym}
    (h : MeasSym F) (k : MeasSym G) : MeasSym (fun x => mix C (F x) (G x)) :=
  ⟨(measurable_const.mul h.a).add (measurable_const.mul k.a),
   (measurable_const.mul h.b).add (measurable_const.mul k.b),
   (measurable_const.mul h.d).add (measurable_const.mul k.d)⟩

end Cut
end Sew
end Lift
end Vision
end BridgeSpectrum
