import BridgeCovariance

/-! Two dimensional Gaussian integration. T denotes twice the duration of a leg. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology
namespace BridgeSpectrum
namespace Vision
namespace Lift
open Pair.Rotating

namespace Sew
open scoped ENNReal

def good (M : Sym) := 0 < M.a ∧ 0 < M.d ∧ 0 < M.det

def plusM (M N : Sym) : Sym := ⟨M.a+N.a,M.b+N.b,M.d+N.d⟩
def midM (M N : Sym) : Sym := ⟨(M.a+N.a)/2,(M.b+N.b)/2,(M.d+N.d)/2⟩
def dual (M : Sym) : Sym := ⟨M.d/M.det,-M.b/M.det,M.a/M.det⟩
def spatial (T : ℝ) (M : Sym) (x y : ℝ) :=
  ENNReal.ofReal (1/(π*T*√M.det)) * ENNReal.ofReal (exp (-quadratic (dual M) x y / T))
def amplitude (M : Sym) := 1/(2*π*√M.det)

theorem plus_good {M N : Sym} (hm : good M) (hn : good N) : good (plusM M N) := by
  obtain ⟨ha,hb,hc⟩ := hm
  obtain ⟨he,hf,hg⟩ := hn
  refine ⟨add_pos ha he,add_pos hb hf,?_⟩
  have h : M.a*N.a*(plusM M N).det =
      (M.a+N.a)*(N.a*M.det+M.a*N.det)+(M.a*N.b-N.a*M.b)^2 := by
    simp only [plusM,Sym.det]; ring
  apply pos_of_mul_pos_right _ (mul_pos ha he).le
  rw [h]; positivity

theorem dual_det {M N : Sym} (hm : good M) (hn : good N) :
    (plusM (dual M) (dual N)).det = (plusM M N).det / (M.det*N.det) := by
  have hM := hm.2.2; have hN := hn.2.2
  change (M.d/M.det + N.d/N.det)*(M.a/M.det+N.a/N.det) -
    (-M.b/M.det + -N.b/N.det)^2 = _
  field_simp
  simp only [Sym.det,plusM]
  ring

theorem shift_integral {b : ℝ} (hb : 0 < b) (a : ℝ) :
    (∫⁻ x : ℝ, ENNReal.ofReal (exp (-b*(x+a)^2))) = ENNReal.ofReal (√(π/b)) := by
  have h := lintegral_add_right_eq_self (μ := (volume : Measure ℝ)) (fun x : ℝ => ENNReal.ofReal (exp (-b*x^2))) a
  refine h.trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_mul_sq hb)
    (Eventually.of_forall fun _ => (exp_pos _).le),integral_gaussian]

theorem plane_integral {M : Sym} (ha : 0 < M.a) (hd : 0 < M.det) {T : ℝ} (ht : 0 < T) :
    (∫⁻ y, ∫⁻ x, ENNReal.ofReal (exp (-quadratic M x y / T))) =
      ENNReal.ofReal (π*T/√M.det) := by
  have he (x y : ℝ) : -quadratic M x y / T =
      -(M.det/(M.a*T))*y^2 + -(M.a/T)*(x+M.b*y/M.a)^2 := by
    unfold quadratic Sym.det
    field_simp; ring
  have h (y : ℝ) : (∫⁻ x, ENNReal.ofReal (exp (-quadratic M x y / T))) =
      ENNReal.ofReal (exp (-(M.det/(M.a*T))*y^2))*ENNReal.ofReal (√(π/(M.a/T))) := by
    simp_rw [he,exp_add,ENNReal.ofReal_mul (exp_pos _).le]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,shift_integral (by positivity)]
  simp_rw [h]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  have hz := shift_integral (b := M.det/(M.a*T)) (by positivity) 0
  simp only [add_zero] at hz
  rw [hz,← ENNReal.ofReal_mul (sqrt_nonneg _),← sqrt_mul (by positivity)]
  congr 1
  rw [show π/(M.det/(M.a*T))*(π/(M.a/T)) = (π*T)^2/M.det by field_simp; ring,
    sqrt_div (by positivity),Real.sqrt_sq (by positivity)]

theorem overlap {M N : Sym} (hm : good M) (hn : good N) {T : ℝ} (ht : 0 < T) :
    (∫⁻ y, ∫⁻ x, spatial T M x y * spatial T N x y) =
      ENNReal.ofReal (amplitude (midM M N)/T) := by
  have hM := hm.2.2; have hN := hn.2.2
  have hS := (plus_good hm hn).2.2
  have ha : 0 < (plusM (dual M) (dual N)).a :=
    add_pos (div_pos hm.2.1 hM) (div_pos hn.2.1 hN)
  have hd : 0 < (plusM (dual M) (dual N)).det := by rw [dual_det hm hn]; positivity
  let c := ENNReal.ofReal (1/(π*T*√M.det))*ENNReal.ofReal (1/(π*T*√N.det))
  have he (x y : ℝ) : spatial T M x y * spatial T N x y =
      c * ENNReal.ofReal (exp (-quadratic (plusM (dual M) (dual N)) x y / T)) := by
    rw [spatial,spatial,mul_mul_mul_comm,← ENNReal.ofReal_mul (exp_pos _).le,← exp_add]
    unfold c
    congr 3
    simp only [quadratic,plusM]
    ring
  have hc : c ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  simp_rw [he, lintegral_const_mul' c _ hc]
  rw [plane_integral ha hd ht,dual_det hm hn]
  unfold c amplitude
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hmid : (midM M N).det = (plusM M N).det/4 := by
    simp only [midM,plusM,Sym.det]; ring
  rw [hmid,sqrt_div hS.le,sqrt_mul hM.le,sqrt_div hS.le,show √(4:ℝ) = 2 by rw [show (4:ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num)]]
  field_simp
  ring

end Sew

end Lift
end Vision
end BridgeSpectrum

