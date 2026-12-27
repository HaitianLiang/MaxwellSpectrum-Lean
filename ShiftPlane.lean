import PlanePair

/-! Gaussian convolution at arbitrary spatial displacement, by exact completion of the square. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology
namespace BridgeSpectrum
namespace Vision
namespace Lift
open Pair.Rotating

namespace Sew
open scoped ENNReal

namespace Offset

def act (M : Sym) (q : Point) : Point := (M.a*q.1+M.b*q.2,M.b*q.1+M.d*q.2)
def form (M : Sym) (q : Point) := quadratic M q.1 q.2

theorem inv_act {M : Sym} (h : good M) (w : Point) : act M (act (dual M) w) = w := by
  have h₀ := h.2.2
  ext <;> simp only [act,dual] <;> field_simp <;> unfold Sym.det <;> ring

theorem shift {M : Sym} (h : good M) (x w : Point) :
    form (dual M) (x+act M w) =
      form (dual M) x + 2*(x.1*w.1+x.2*w.2) + form M w := by
  have h₀ := h.2.2
  simp only [form,act,dual,quadratic,Prod.fst_add,Prod.snd_add]
  field_simp
  unfold Sym.det
  ring

theorem half_form (M N : Sym) (q : Point) :
    form (dual (midM M N)) q = 2*form (dual (plusM M N)) q := by
  have e : (midM M N).det = (plusM M N).det / 4 := by simp only [midM,plusM,Sym.det]; ring
  simp only [form,quadratic,dual,e]
  generalize (plusM M N).det = D
  simp only [midM,plusM,div_eq_mul_inv, mul_inv,inv_inv]
  ring

theorem square {M N : Sym} (hm : good M) (hn : good N) (x q : Point) :
    let w := act (dual (plusM M N)) q
    form (dual M) (x+act M w) + form (dual N) (x+act M w-q) =
    form (dual M) x + form (dual N) x + form (dual (midM M N)) q / 2 := by
  let L := plusM M N
  let w := act (dual L) q
  have e : act M w + act N w = q := by
    refine Eq.trans ?_ (inv_act (plus_good hm hn) q)
    change act M w + act N w = act L w
    ext <;> simp only [act,L,plusM,Prod.fst_add,Prod.snd_add] <;> ring
  have es : x+act M w-q = x+act N (-w) := by
    have eu : act N (-w) = -act N w := by
      ext <;> simp only [act,Prod.fst_neg,Prod.snd_neg] <;> ring
    rw [eu,← e]; abel
  have hq : form M w + form N w = form (dual L) q := by
    calc
      _ = (act M w + act N w).1*w.1+(act M w + act N w).2*w.2 := by
        simp only [form,quadratic,act,Prod.fst_add,Prod.snd_add]; ring
      _ = _ := by rw [e]; simp only [w,form,quadratic,act]; ring
  dsimp only
  rw [es,shift hm,shift hn,half_form]
  change form (dual M) x + 2*(x.1*w.1+x.2*w.2) + form M w +
    (form (dual N) x + 2*(x.1*(-w).1+x.2*(-w).2)+form N (-w)) = _
  have he : form N (-w) = form N w := by simp only [form,quadratic,Prod.fst_neg,Prod.snd_neg]; ring
  rw [he,Prod.fst_neg,Prod.snd_neg]
  change form M w + form N w = form (dual (plusM M N)) q at hq
  linarith only [hq]

def pdf (T : ℝ) (M : Sym) (q : Point) := spatial T M q.1 q.2

theorem product {M N : Sym} (hm : good M) (hn : good N) (T : ℝ) (x q : Point) :
    let y := x+act M (act (dual (plusM M N)) q)
    pdf T M y * pdf T N (y-q) = ENNReal.ofReal (exp (-form (dual (midM M N)) q/(2*T))) *
      (pdf T M x * pdf T N x) := by
  let y := x+act M (act (dual (plusM M N)) q)
  have e : exp (-form (dual M) y / T) * exp (-form (dual N) (y-q) / T) =
      exp (-form (dual (midM M N)) q/(2*T)) *
        (exp (-form (dual M) x / T)*exp (-form (dual N) x / T)) := by
    rw [← exp_add,← exp_add,← exp_add,← add_div,← neg_add]
    have he := square hm hn x q
    change form (dual M) y + form (dual N) (y-q) = _ at he
    rw [he]
    congr 1
    ring
  have he := congrArg ENNReal.ofReal e
  simp only [ENNReal.ofReal_mul (exp_pos _).le] at he
  dsimp only
  unfold pdf spatial
  rw [mul_mul_mul_comm, mul_mul_mul_comm (ENNReal.ofReal (1/(π*T*√M.det))) _ _ (ENNReal.ofReal (exp (-quadratic (dual N) x.1 x.2/T)))]
  unfold form y at he
  rw [he]
  unfold form
  ac_rfl

theorem convolution {M N : Sym} (hm : good M) (hn : good N) {T : ℝ} (ht : 0 < T) (q : Point) :
    (∫⁻ x, pdf T M x * pdf T N (x-q)) = pdf (2*T) (midM M N) q := by
  let y := act M (act (dual (plusM M N)) q)
  rw [← lintegral_add_right_eq_self (fun x => pdf T M x * pdf T N (x-q)) y]
  simp_rw [show ∀ x, pdf T M (x+y) * pdf T N (x+y-q) = _ from fun x => product hm hn T x q]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have h : (∫⁻ x, pdf T M x * pdf T N x) = ENNReal.ofReal (amplitude (midM M N)/T) :=
    spatial_integral hm hn ht
  rw [h,mul_comm]
  unfold pdf spatial amplitude form
  rw [div_div,show 2*π*√(midM M N).det*T=π*(2*T)*√(midM M N).det by ring]

end Offset

end Sew

end Lift
end Vision
end BridgeSpectrum

