import SignalFatou

/-! Universal spatial mass of a long ridge paired with a normalized short Gaussian. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology
namespace BridgeSpectrum
namespace Vision
namespace Lift
namespace Trial
open Pair
open Sew Sew.Regularity
open scoped ENNReal

open Pair.Rotating

def weighted (M : Sym) := plusM (dual M) ⟨1/2/prD,0,0⟩

theorem weighted_det {M : Sym} (hm : good M) (ha : M.a = 1) :
    (weighted M).det = (1+1/(2*prD))/M.det := by
  have hd := hm.2.2
  have hp := prD_pos
  have he : (weighted M).det = (1+M.a/(2*prD))/M.det := by
    change (M.d/M.det+1/2/prD)*(M.a/M.det+0) - (-M.b/M.det+0)^2 = _
    field_simp
    simp only [Sym.det]
    ring
  rw [he,ha]

theorem ridge_integral {M : Sym} (hm : good M) (ha : M.a = 1) :
    (∫⁻ y : Point, ENNReal.ofReal (2*ridge y.1*bell M y.1 y.2)) = ENNReal.ofReal prK := by
  have hd := hm.2.2
  have hp := prD_pos
  have hn : 0 < (weighted M).a := add_pos (div_pos hm.2.1 hd) (by positivity)
  have hw : 0 < (weighted M).det := by rw [weighted_det hm ha]; positivity
  let c := 2*(1/(π*√prD))*(1/(π*√M.det))
  have hc : 0 ≤ c := by unfold c; positivity
  have he (x y : ℝ) : 2*ridge x*bell M x y =
      c * exp (-quadratic (weighted M) x y / 1) := by
    have hh : -quadratic (weighted M) x y / 1 =
        -(1/2/prD*x^2) + -quadratic (dual M) x y := by
      simp only [quadratic,weighted,plusM]
      ring
    rw [hh,exp_add]
    unfold c ridge bell
    ring
  have hh : Measurable (fun y : Point => ENNReal.ofReal (2*ridge y.1*bell M y.1 y.2)) := by
    unfold ridge bell quadratic
    fun_prop
  refine (lintegral_prod_symm _ (μ := volume) (ν := volume) hh.aemeasurable).trans ?_
  simp_rw [he,ENNReal.ofReal_mul hc,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [plane_integral hn hw one_pos,← ENNReal.ofReal_mul hc,weighted_det hm ha,
    sqrt_div (by positivity)]
  congr 1
  unfold c prK
  field_simp
  ring

end Trial
end Lift
end Vision
end BridgeSpectrum
