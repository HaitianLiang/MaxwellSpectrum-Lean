import UnitPlane

/-! A full Laplace transform for the planar conditional distribution, including the mixed covariance. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology
namespace BridgeSpectrum
namespace Vision
namespace Lift
open Pair.Rotating

namespace Sew
open scoped ENNReal

def planar (T : ℝ) (M : Sym) : Measure Point :=
  (volume : Measure Point).withDensity (fun q => spatial T M q.1 q.2)

theorem planar_prob {T : ℝ} (ht : 0 < T) {M : Sym} (hm : good M) :
    IsProbabilityMeasure (planar T M) := by
  constructor
  rw [planar,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ]
  exact spatial_unit hm ht

theorem planar_test (T : ℝ) (M : Sym) {f : Point → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ q, f q ∂planar T M) = ∫⁻ q : Point, spatial T M q.1 q.2 * f q := by
  have h : MeasSym (fun _ : Point => M) := ⟨measurable_const,measurable_const,measurable_const⟩
  exact lintegral_withDensity_eq_lintegral_mul _ (h.spatialM T measurable_id) hf

def drift (T : ℝ) (M : Sym) (u v : ℝ) : Point :=
  (T/2*(M.a*u+M.b*v),T/2*(M.b*u+M.d*v))

theorem complete {T : ℝ} (ht : 0 < T) {M : Sym} (hm : good M) (u v : ℝ) (q : Point) :
    -quadratic (dual M) q.1 q.2 / T + (u*q.1+v*q.2) =
    T/4*quadratic M u v + -quadratic (dual M)
      (q-drift T M u v).1 (q-drift T M u v).2 / T := by
  have hd := hm.2.2
  simp only [quadratic,dual,Prod.fst_sub,Prod.snd_sub,drift]
  field_simp
  unfold Sym.det
  ring

theorem planar_mgf {T : ℝ} (ht : 0 < T) {M : Sym} (hm : good M) (u v : ℝ) :
    (∫⁻ q, ENNReal.ofReal (exp (u*q.1+v*q.2)) ∂planar T M) =
      ENNReal.ofReal (exp (T/4*quadratic M u v)) := by
  rw [planar_test T M (by fun_prop)]
  let g := fun q : Point => spatial T M q.1 q.2
  let c := ENNReal.ofReal (exp (T/4*quadratic M u v))
  calc
    _ = ∫⁻ q, c * g (q-drift T M u v) := by
      apply lintegral_congr
      intro q
      unfold g c spatial
      rw [mul_assoc,← ENNReal.ofReal_mul (exp_pos _).le,← exp_add,complete ht hm u v,exp_add,
        ENNReal.ofReal_mul (exp_pos _).le]
      ac_rfl
    _ = c := by
      rw [lintegral_const_mul' _ _ (show c ≠ ⊤ from ENNReal.ofReal_ne_top),
        lintegral_sub_right_eq_self g,show (∫⁻ q, g q) = 1 from spatial_unit hm ht,mul_one]

end Sew

end Lift
end Vision
end BridgeSpectrum

