import WindSandwich

/-! A two-sample rotation implemented by three translations and Tonelli. No Gaussian invariance is assumed. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


abbrev WindPair (n : ℕ) := Coord n × Coord n

abbrev windVol (n : ℕ) : Measure (WindPair n) := (volume : Measure (Coord n)).prod volume

def shearX (a : ℝ) (p : WindPair n) : WindPair n := (p.1 + a • p.2,p.2)
def shearY (a : ℝ) (p : WindPair n) : WindPair n := (p.1,p.2 + a • p.1)

theorem shearX_meas (a : ℝ) : Measurable (shearX (n := n) a) := by unfold shearX; fun_prop
theorem shearY_meas (a : ℝ) : Measurable (shearY (n := n) a) := by unfold shearY; fun_prop

theorem shearX_pres (a : ℝ) {G : WindPair n → ℝ≥0∞} (hg : Measurable G) :
    (∫⁻ p, G (shearX a p) ∂windVol n) = ∫⁻ p, G p ∂windVol n := by
  have hh : Measurable (fun p => G (shearX a p)) := hg.comp (shearX_meas a)
  rw [windVol,lintegral_prod_symm _ hh.aemeasurable,
    lintegral_prod_symm _ hg.aemeasurable]
  exact lintegral_congr fun y => lintegral_add_right_eq_self (fun x => G (x,y)) (a • y)

theorem shearY_pres (a : ℝ) {G : WindPair n → ℝ≥0∞} (hg : Measurable G) :
    (∫⁻ p, G (shearY a p) ∂windVol n) = ∫⁻ p, G p ∂windVol n := by
  have hh : Measurable (fun p => G (shearY a p)) := hg.comp (shearY_meas a)
  rw [windVol,lintegral_prod _ hh.aemeasurable,
    lintegral_prod _ hg.aemeasurable]
  exact lintegral_congr fun x => lintegral_add_right_eq_self (fun y => G (x,y)) (a • x)

def windTurn (u : ℝ) (p : WindPair n) : WindPair n :=
  (cos u • p.1 + sin u • p.2, cos u • p.2 - sin u • p.1)

theorem windTurn_cont : Continuous (Function.uncurry (windTurn (n := n))) := by
  unfold Function.uncurry windTurn
  fun_prop

theorem windTurn_pres {u : ℝ} (hu : 0 ≤ cos u) {G : WindPair n → ℝ≥0∞}
    (hg : Measurable G) :
    (∫⁻ p, G (windTurn u p) ∂windVol n) = ∫⁻ p, G p ∂windVol n := by
  let a := sin u/(1+cos u)
  have ha : a*sin u = 1-cos u := by
    unfold a
    field_simp
    nlinarith [sin_sq_add_cos_sq u]
  have hb : a*(1+cos u) = sin u := div_mul_cancel₀ _ (by positivity)
  have he (p : WindPair n) : windTurn u p = shearX a (shearY (-sin u) (shearX a p)) := by
    have h : p.2 + (-sin u) • (p.1 + a • p.2) = cos u • p.2 - sin u • p.1 := by
      rw [smul_add,smul_smul,neg_mul,mul_comm (sin u),ha]
      module
    simp only [shearX,shearY,h,windTurn,Prod.mk.injEq,and_true]
    rw [smul_sub,smul_smul,smul_smul,ha,show a*cos u = sin u-a by linarith]
    module
  simp_rw [he]
  exact (shearX_pres a (hg.comp (shearX_meas a) |>.comp (shearY_meas _))).trans
    ((shearY_pres _ (hg.comp (shearX_meas a))).trans (shearX_pres _ hg))

end Roots
end MaxwellNetwork
