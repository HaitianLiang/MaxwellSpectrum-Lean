import FlowSteps

/-! Rotation of the full conditional planar law into the initial horizontal frame. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology
namespace BridgeSpectrum
namespace Vision
namespace Lift
open Pair.Rotating
namespace Sew
open scoped ENNReal
namespace Regularity
open Metric

def spin (a : ℝ) (q : Point) : Point := (cos a*q.1 - sin a*q.2,sin a*q.1 + cos a*q.2)

theorem spin_volume (a : ℝ) : MeasurePreserving (spin a) volume volume := by
  let R : Point →ₗ[ℝ] Point :=
    Matrix.toLin (Basis.finTwoProd ℝ) (Basis.finTwoProd ℝ) !![cos a, -sin a; sin a, cos a]
  have h : ⇑R = spin a := by
    funext q
    simp [R,Matrix.toLin_finTwoProd_apply,spin,sub_eq_add_neg]
  have e : LinearMap.det R = 1 := by
    rw [← LinearMap.det_toMatrix (Basis.finTwoProd ℝ)]
    simp [R,Matrix.det_fin_two]
    nlinarith [Real.sin_sq_add_cos_sq a]
  constructor
  · unfold spin; fun_prop
  rw [← h,Measure.map_linearMap_addHaar_eq_smul_addHaar _ (show LinearMap.det R ≠ 0 by rw [e]; norm_num),e]
  simp

theorem spin_spatial {φ : ℝ → ℝ} (hc : Continuous φ) (T a : ℝ) (q : Point) :
    spatial T (covariance (fun u => a+φ u)) (spin a q).1 (spin a q).2 =
    spatial T (covariance φ) q.1 q.2 := by
  have ha : Continuous (fun u => a+φ u) := continuous_const.add hc
  have hd : (covariance (fun u => a+φ u)).det = (covariance φ).det := by
    apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
    rw [← turn_formula ha,← turn_formula hc]
    exact integral_congr_ae (Eventually.of_forall fun y => by simp [Sew.turn])
  have he (M : Sym) (x y : ℝ) :
      quadratic (dual M) x y = quadratic M (-y) x / M.det := by
    simp only [quadratic,dual,div_eq_mul_inv]; ring
  unfold spatial
  rw [he,he,hd,integrate_quad ha,integrate_quad hc]
  have e : sample (fun u => a+φ u) (-(spin a q).2) (spin a q).1 = sample φ (-q.2) q.1 := by
    funext u
    simp only [sample,spin,Real.cos_add,Real.sin_add]
    congr 1
    linear_combination (q.1*sin (φ u)-q.2*cos (φ u))*Real.sin_sq_add_cos_sq a
  rw [e]

theorem spin_planar {φ : ℝ → ℝ} (hc : Continuous φ) (T a : ℝ)
    {g : Point → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ q, g q ∂planar T (covariance (fun u => a+φ u))) =
    ∫⁻ q, g (spin a q) ∂planar T (covariance φ) := by
  have hm : MeasSym (fun _ : Point => covariance (fun u => a+φ u)) :=
    ⟨measurable_const,measurable_const,measurable_const⟩
  rw [planar_test T _ hg,planar_test T _ (f := fun q => g (spin a q)) (hg.comp (spin_volume a).measurable)]
  refine ((spin_volume a).lintegral_comp (f := fun q =>
    spatial T (covariance (fun u => a+φ u)) q.1 q.2 * g q)
    ((hm.spatialM T measurable_id).mul hg)).symm.trans ?_
  exact lintegral_congr fun q => congrArg (· * g (spin a q)) (spin_spatial hc T a q)

end Regularity
end Sew
end Lift
end Vision
end BridgeSpectrum
