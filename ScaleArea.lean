import ScaledWindow

/-! Exact anisotropic change of variables on both gates. -/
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

theorem scale_real {t : ℝ} (ht : 0 < t) {F : ℝ → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ x, ENNReal.ofReal t * F (t*x)) = ∫⁻ x, F x := by
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_map hf (measurable_const_mul t),← smul_eq_mul,← lintegral_smul_measure]
  have h := Real.smul_map_volume_mul_left ht.ne'
  rw [abs_of_pos ht] at h
  rw [h]

theorem area_direct {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {F : Point → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ y : Point, ENNReal.ofReal (a*b) * F (a*y.1,b*y.2)) = ∫⁻ y, F y := by
  have hc : Measurable (fun y : Point => ENNReal.ofReal (a*b)*F (a*y.1,b*y.2)) :=
    measurable_const.mul (hf.comp (by fun_prop))
  change (∫⁻ y : Point, ENNReal.ofReal (a*b) * F (a*y.1,b*y.2) ∂volume.prod volume) = ∫⁻ y, F y ∂volume.prod volume
  rw [lintegral_prod _ hc.aemeasurable,lintegral_prod _ hf.aemeasurable]
  have he (x : ℝ) : (∫⁻ y, ENNReal.ofReal (a*b)*F (a*x,b*y)) =
      ENNReal.ofReal a * ∫⁻ y, F (a*x,y) := by
    rw [ENNReal.ofReal_mul ha.le]
    simp_rw [mul_assoc]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact congrArg _ (scale_real hb (F := fun z => F (a*x,z))
      (hf.comp (measurable_const.prodMk measurable_id)))
  simp only [he]
  exact scale_real ha hf.lintegral_prod_right'

theorem area_place (i : Bool) {t : ℝ} (ht : 0 < t)
    {F : Point → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ y, ENNReal.ofReal (t*√t) * F (place i t y)) = ∫⁻ y, F y := by
  rw [mul_comm t]
  cases i
  · exact area_direct (sqrt_pos_of_pos ht) ht hf
  · have he := area_direct (sqrt_pos_of_pos ht) ht (hf.comp measurable_swap)
    refine he.trans ?_
    exact Measure.measurePreserving_swap.lintegral_comp_emb MeasurableEquiv.prodComm.measurableEmbedding _

theorem place_cont (i : Bool) (t : ℝ) : Continuous (place i t) := by
  cases i <;> unfold place <;> simp only [Bool.false_eq_true,if_false,if_true] <;> fun_prop

theorem place_inside (i : Bool) (y : Point) {ι : Type*} {l : Filter ι} {T : ι → ℝ}
    (ht : Tendsto T l (𝓝[>] 0)) : ∀ᶠ j in l, place i (T j) y ∈ inside := by
  have h := (tendsto_nhdsWithin_iff.mp ht).1
  have he : Tendsto (fun j => place i (T j) y) l (𝓝 (0:Point)) := by
    cases i
    · simpa [place] using (h.sqrt.mul_const y.1).prodMk_nhds (h.mul_const y.2)
    · simpa [place] using (h.mul_const y.2).prodMk_nhds (h.sqrt.mul_const y.1)
  have ho : IsOpen inside := isOpen_lt (show Continuous (fun q : Point => q.1^2+q.2^2) by fun_prop)
    continuous_const
  exact he.eventually (ho.mem_nhds (by simp [inside]))

end Trial
end Lift
end Vision
end BridgeSpectrum
