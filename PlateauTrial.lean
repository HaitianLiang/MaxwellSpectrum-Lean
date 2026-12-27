import AngularTrial

/-! Closed trial satisfying the exact plateau condition, with a bound by the mass of an adjustable thin layer. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology ContDiff
namespace BridgeSpectrum
namespace Vision
namespace Lift
namespace Trial
open Pair

theorem in_sector {d : ℝ} (hd : |d-π/2| ≤ 1/4) {z : Pose} (hz : z ∈ fundamental)
    (h : 1/2 < sin (2*z.2.2)) : z ∈ sectorPlus d := by
  have ho : 0 ≤ z.2.2 := hz.1
  have hx : z.2.2 < π := hz.2
  refine mem_iUnion.mpr ⟨0,?_⟩
  have h₁ := Real.sin_le (by linarith : 0 ≤ 2*z.2.2)
  change d-π/2 < z.2.2 - (↑(0:ℤ):ℝ)*π ∧ z.2.2 - (↑(0:ℤ):ℝ)*π < π/2
  simp only [Int.cast_zero,zero_mul,sub_zero]
  refine ⟨by linarith [(abs_le.mp hd).2],?_⟩
  by_contra! he
  have hn := Real.sin_nonneg_of_nonneg_of_le_pi
    (by linarith : 0 ≤ 2*π - 2*z.2.2) (by linarith)
  rw [sin_two_pi_sub] at hn
  linarith

theorem out_sector {d : ℝ} (hd : |d-π/2| ≤ 1/4) {z : Pose} (hz : z ∈ fundamental)
    (h : sin (2*z.2.2) < -(1/2)) : z ∉ sectorPlus d := by
  have ho : 0 ≤ z.2.2 := hz.1
  have hx : z.2.2 < π := hz.2
  have ha : π/2 < z.2.2 := by
    by_contra! he
    linarith [Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ 2*z.2.2) (by linarith)]
  have h₁ := Real.sin_le (by linarith : 0 ≤ 2*π-2*z.2.2)
  rw [sin_two_pi_sub] at h₁
  intro hm
  obtain ⟨j,hj⟩ := mem_iUnion.mp hm
  change d-π/2 < z.2.2 - j*π ∧ z.2.2 - j*π < π/2 at hj
  by_cases hp : j ≤ 0
  · have h' : (j:ℝ) ≤ 0 := by exact_mod_cast hp
    linarith [mul_nonpos_of_nonpos_of_nonneg h' pi_pos.le,hj.2]
  · have h' : 1 ≤ (j:ℝ) := by exact_mod_cast (show 1 ≤ j by omega)
    linarith [mul_le_mul_of_nonneg_right h' pi_pos.le,hj.1,(abs_le.mp hd).1]

theorem match_sector {r d : ℝ} (hr : 0 < r) (hu : r ≤ 1/2) (hd : |d-π/2| ≤ 1/4)
    {z : Pose} (hz : z ∈ fundamental) (ho : z ∉ layer) :
    step r z = (sectorPlus d)ᶜ.indicator (fun _ => (1:ℝ)) z := by
  change ¬ |sin (2*z.2.2)| ≤ 1/2 at ho
  rcases lt_abs.mp (not_le.mp ho) with h|h
  · rw [step_zero hr (hu.trans h.le),indicator_of_not_mem (show z ∉ (sectorPlus d)ᶜ from fun h' => h' (in_sector hd hz h))]
  · have h' : sin (2*z.2.2) < -(1/2) := by linarith
    rw [step_one hr (by linarith),indicator_of_mem (mem_compl (out_sector hd hz h'))]

variable {K : Kernel Pose}
theorem support_law (hvol : K.vol = (volume : Measure Pose).restrict fundamental)
    (p : Parameters K) : ∀ᵐ z ∂p.law, z ∈ fundamental := by
  have h : p.law ≪ K.vol := by
    intro s hs
    unfold Parameters.law Kernel.mid
    rw [Measure.smul_apply,withDensity_absolutelyContinuous _ _ hs,smul_zero]
  apply h.ae_le
  rw [hvol]
  exact ae_restrict_mem fundamental_measurable

theorem trial (hvol : K.vol = (volume : Measure Pose).restrict fundamental)
    (hK : SmoothKernel K) : ∃ C : ℝ, 0 ≤ C ∧ ∀ p : Parameters K, |p.angle-π/2| ≤ 1/4 →
      ∀ r : ℝ, 0 < r → r ≤ 1/2 → ∃ u : (frame hvol hK p).domain,
      Plateau p ((frame hvol hK p).evaluation u) ∧
      (∑ i, ‖(frame hvol hK p).derivative i u‖^2) ≤ (C/r)^2 * p.law.real (thin r) := by
  obtain ⟨C,hC,hb⟩ := universal_slope
  refine ⟨C,hC,?_⟩
  intro p hp r hr hu
  let w : Test := ⟨step r,step_smooth _,step_period _,fun _ =>
    ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩,C/r,hb r hr⟩
  obtain ⟨u,hv,hd⟩ := w.closed (p.regular hvol hK)
  let A := frame hvol hK p
  refine ⟨u,?_,?_⟩
  · filter_upwards [hv,support_law hvol p] with z hz hmem
    change A.evaluation u z = w.f z at hz
    rw [hz]; exact ⟨w.unit _,match_sector hr hu hp hmem⟩
  · have he : A.derivative 0 u = 0 := by
      apply Lp.ext
      exact ((hd 0).trans (show differentiate 0 w.f =ᵐ[p.law] (fun _ => (0:ℝ)) from
        Eventually.of_forall (step_horizontal hr))).trans (Lp.coeFn_zero ℝ 2 p.law).symm
    rw [Fin.sum_univ_two,he,norm_zero,zero_pow (by norm_num : (2:ℕ) ≠ 0),zero_add,l2_square]
    have hle : (fun z => (A.derivative 1 u z)^2) ≤ᵐ[p.law]
        (thin r).indicator (fun _ => (C/r)^2) := by
      filter_upwards [hd 1] with z hz
      change A.derivative 1 u z = differentiate 1 (step r) z at hz
      change (A.derivative 1 u z)^2 ≤ _
      rw [hz]
      by_cases h : z ∈ thin r
      · rw [indicator_of_mem h,← sq_abs,← Real.norm_eq_abs]
        exact pow_le_pow_left₀ (norm_nonneg _) (hb r hr 1 z) _
      · rw [indicator_of_not_mem h,zero_off hr h]; norm_num
    have hi := integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
      ((integrable_const _).indicator (thin_meas r)) hle
    rw [integral_indicator (thin_meas r),setIntegral_const,smul_eq_mul,mul_comm] at hi
    exact hi

end Trial
end Lift
end Vision
end BridgeSpectrum

