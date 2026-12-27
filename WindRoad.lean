import WindMoment

/-! The exact cost along an entire interpolating family, including the complement of every bounded tube. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


def windToll (T : ℝ) (i j : Fin n) :=
  ENNReal.ofReal (exp (lengthSq (halfRay j - halfRay i)/(2*T)))

theorem windToll_same (T : ℝ) (i : Fin n) : windToll T i i = 1 := by
  simp [windToll,lengthSq]

theorem windToll_pair (T : ℝ) {i j : Fin n} (hij : i ≠ j) :
    windToll T i j = ENNReal.ofReal (exp (1/(4*T))) := by
  unfold windToll halfRay
  rw [contact_delta,root_length hij.symm,show (1/2:ℝ)/(2*T) = 1/(4*T) by ring]

theorem wind_near (y : Coord n) (i j : Fin n) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    ∃ k ∈ ({i,j} : Finset (Fin n)), lengthSq (y-halfRay k) ≤
      lengthSq (y-route i j s) + lengthSq (halfRay j-halfRay i)/4 := by
  have he : (1-s) * lengthSq (y-halfRay i) + s * lengthSq (y-halfRay j) =
      lengthSq (y-route i j s) + s*(1-s) * lengthSq (halfRay j-halfRay i) := by
    unfold lengthSq
    rw [mul_sum,mul_sum,← sum_add_distrib,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun l _ => ?_
    simp only [Pi.sub_apply,route,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have hh : s*(1-s) * lengthSq (halfRay j-halfRay i) ≤ lengthSq (halfRay j-halfRay i)/4 := by
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (s-1/2)]) (sum_nonneg fun _ _ => sq_nonneg _)
  rcases le_total (lengthSq (y-halfRay i)) (lengthSq (y-halfRay j)) with h|h
  · exact ⟨i,by simp,by nlinarith [mul_le_mul_of_nonneg_left h hs.1]⟩
  exact ⟨j,by simp,by nlinarith [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hs.2)]⟩

def windKernel (t : ℝ) (c y : Coord n) := (radial t (y-c) * radial t (y-c)) / radial t y

theorem windKernel_meas (t : ℝ) (c : Coord n) : Measurable (windKernel t c) :=
  let h := (radial_meas t).comp (measurable_id.sub_const c)
  (h.mul h).div (radial_meas _)

theorem wind_shifted {t : ℝ} (ht : 0 < t) {c : Coord n} (hc : ∑ i, c i = 0)
    {f : Torus n → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f (project (offset t x + c)) ∂windBase n) =
      ∫⁻ y, windKernel t c y * f (project y) ∂angleLaw n t := by
  let g (y : Coord n) := radial t (y-c) * f (project y) / radial t y
  have hg : Measurable g := (((radial_meas t).comp (measurable_id.sub_const c)).mul
    (hf.comp project_meas)).div (radial_meas _)
  have he (y) : radial t (y+c) * g (y+c) = radial t y * f (project (y+c)) := by
    unfold g
    rw [ENNReal.mul_div_cancel (radial_pos _ _).ne' ENNReal.ofReal_ne_top,add_sub_cancel_right]
  rw [windBase_eq ht (F := fun y => f (project (y+c)))
    (hf.comp (project_meas.comp (measurable_id.add_const c)))]
  simp_rw [← he]
  rw [angle_translate ht hc hg]
  refine lintegral_congr fun y => ?_
  unfold g windKernel
  simp only [div_eq_mul_inv]
  ac_rfl

theorem wind_kernel_bound {T : ℝ} (ht : 0 < T) (i j : Fin n)
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) (y : Coord n) :
    windKernel (T/2) (route i j s) y ≤ windToll T i j *
      (windKernel (T/2) (halfRay i) y + windKernel (T/2) (halfRay j) y) := by
  obtain ⟨k,hk,h⟩ := wind_near y i j hs
  refine le_trans (b := windToll T i j * windKernel (T/2) (halfRay k) y) ?_ ?_
  · unfold windKernel windToll
    rw [← mul_div_assoc]
    apply ENNReal.div_le_div_right
    unfold radial
    rw [← ENNReal.ofReal_mul (exp_pos _).le,← ENNReal.ofReal_mul (exp_pos _).le,
      ← ENNReal.ofReal_mul (exp_pos _).le,← exp_add,← exp_add,← exp_add,
      mul_div_cancel₀ T (by norm_num : (2:ℝ) ≠ 0)]
    apply ENNReal.ofReal_le_ofReal
    rw [exp_le_exp,show ∀ a : ℝ, a/(2*T) = a/2/T from fun a => by ring,
      ← add_div,← add_div,← add_div]
    exact div_le_div_of_nonneg_right (by linarith) ht.le
  simp only [Finset.mem_insert,Finset.mem_singleton] at hk
  apply mul_le_mul_left'
  rcases hk with rfl|rfl
  · exact le_self_add
  · exact le_add_self

theorem windCloud_eq {t : ℝ} (ht : 0 < t) (i : Fin n) {f : Torus n → ℝ≥0∞}
    (hf : Measurable f) :
    windCloud t i f = ∫⁻ x, f (project (offset t x + halfRay i)) ∂windBase n :=
  (windBase_eq ht (F := fun y => f (project (y + halfRay i)))
    (hf.comp (project_meas.comp (measurable_id.add_const _)))).symm

theorem wind_road_bound {T : ℝ} (ht : 0 < T) (i j : Fin n)
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) {f : Torus n → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f (project (offset (T/2) x + route i j s)) ∂windBase n) ≤
      windToll T i j * (windCloud (T/2) i f + windCloud (T/2) j f) := by
  have hm (k : Fin n) : Measurable (fun y => windKernel (T/2) (halfRay k) y * f (project y)) :=
    (windKernel_meas _ _).mul (hf.comp project_meas)
  rw [windCloud_eq (half_pos ht) i hf,windCloud_eq (half_pos ht) j hf,
    wind_shifted (half_pos ht) (route_sum i j s) hf,wind_shifted (half_pos ht) (half_sum i) hf,
    wind_shifted (half_pos ht) (half_sum j) hf,← lintegral_add_left (hm i),
    ← lintegral_const_mul _ ((hm i).add (hm j))]
  refine lintegral_mono fun y => ?_
  rw [← add_mul,← mul_assoc]
  exact mul_le_mul_right' (wind_kernel_bound ht i j hs y) _

end Roots
end MaxwellNetwork
