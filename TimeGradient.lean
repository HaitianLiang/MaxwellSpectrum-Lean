import TimeDensity

/-! Joint time and space continuity of directional derivatives by uniform finite differences. -/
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

theorem jet_lipschitz {f : Pose → ℝ} {L : ℝ} (h : ∀ z, Jet f z L) (z w : Pose) :
    ‖f w - f z‖ ≤ L * ‖w-z‖ :=
  (convex_univ : Convex ℝ (univ : Set Pose)).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => d₁ (h x).smooth x) (fun x _ => (h x).fst) (mem_univ _) (mem_univ _)

theorem jet_difference {f : Pose → ℝ} {L ε : ℝ} (h : ∀ z, Jet f z L)
    (hε : 0 < ε) (z v : Pose) (hv : ‖v‖ ≤ 1) :
    |(f (z+ε • v) - f z)/ε - fderiv ℝ f z v| ≤ L * ε := by
  have hl := (h z).nonneg
  let w := z + ε • v
  have hw : ‖w-z‖ ≤ ε := by
    rw [show w-z = ε • v from add_sub_cancel_left _ _,norm_smul, Real.norm_of_nonneg hε.le]
    exact mul_le_of_le_one_right hε.le hv
  have ha : w ∈ closedBall z ε := by rw [mem_closedBall,dist_eq_norm]; exact hw
  have hb (y) (hy : y ∈ closedBall z ε) : ‖fderiv ℝ f y - fderiv ℝ f z‖ ≤ L * ε := by
    rw [mem_closedBall,dist_eq_norm] at hy
    exact ((convex_univ : Convex ℝ (univ : Set Pose)).norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => d₂ (h x).smooth x) (fun x _ => (h x).snd)
        (mem_univ z) (mem_univ y)).trans (mul_le_mul_of_nonneg_left hy hl)
  have hc := ((convex_closedBall z ε).norm_image_sub_le_of_norm_fderiv_le'
    (fun x _ => d₁ (h x).smooth x) hb (mem_closedBall_self hε.le) ha).trans
      (mul_le_mul_of_nonneg_left hw (mul_nonneg hl hε.le))
  rw [show w-z = ε • v from add_sub_cancel_left _ _,map_smul,smul_eq_mul,Real.norm_eq_abs] at hc
  rw [show (f (z+ε • v) - f z)/ε - fderiv ℝ f z v =
    (f w - f z - ε*fderiv ℝ f z v)/ε by unfold w; field_simp]
  rw [abs_div, abs_of_pos hε, div_le_iff₀ hε]
  exact hc

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (B : PinnedGaussian μ) {ι : Type*} {l : Filter ι}
    {T : ι → ℝ} {t : ℝ} {y : ι → Pose} {z : Pose}

theorem profile_joint (hB : BridgeLaw B) (ht : 0 < t) (a : ℝ)
    (hT : Tendsto T l (𝓝 t)) (hy : Tendsto y l (𝓝 z)) :
    Tendsto (fun i => profile B (T i) a (y i)) l (𝓝 (profile B t a z)) := by
  obtain ⟨L,hL,h⟩ := global_jet B hB (half_pos ht) (t+1) a
  have ht' : Icc (t/2) (t+1) ∈ 𝓝 t := Icc_mem_nhds (by linarith) (lt_add_one _)
  have hc := (profile_time B hB ht a z).tendsto.comp hT
  have he := (hy.sub_const z).norm.const_mul L
  rw [sub_self,norm_zero,mul_zero] at he
  have hh : Tendsto (fun i => profile B (T i) a (y i) - profile B (T i) a z) l (𝓝 0) := by
    refine squeeze_zero_norm' ?_ he
    filter_upwards [hT.eventually ht'] with i hi
    exact jet_lipschitz (h _ hi) _ _
  simpa only [Function.comp_def,sub_add_cancel,zero_add] using hh.add hc

theorem gradient_joint (hB : BridgeLaw B) (ht : 0 < t) (a : ℝ)
    (hT : Tendsto T l (𝓝 t)) (hy : Tendsto y l (𝓝 z))
    {v : Pose → Pose} (hv : Continuous v) (hu : ∀ x, ‖v x‖ ≤ 1) :
    Tendsto (fun i => fderiv ℝ (profile B (T i) a) (y i) (v (y i))) l
      (𝓝 (fderiv ℝ (profile B t a) z (v z))) := by
  obtain ⟨L,hL,h⟩ := global_jet B hB (half_pos ht) (t+1) a
  have ht' : Icc (t/2) (t+1) ∈ 𝓝 t := Icc_mem_nhds (by linarith) (lt_add_one _)
  apply Metric.tendsto_nhds.mpr
  intro δ hd
  let ε := δ / (4*L)
  have he : 0 < ε := by unfold ε; positivity
  have hel : L * ε = δ/4 := by unfold ε; field_simp; ring
  have hw := hy.add (((hv.tendsto z).comp hy).const_smul ε)
  have hf := ((profile_joint B hB ht a hT hw).sub (profile_joint B hB ht a hT hy)).div_const ε
  filter_upwards [hT.eventually ht', Metric.tendsto_nhds.mp hf (δ/2) (by positivity)] with i hi hj
  have hx := abs_le.mp (jet_difference (h _ hi) he (y i) _ (hu (y i)))
  have hz := abs_le.mp (jet_difference (h _ (mem_of_mem_nhds ht')) he z _ (hu z))
  simp only [Function.comp_apply,Real.dist_eq,abs_lt] at hj ⊢
  constructor <;> linarith

end Regularity
end Sew
end Lift
end Vision
end BridgeSpectrum
