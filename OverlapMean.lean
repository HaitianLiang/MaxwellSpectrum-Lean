import WeightedBox

/-! Two local unweighted averages compared on a common open subset. -/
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

open Metric Radial

theorem means_overlap {B D W : Set Pose} (hb : IsCompact B) (hd : IsCompact D)
    (hw : IsCompact W) (hwb : W ⊆ B) (hwd : W ⊆ D) (f : smooth) :
    volume.real W * (boxMean B f-boxMean D f)^2 ≤
      2*(∫ x in B, (f.val x-boxMean B f)^2) + 2*(∫ x in D, (f.val x-boxMean D f)^2) := by
  let G := fun S x => (f.val x-boxMean S f)^2
  have hc (S : Set Pose) : Continuous (G S) :=
    (((test_C1 f).continuous.sub continuous_const).pow 2)
  have hi (S : Set Pose) : IntegrableOn (G S) W volume :=
    (hc S).continuousOn.integrableOn_compact hw
  have h : (∫ _x in W, (boxMean B f-boxMean D f)^2) ≤
      ∫ x in W, 2*G B x+2*G D x := by
    refine setIntegral_mono_on (integrableOn_const.mpr (Or.inr hw.measure_lt_top))
      (((hi B).const_mul _).add ((hi D).const_mul _)) hw.measurableSet ?_
    intro x _
    simp only [Pi.add_apply,G]
    linarith only [sq_nonneg (2*f.val x-boxMean B f-boxMean D f)]
  rw [setIntegral_const,smul_eq_mul,integral_add ((hi B).const_mul _) ((hi D).const_mul _),
    integral_const_mul,integral_const_mul] at h
  have hm (S : Set Pose) (hs : IsCompact S) (hws : W ⊆ S) :
      (∫ x in W, G S x) ≤ ∫ x in S, G S x :=
    setIntegral_mono_set ((hc S).continuousOn.integrableOn_compact hs)
      (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall hws)
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_left (hm B hb hwb) (by norm_num))
    (mul_le_mul_of_nonneg_left (hm D hd hwd) (by norm_num)))

def representative (H ε : ℝ) (x : Pose) := boxMean (neighborhood H ε x)

def Link (H ε : ℝ) (S : Set Pose) (x y : Pose) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ {K : Kernel Pose}, K.vol = (volume : Measure Pose).restrict fundamental →
    SmoothKernel K → ∀ p : Parameters K, Scores p H → ∀ m : ℝ, 0 ≤ m →
    (∀ z ∈ S, m ≤ p.density z) → ∀ f : smooth,
    m * (representative H ε x f-representative H ε y f)^2 ≤ C * centerCost p ε f

variable {H ε : ℝ} {S : Set Pose} {x y z : Pose}

theorem Link.symm (h : Link H ε S x y) : Link H ε S y x := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,?_⟩
  intro K hvol hK p hs m hm hz f
  rw [sub_sq_comm]
  exact h hvol hK p hs m hm hz f

theorem Link.trans (h₁ : Link H ε S x y) (h₂ : Link H ε S y z) : Link H ε S x z := by
  obtain ⟨C,hC,h⟩ := h₁
  obtain ⟨D,hD,g⟩ := h₂
  refine ⟨2*C+2*D,by positivity,?_⟩
  intro K hvol hK p hs m hm hz f
  have hu := mul_nonneg hm (sq_nonneg (representative H ε x f-2*representative H ε y f+
    representative H ε z f))
  linarith only [h hvol hK p hs m hm hz f,g hvol hK p hs m hm hz f,hu]

theorem link_near (hH : 0 ≤ H) (he : 0 < ε) (hS : S ⊆ chartRoom) (hx : x ∈ S) :
    ∀ᶠ y in 𝓝[S] x, Link H ε S x y := by
  have hr := radius_spec hH he (hS hx)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hr.1)]
    with y hy hxy
  have ht := radius_spec hH he (hS hy)
  have hn : neighborhood H ε x ∩ neighborhood H ε y ∈ 𝓝 y :=
    inter_mem (mem_of_superset (isOpen_ball.mem_nhds hxy) ball_subset_closedBall)
      (closedBall_mem_nhds y ht.1)
  obtain ⟨r,hr',hw⟩ := nhds_basis_closedBall.mem_iff.mp hn
  let W := closedBall y r
  have hv : 0 < volume.real W := box_pos _ hr'
  obtain ⟨C,hC,hc⟩ := hr.2.2.2
  obtain ⟨D,hD,hd⟩ := ht.2.2.2
  refine ⟨(2*C+2*D)/volume.real W,by positivity,?_⟩
  intro K hvol hK p hs m hm hz f
  have hb := means_overlap (isCompact_closedBall _ _) (isCompact_closedBall _ _)
    (isCompact_closedBall y r)
    (show W ⊆ neighborhood H ε x from fun _ h => (hw h).1)
    (show W ⊆ neighborhood H ε y from fun _ h => (hw h).2) f
  have h₁ := (mul_le_mul_of_nonneg_right (hz x hx) (integral_nonneg fun _ => sq_nonneg _)).trans
    (hc hvol hK p hs f)
  have h₂ := (mul_le_mul_of_nonneg_right (hz y hy) (integral_nonneg fun _ => sq_nonneg _)).trans
    (hd hvol hK p hs f)
  apply le_of_mul_le_mul_left _ hv
  rw [← mul_assoc (volume.real W) (_ / _),mul_div_cancel₀ _ hv.ne']
  unfold representative neighborhood W
  linarith only [mul_le_mul_of_nonneg_left hb hm,h₁,h₂]

theorem link_connected (hH : 0 ≤ H) (he : 0 < ε) (hS : S ⊆ chartRoom)
    (hc : IsPreconnected S) (hx : x ∈ S) (hy : y ∈ S) : Link H ε S x y :=
  hc.induction₂ (Link H ε S) (fun _ hx' => link_near hH he hS hx')
    (fun _ _ _ _ _ _ h h' => h.trans h') (fun _ _ _ _ h => h.symm) hx hy

end Trial
end Lift
end Vision
end BridgeSpectrum
