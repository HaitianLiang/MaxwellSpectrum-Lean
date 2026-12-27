import FeeIdentity

/-! Sharp recovery tests with vanishing excess, uniformly over all records with the prescribed time and tilt. -/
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
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] (B : PinnedGaussian μ)
    {t d : ℝ}
open Pair.Rotating

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {T r : ι → ℝ} {ρ : ℝ}

omit [l.IsCountablyGenerated] in
theorem factor_limit (ht : Tendsto T l (𝓝[>] 0)) (hr : Tendsto r l (𝓝 ρ)) :
    Tendsto (fun i => factor (T i) (r i)) l (𝓝 (prK+prK)) := by
  have h := ((angle_small ht (hr.pow 2)).neg.rexp).mul (gates_limit.comp (angle_limit ht hr))
  rw [neg_zero,Real.exp_zero,one_mul] at h
  exact h

def available (h : Twice B) (t r e : ℝ) : Prop :=
  ∀ p : Parameters (explicitKernel B h), p.T = t → p.tilt = r →
    trialAt rfl (smooth_explicit B h) p (1+e)

theorem sharp_fixed (h : Twice B) (ht : Tendsto T l (𝓝[>] 0)) (hr : Tendsto r l (𝓝 ρ))
    {e : ℝ} (he : 0 < e) :
    ∀ᶠ i in l, available B h (T i) (r i) e := by
  obtain ⟨C,hC,hC'⟩ := exists_between
    (show prK < (1+e)*(prK+prK)/2 by nlinarith [mul_pos he prK_pos])
  have hc := prK_pos.trans hC
  obtain ⟨g⟩ := choose_shape hC
  let R := |ρ|+1
  have hu := fee_uniform B g ht hr (2*(g.N+R)+R)
  have hv := (factor_limit ht hr).const_mul (1+e)
  have hs := (((tendsto_nhdsWithin_iff.mp ht).1.const_mul 2).mul_const (g.N+R))
  rw [mul_zero,zero_mul] at hs
  filter_upwards [hr.abs.eventually (gt_mem_nhds (lt_add_one |ρ|)),hu,
    hv.eventually (lt_mem_nhds (by linarith : 2*C < (1+e)*(prK+prK))),
    hs.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)),close_angle (angle_limit ht hr)]
    with i hi hi' hf ht' hd
  intro p hp hq
  apply budget_trial B g p (R := R) hc
  · rw [hq]; exact hi.le
  · rw [hp]; exact ht'.le
  · rw [Parameters.angle,hp,hq]; exact hd.trans (by norm_num)
  · rw [hp,hq]; exact hi'
  · rw [hp,hq]; exact hf.le

omit [l.IsCountablyGenerated] in
theorem diagonal_error (F : ι → ℝ → Prop)
    (h : ∀ e : ℝ, 0 < e → ∀ᶠ i in l, F i e)
    (hm : ∀ i, ∀ e f, F i e → e ≤ f → F i f) (ht : Tendsto T l (𝓝[>] 0)) :
    ∃ δ : ι → ℝ, Tendsto δ l (𝓝 0) ∧ ∀ᶠ i in l, 0 < δ i ∧ F i (δ i) := by
  let S := fun i => {e : ℝ | 0 < e ∧ F i e}
  let δ := fun i => sInf (S i)+T i
  have hb (i : ι) : BddBelow (S i) := ⟨0,fun _ hx => hx.1.le⟩
  have ha : ∀ᶠ i in l, (S i).Nonempty := (h 1 one_pos).mono fun _ hi => ⟨1,one_pos,hi⟩
  have hn : Tendsto (fun i => sInf (S i)) l (𝓝 0) := by
    apply tendsto_order.mpr
    constructor
    · intro x hx
      filter_upwards [ha] with i hi
      exact hx.trans_le (le_csInf hi fun _ he => he.1.le)
    · intro x hx
      filter_upwards [h (x/2) (half_pos hx)] with i hi
      exact lt_of_le_of_lt (csInf_le (hb i) (show x/2 ∈ S i from ⟨half_pos hx,hi⟩)) (half_lt_self hx)
  obtain ⟨ht',h₀⟩ := tendsto_nhdsWithin_iff.mp ht
  refine ⟨δ,by simpa only [zero_add] using hn.add ht',?_⟩
  filter_upwards [ha,h₀] with i hi hti
  have hlt : sInf (S i) < δ i := lt_add_of_pos_right _ hti
  obtain ⟨e,he,hg⟩ := exists_lt_of_csInf_lt hi hlt
  exact ⟨he.1.trans hg,hm _ e _ he.2 hg.le⟩

theorem sharp_upper (h : Twice B) (ht : Tendsto T l (𝓝[>] 0)) (hr : Tendsto r l (𝓝 ρ)) :
    ∃ δ : ι → ℝ, Tendsto δ l (𝓝 0) ∧ ∀ᶠ i in l, 0 < δ i ∧
      ∀ p : Parameters (explicitKernel B h), p.T = T i → p.tilt = r i →
      trialAt rfl (smooth_explicit B h) p (1+δ i) := by
  apply diagonal_error (fun i => available B h (T i) (r i))
    (fun _ he => sharp_fixed B h ht hr he) _ ht
  intro i e f hh hef p hp hq
  obtain ⟨u,hu,he⟩ := hh p hp hq
  exact ⟨u,hu,he.trans (mul_le_mul_of_nonneg_right (by linarith) p.data.gate_pos.le)⟩

theorem wiener_sharp_upper (A : Wiener μ)
    (ht : Tendsto T l (𝓝[>] 0)) (hr : Tendsto r l (𝓝 ρ)) :
    let B := pinned A
    let h := twice_wiener A
    ∃ δ : ι → ℝ, Tendsto δ l (𝓝 0) ∧ ∀ᶠ i in l, 0 < δ i ∧
      ∀ p : Parameters (explicitKernel B h), p.T = T i → p.tilt = r i →
      trialAt rfl (smooth_explicit B h) p (1+δ i) :=
  sharp_upper (pinned A) (twice_wiener A) ht hr

end Trial
end Lift
end Vision
end BridgeSpectrum
