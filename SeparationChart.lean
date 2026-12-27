import Result
import Mathlib.Geometry.Manifold.PartitionOfUnity
/-! Compact separation in the projective chart. Doubling the angle gives
a smooth periodic encoding that stays injective on the half-open chart. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology ContDiff Manifold
namespace BridgeSpectrum
namespace Vision

abbrev Lifted := ℝ × ℝ × ℝ × ℝ

def encode (x : Pose) : Lifted :=
  (x.1,x.2.1,cos (2*x.2.2),sin (2*x.2.2))

theorem encode_smooth : ContDiff ℝ ∞ encode := by
  have h : ContDiff ℝ ∞ (fun x : Pose => 2*x.2.2) :=
    contDiff_const.mul (contDiff_snd.comp contDiff_snd)
  exact contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
    ((Real.contDiff_cos.comp h).prodMk (Real.contDiff_sin.comp h)))

theorem encode_period (x : Pose) : encode (translate x) = encode x := by
  simp only [encode,translate,mul_add,Real.cos_add_two_pi,Real.sin_add_two_pi]

theorem angle_unique {x y : ℝ} (hx : x ∈ Ico 0 π) (hy : y ∈ Ico 0 π)
    (hc : cos (2*x) = cos (2*y)) (hs : sin (2*x) = sin (2*y)) : x = y := by
  have h : cos (2*(x-y)) = 1 := by
    rw [mul_sub,cos_sub,hc,hs,← sq,← sq,add_comm,Real.sin_sq_add_cos_sq]
  have hz : sin (x-y) = 0 := by
    rw [Real.cos_two_mul] at h
    apply sq_eq_zero_iff.mp
    rw [Real.sin_sq]
    linarith
  rcases lt_trichotomy x y with hlt|he|hgt
  · have hp := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hlt)
      (by linarith [hy.2,hx.1] : y-x < π)
    rw [← neg_sub x y,sin_neg,hz] at hp
    linarith
  · exact he
  · exact ((Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hgt)
      (by linarith [hx.2,hy.1])).ne' hz).elim

theorem encode_injective : InjOn encode fundamental := by
  intro x hx y hy h
  have he := angle_unique hx hy (congrArg (fun a : Lifted => a.2.2.1) h)
    (congrArg (fun a : Lifted => a.2.2.2) h)
  exact Prod.ext (congrArg (fun a : Lifted => a.1) h) (Prod.ext (congrArg (fun a : Lifted => a.2.1) h) he)

def spatialRadius (q : Lifted) := max ‖q.1‖ ‖q.2.1‖

theorem separate_chart {A B : Set Pose} (hA : IsCompact A) (hB : IsCompact B)
    (ha : A ⊆ fundamental) (hb : B ⊆ fundamental) (hd : Disjoint A B) :
    ∃ f : smooth, (∀ x ∈ A, f.val x = 1) ∧ (∀ x ∈ B, f.val x = 0) ∧
      ∀ x, f.val x ∈ Icc 0 1 := by
  have hc := encode_smooth.continuous
  have hr : Continuous spatialRadius := by unfold spatialRadius; fun_prop
  obtain ⟨R,hR⟩ := (hA.image hc).exists_bound_of_continuousOn hr.continuousOn
  let Z := (encode '' B) ∪ {x : Lifted | R+1 ≤ spatialRadius x}
  have hZ : IsClosed Z := (hB.image hc).isClosed.union (isClosed_le continuous_const hr)
  have hsep : Disjoint Z (encode '' A) := by
    apply Set.disjoint_left.mpr
    rintro _ hz ⟨x,hx,rfl⟩
    rcases hz with ⟨y,hy,he⟩|hle
    · have hyx := encode_injective (hb hy) (ha hx) he
      exact Set.disjoint_left.mp hd hx (hyx ▸ hy)
    · have hu := hR _ (mem_image_of_mem encode hx)
      change R+1 ≤ spatialRadius (encode x) at hle
      rw [Real.norm_eq_abs] at hu
      linarith [le_abs_self (spatialRadius (encode x))]
  obtain ⟨g,hg0,hg1,hg⟩ :=
    exists_smooth_zero_one_of_isClosed 𝓘(ℝ,Lifted) hZ (hA.image hc).isClosed hsep
  have hf : (fun x => g (encode x)) ∈ smooth := by
    refine ⟨g.contMDiff.contDiff.comp encode_smooth,fun x => congrArg g (encode_period x),R+1,?_⟩
    exact fun x hx => hg0 (Or.inr hx.le)
  exact ⟨⟨_,hf⟩,fun x hx => hg1 (mem_image_of_mem encode hx),
    fun x hx => hg0 (Or.inl (mem_image_of_mem encode hx)), fun x => hg _⟩
end Vision
end BridgeSpectrum
