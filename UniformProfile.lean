import UniformRatio

/-! Uniform spatial bounds on the lifted bundle, including the derivatives in all angle charts. -/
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

def shifted (n : ℤ) (z : Pose) := (z.1,z.2.1,z.2.2+n*π)

theorem shift_exists (z : Pose) : ∃ n, |(shifted n z).2.2| ≤ π := by
  refine ⟨-⌊z.2.2/π⌋,?_⟩
  have hu := (le_div_iff₀ pi_pos).mp (Int.floor_le (z.2.2/π))
  have hl := (div_lt_iff₀ pi_pos).mp (Int.lt_floor_add_one (z.2.2/π))
  simp only [shifted,Int.cast_neg,abs_le]; constructor <;> linarith [pi_pos]

theorem shift_deriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : Pose → E} {n : ℤ} (hd : Differentiable ℝ k) (h : ∀ z, k (shifted n z) = k z) (z : Pose) :
    fderiv ℝ k (shifted n z) = fderiv ℝ k z := by
  have hh : shifted n = fun v => v + ((0,0,n*π) : Pose) := by ext <;> simp [shifted]
  have ha : DifferentiableAt ℝ (shifted n) z := by rw [hh]; fun_prop
  have he : fderiv ℝ (shifted n) z = ContinuousLinearMap.id ℝ Pose := by
    rw [hh,fderiv_add_const]; exact fderiv_id
  have hx : k ∘ shifted n = k := funext h
  have hy := fderiv_comp z (hd _) ha
  rw [hx,he,ContinuousLinearMap.comp_id] at hy
  exact hy.symm

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (B : PinnedGaussian μ)

theorem shift_profile (t a : ℝ) (n : ℤ) (z : Pose) :
    profile B t a (shifted n z) = profile B t a z := by
  have hp : Function.Periodic (fun x => series B (2*t) a x (z.1,z.2.1)) π :=
    fun x => series_period B (2*t) a x _
  unfold profile
  exact congrArg ENNReal.toReal (by simpa only [zsmul_eq_mul] using hp.zsmul n z.2.2)

variable [IsProbabilityMeasure μ]

theorem global_gain (hB : BridgeLaw B) {s : ℝ} (hs : 0 < s) (b a : ℝ) :
    ∃ L : ℝ, 0 < L ∧ ∀ t ∈ Icc s b, ∀ z : Pose,
      profile B t a z * gain (profile B t a) z ^ 4 ≤ L := by
  obtain ⟨L,hL,h⟩ := slab_gain B hB hs b a
  refine ⟨L+1,by positivity,fun t ht z => ?_⟩
  obtain ⟨n,hn⟩ := shift_exists z
  have hk := twice_of_bridge B hB t (hs.trans_le ht.1) a
  have hd := shift_deriv (d₁ hk) (shift_profile B t a n)
  have hd' := shift_deriv (d₂ hk) hd
  have he := h t ht _ hn
  unfold gain at *
  rw [shift_profile,hd,hd'] at he
  exact he.trans (lt_add_one _).le

theorem global_jet (hB : BridgeLaw B) {s : ℝ} (hs : 0 < s) (b a : ℝ) :
    ∃ L : ℝ, 0 < L ∧ ∀ t ∈ Icc s b, ∀ z : Pose, Jet (profile B t a) z L := by
  obtain ⟨L,hL,h⟩ := global_gain B hB hs b a
  refine ⟨L,hL,fun t ht z => ?_⟩
  have hu := hs.trans_le ht.1
  have hp := positive_profile B hB hu a z
  obtain ⟨he,hj⟩ := gain_spec (twice_of_bridge B hB _ hu a) hp
  refine hj.mono (le_trans ?_ (h t ht z))
  exact mul_le_mul_of_nonneg_left (le_self_pow₀ he (by norm_num)) hp.le

theorem global_obs (hB : BridgeLaw B) {s : ℝ} (hs : 0 < s) (b a : ℝ) :
    ∃ L : ℝ, 0 < L ∧ ∀ t ∈ Icc s b, ∀ g ∈ observables, ∀ z : Pose,
      ‖profile B t a z * g (logData (profile B t a) z)‖ ≤ L := by
  obtain ⟨L,hL,h⟩ := global_gain B hB hs b a
  refine ⟨48*L,by positivity,fun t ht g hg z => ?_⟩
  have hu := hs.trans_le ht.1
  have hp := positive_profile B hB hu a
  have hh := obs_bound (data_bound (twice_of_bridge B hB t hu a) hp z) hg
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (hp z)]
  refine (mul_le_mul_of_nonneg_left hh (hp z).le).trans ?_
  linarith only [h t ht z]

end Regularity
end Sew
end Lift
end Vision
end BridgeSpectrum
