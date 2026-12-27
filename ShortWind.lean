import GateAmplitude

/-! Uniform suppression of every nonzero winding on a degenerating short leg. -/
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

def windTerm (t a d b r : ℝ) (j k : ℤ) :=
  exp (cost (t/2) r k) * gateAvg B t a (winding d j) b (winding r k)

def windInner (t a d b r : ℝ) (j : ℤ) := ∑' k, windTerm B t a d b r j k

def windOuter (t a d b r : ℝ) (j : ℤ) :=
  exp (cost (t/2) d j) * windInner B t a d b r j

def winds (t a d b r : ℝ) := ∑' j, windOuter B t a d b r j

def decay (k : ℤ) := exp (-|(k:ℝ)|)
theorem decay_sum : Summable decay := by simpa [decay] using weighted_sum 0

theorem short_tail (ht : 0 < t) {r : ℝ} (hr : |r| ≤ 1/2) (k : ℤ) :
    cost (t/2) r k ≤ -|(k:ℝ)|/t := by
  rw [cost,show 2*(t/2) = t by ring,div_le_div_iff_of_pos_right ht]
  rw [abs_le] at hr
  unfold winding
  rcases lt_trichotomy k 0 with h|h|h
  · have hk : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    have hp := mul_le_mul_of_nonpos_left pi_gt_three.le (show (k:ℝ) ≤ 0 by linarith)
    rw [abs_of_neg (by linarith : (k:ℝ) < 0)]
    linarith only [hp,hk,mul_nonneg (show 0 ≤ -(k*π) by linarith)
      (show 0 ≤ -(k*π+2*r)-1 by linarith)]
  · simp [h]
  · have hk : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
    have hp := mul_le_mul_of_nonneg_left pi_gt_three.le (show 0 ≤ (k:ℝ) by linarith)
    rw [abs_of_pos (by linarith : 0 < (k:ℝ))]
    linarith only [hp,hk,mul_nonneg (show 0 ≤ k*π by linarith)
      (show 0 ≤ k*π+2*r-1 by linarith)]

theorem wind_major (ht : 0 < t) (hu : t ≤ 1) (hd : |d-π/2| ≤ 1/16)
    {r : ℝ} (hr : |r| ≤ 1/2) (a b : ℝ) (j k : ℤ) :
    ‖windTerm B t a d b r j k‖ ≤ decay k * (2*B.noise.ceiling j) := by
  rw [windTerm,norm_mul,Real.norm_of_nonneg (exp_pos _).le]
  have hw := gate_avg_bound B ht hu hd j a b (winding r k)
  refine mul_le_mul (exp_le_exp.mpr ?_) hw (norm_nonneg _) (exp_pos _).le
  refine (short_tail ht hr k).trans ?_
  rw [div_le_iff₀ ht]
  exact le_mul_of_le_one_right (neg_nonpos.mpr (abs_nonneg _)) hu

theorem inner_le (ht : 0 < t) (hu : t ≤ 1) (hd : |d-π/2| ≤ 1/16)
    {r : ℝ} (hr : |r| ≤ 1/2) (a b : ℝ) (j : ℤ) :
    ‖windInner B t a d b r j‖ ≤ (∑' k, decay k) * (2*B.noise.ceiling j) := by
  rw [← tsum_mul_right]
  exact tsum_of_norm_bounded (decay_sum.mul_right _).hasSum (wind_major B ht hu hd hr a b j)

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
  {T a D b r v : ι → ℝ} {α β ρ : ℝ}

omit [l.IsCountablyGenerated] in
theorem short_near (hr : Tendsto r l (𝓝 0)) : ∀ᶠ i in l, |r i| ≤ 1/2 :=
  (hr.abs.eventually (gt_mem_nhds (by norm_num : |(0:ℝ)| < 1/2))).mono fun _ h => le_of_lt h

omit [l.IsCountablyGenerated] in
theorem short_exp (ht : Tendsto T l (𝓝[>] 0)) (hr : Tendsto r l (𝓝 0))
    {k : ℤ} (hk : k ≠ 0) :
    Tendsto (fun i => exp (cost (T i/2) (r i) k)) l (𝓝 0) := by
  apply Real.tendsto_exp_atBot.comp
  have h : (k:ℝ) ≠ 0 := by exact_mod_cast hk
  have hz : Tendsto (fun i => -|(k:ℝ)| / T i) l atBot := by
    simp_rw [div_eq_mul_inv]
    exact (tendsto_inv_nhdsGT_zero.comp ht).const_mul_atTop_of_neg
      (neg_neg_of_pos (abs_pos.mpr h))
  refine tendsto_atBot_mono' l ?_ hz
  filter_upwards [(tendsto_nhdsWithin_iff.mp ht).2,short_near hr] with i hi hri
  exact short_tail hi hri k

theorem inner_limit (ht : Tendsto T l (𝓝[>] 0)) (ha : Tendsto a l (𝓝 α))
    (hd : Tendsto D l (𝓝 (π/2))) (hb : Tendsto b l (𝓝 β)) (hr : Tendsto r l (𝓝 0))
    (hα : axis α) (hβ : axis β) (j : ℤ) (hj : criticalLift (winding (π/2) j)) :
    Tendsto (fun i => windInner B (T i) (a i) (D i) (b i) (r i) j) l (𝓝 (prK/2)) := by
  have he : (∑' k : ℤ, if k = 0 then prK/2 else 0) = prK/2 := tsum_ite_eq _ _
  rw [← he]
  obtain ⟨ht',h₀⟩ := tendsto_nhdsWithin_iff.mp ht
  have hu := ht'.eventually (gt_mem_nhds zero_lt_one)
  refine tendsto_tsum_of_dominated_convergence (decay_sum.mul_right (2*B.noise.ceiling j)) ?_ ?_
  · intro k
    by_cases hk : k = 0
    · subst k
      simp only [if_true,windTerm,cost_zero,Real.exp_zero,one_mul]
      exact gate_avg_limit B ht ha hd hb (by simpa [winding] using hr) hα hβ j hj
    rw [if_neg hk]
    have h := (short_exp ht hr hk).mul_const (2*B.noise.ceiling j)
    rw [zero_mul] at h
    apply squeeze_zero_norm' _ h
    filter_upwards [h₀,hu,close_angle hd] with i hi hi' hdi
    rw [windTerm,norm_mul,Real.norm_of_nonneg (exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (gate_avg_bound B hi hi'.le hdi j _ _ _) (exp_pos _).le
  · filter_upwards [h₀,hu,close_angle hd,short_near hr] with i hi hi' hdi hri
    exact wind_major B hi hi'.le hdi hri _ _ j

end Trial
end Lift
end Vision
end BridgeSpectrum
