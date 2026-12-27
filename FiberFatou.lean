import FiberTotal

/-! Pass from a pointwise lower envelope on each scaled line to a cutoff bound by Fatou and subsequence extraction. -/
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

def fiberCondition {K : Kernel Pose} (p : ℕ → Parameters K) (i : Bool)
    (H : Point → ℝ≥0∞) : Prop :=
  ∀ y : Point, ∀ γ : ℝ, 0 < γ → ENNReal.ofReal γ < H y →
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n in atTop, dominates (p n) i y γ η

variable {K : Kernel Pose} (hK : SmoothKernel K)
    {p : ℕ → Parameters K} {ρ δ : ℝ} {H : Point → ℝ≥0∞} {i : Bool}

include hK

theorem lower_fiber (ht : Tendsto (fun n => (p n).T) atTop (𝓝[>] 0))
    (hr : Tendsto (fun n => (p n).tilt) atTop (𝓝 ρ)) (hδ : 0 < δ)
    (h : fiberCondition p i H) (y : Point) :
    H y ≤ liminf (fun n => ENNReal.ofReal (scaledWeight (p n) i y δ)) atTop := by
  rw [le_liminf_iff]
  intro x hx
  obtain ⟨γ,hγ,hx',hg⟩ := ENNReal.lt_iff_exists_real_btwn.mp hx
  have hp : 0 < γ := ENNReal.ofReal_pos.mp (lt_of_le_of_lt bot_le hx')
  obtain ⟨η,hη,ha⟩ := h y γ hp hg
  have hh := (angle_small ht hr).abs
  rw [abs_zero] at hh
  filter_upwards [ha,place_inside i y ht,small_power ht slack_pos (16/δ^2),
    hh.eventually (gt_mem_nhds (by positivity : 0 < π/24))] with n hn hy hu hv
  exact hx'.trans_le (ENNReal.ofReal_le_ofReal
    (weight_lower (p n) hK i y hδ hη hγ hn hy hv.le hu))

theorem lower_gate (ht : Tendsto (fun n => (p n).T) atTop (𝓝[>] 0))
    (hr : Tendsto (fun n => (p n).tilt) atTop (𝓝 ρ)) (hδ : 0 < δ)
    (h : fiberCondition p i H) (hm : ENNReal.ofReal prK ≤ ∫⁻ y, H y) {k : ℝ} (hk : k < prK) :
    ∀ᶠ n in atTop, ENNReal.ofReal k < ∫⁻ y, ENNReal.ofReal (scaledWeight (p n) i y δ) := by
  have hf := lintegral_liminf_le (μ := (volume : Measure Point)) (fun n => scaled_meas (p n) hK δ i)
  have hle := hm.trans ((lintegral_mono (lower_fiber hK ht hr hδ h)).trans hf)
  exact eventually_lt_of_lt_liminf (((ENNReal.ofReal_lt_ofReal_iff prK_pos).mpr hk).trans_le hle)

theorem cutoff_seq (hvol : K.vol = (volume : Measure Pose).restrict fundamental)
    (ht : Tendsto (fun n => (p n).T) atTop (𝓝[>] 0))
    (hr : Tendsto (fun n => (p n).tilt) atTop (𝓝 ρ)) (hδ : 0 < δ)
    (h : ∀ i : Bool, ∃ H, fiberCondition p i H ∧ ENNReal.ofReal prK ≤ ∫⁻ y, H y) :
    ∀ᶠ n in atTop, (1-δ)*(p n).data.gate ≤ cutoffMass (p n) (allowance (p n) δ slack) := by
  obtain ⟨F,hF,hF'⟩ := h false
  obtain ⟨G,hG,hG'⟩ := h true
  obtain ⟨k,hk,hk'⟩ := exists_between (max_lt (prK_pos)
    (show (1-δ)*prK < prK by nlinarith [mul_pos hδ prK_pos]))
  have hv := (factor_limit ht hr).const_mul (1-δ)
  have hp := (max_lt_iff.mp hk).1
  have h₀ : (1-δ)*(prK+prK) < k+k := by linarith only [(max_lt_iff.mp hk).2]
  filter_upwards [lower_gate hK ht hr hδ hF hF' hk',lower_gate hK ht hr hδ hG hG' hk',
    hv.eventually (gt_mem_nhds h₀)] with n h₁ h₂ h₃
  have hh := add_le_add h₁.le h₂.le
  rw [← ENNReal.ofReal_add hp.le hp.le,← lintegral_add_left (scaled_meas (p n) hK δ false)] at hh
  change ENNReal.ofReal (k+k) ≤ ∫⁻ y, rescaled (p n) δ y at hh
  rw [total_rescaled (p n) hK hvol δ] at hh
  have huu : k+k ≤ (massUnit (p n).T * denom (p n) * (p n).T) *
      cutoffMass (p n) (allowance (p n) δ slack) := by
    by_contra! hne
    exact (not_lt_of_ge hh) ((ENNReal.ofReal_lt_ofReal_iff (add_pos hp hp)).mpr hne)
  apply le_of_mul_le_mul_left _ (cut_scale_pos (p n))
  apply le_trans _ huu
  rw [mul_left_comm _ (1-δ),gate_factor]
  exact h₃.le

def fibersExist (K : Kernel Pose) : Prop :=
  ∀ (p : ℕ → Parameters K) {ρ : ℝ}, Tendsto (fun n => (p n).T) atTop (𝓝[>] 0) →
    Tendsto (fun n => (p n).tilt) atTop (𝓝 ρ) →
    ∀ i : Bool, ∃ H, fiberCondition p i H ∧ ENNReal.ofReal prK ≤ ∫⁻ y, H y

theorem cutoff_from_fibers (hvol : K.vol = (volume : Measure Pose).restrict fundamental)
    (h : fibersExist K) {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {T r : ι → ℝ} (ht : Tendsto T l (𝓝[>] 0)) (hr : Tendsto r l (𝓝 ρ)) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ i in l, ∀ p : Parameters K, p.T = T i → p.tilt = r i →
      (1-δ)*p.data.gate ≤ cutoffMass p (allowance p δ slack) := by
  classical
  intro δ hδ
  by_contra hn
  rw [not_eventually] at hn
  obtain ⟨u,hu,hb⟩ := exists_seq_forall_of_frequently hn
  push_neg at hb
  choose q hq hg hbad using hb
  have ht' : Tendsto (fun n => (q n).T) atTop (𝓝[>] 0) :=
    (ht.comp hu).congr (fun n => (hq n).symm)
  have hr' : Tendsto (fun n => (q n).tilt) atTop (𝓝 ρ) :=
    (hr.comp hu).congr (fun n => (hg n).symm)
  obtain ⟨n,hn⟩ := (cutoff_seq hK hvol ht' hr' hδ (h q ht' hr')).exists
  exact not_lt_of_ge hn (hbad n)

end Trial
end Lift
end Vision
end BridgeSpectrum
