import ArcPinned

/-! The continuous cosine responses and their approximation by step functions. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal RealInnerProductSpace
namespace MaxwellNetwork.Roots
open BridgeSpectrum
variable {n : ℕ}

open Metric
variable (hn : 3 ≤ n) {T r : ℝ} (ht : 0 < T)

def channel (i : Fin n) (x : State n) : ℝ := (1 + torusScore i x.val.1) / 2

theorem score_range (i : Fin n) (y : Torus n) : |torusScore i y| ≤ 1 := by
  refine Quotient.inductionOn y ?_
  intro z
  change |phaseScore i z| ≤ 1
  rw [phaseScore, abs_neg]
  exact abs_cos_le_one _

theorem channel_range (i : Fin n) (x : State n) : 0 ≤ channel i x ∧ channel i x ≤ 1 := by
  have h := abs_le.mp (score_range i x.val.1)
  unfold channel
  constructor <;> linarith

include ht in
theorem channel_mem (i : Fin n) : MemLp (channel i) 2 (maxwellMeasure hn T) := by
  haveI := maxwell_probability hn ht
  exact memLp_of_bounded (ae_of_all _ (channel_range i))
      ((measurable_const.add ((score_meas i).comp measurable_subtype_coe.fst)).div_const
        (2:ℝ)).aestronglyMeasurable _


def channelL2 (i : Fin n) : Physical hn T :=
  (channel_mem hn ht i).toLp (channel i)

def response (a : Vertices n) : Physical hn T := synthesis (channelL2 hn ht) a

theorem channel_centre (i j : Fin n) :
    (1+phaseScore i (halfRay j))/2 = if i = j then 1 else 0 := by
  have he : 2*π*(halfRay j i + 1 / (2*(n:ℝ))) = π*axis j i := by
    simp only [halfRay, Pi.smul_apply, smul_eq_mul, ray]
    ring
  rw [phaseScore,he,axis]
  split <;> simp

theorem channel_near (i j : Fin n) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ x ∈ well d j, |channel i x - if i=j then 1 else 0| < ε := by
  have h : Continuous (fun y => (1+phaseScore i y)/2) :=
    (continuous_const.add (phase_smooth i).continuous).div_const _
  obtain ⟨ρ,hρ,hb⟩ := Metric.continuousAt_iff.mp (h.continuousAt (x := halfRay j)) ε hε
  filter_upwards [eventually_lt_nhds hρ |>.filter_mono nhdsWithin_le_nhds] with d hd
  intro x hx
  obtain ⟨y,hy,hy'⟩ := (well_iff d j x).mp hx
  have hh := hb ((mem_ball.mp hy).trans hd)
  simp only [Real.dist_eq, channel_centre] at hh
  rw [channel,← hy']
  exact hh

theorem channel_l2_limit (i : Fin n) (hr : 0 < r) (hs : r ≤ 1/4) :
    Tendsto (fun T : ℝ => if ht : 0 < T then
      ‖channelL2 hn ht i - rawWell hn ht r i‖ else 0) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  have ha : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ j : Fin n, ∀ x ∈ well d j,
      |channel i x - if i=j then 1 else 0| < ε/2 :=
    Filter.eventually_all.mpr fun j => channel_near i j (half_pos he)
  obtain ⟨d,hd,hdr,hv⟩ := ((show ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d from self_mem_nhdsWithin).and
    ((eventually_lt_nhds hr |>.filter_mono nhdsWithin_le_nhds).and ha)).exists
  have hd' : 0 < d := hd
  have hw := outside_decay hn hd' (hdr.le.trans hs) (show 0 < 2*d^2 by positivity)
  simp only [zero_div,exp_zero,one_mul] at hw
  filter_upwards [self_mem_nhdsWithin,hw.eventually (gt_mem_nhds
    (show 0 < (ε/2)^2 by positivity))] with T ht' ho
  have ht : 0 < T := ht'
  haveI := maxwell_probability hn ht
  let μ := maxwellMeasure hn T
  let S := (⋃ j : Fin n, well d j)ᶜ
  have hS : MeasurableSet S := (MeasurableSet.iUnion (well_meas hn d)).compl
  let f := channelL2 hn ht i - rawWell hn ht r i
  have hf : ⇑(channelL2 hn ht i) =ᵐ[μ] channel i := MemLp.coeFn_toLp _
  have hg : ⇑(rawWell hn ht r i) =ᵐ[μ] (well r i).indicator (fun _ => (1:ℝ)) :=
    indicatorConstLp_coeFn
  have m : ‖f‖^2 ≤ (ε/2)^2 + μ.real S := by
    rw [Pair.l2_square]
    have hi : Integrable (S.indicator (fun _ => (1:ℝ))) μ := (integrable_const _).indicator hS
    refine (integral_mono_ae (Lp.memLp f).integrable_sq
      ((integrable_const ((ε/2)^2)).add hi) ?_).trans_eq ?_
    · filter_upwards [Lp.coeFn_sub (channelL2 hn ht i) (rawWell hn ht r i),hf,hg] with x hx hy hz
      change f x ^ 2 ≤ (ε/2)^2 + S.indicator (fun _ => (1:ℝ)) x
      change f x = channelL2 hn ht i x - rawWell hn ht r i x at hx
      rw [hx,hy,hz]
      by_cases h : x ∈ S
      · rw [Set.indicator_of_mem h]
        have hi' := channel_range i x
        by_cases h' : x ∈ well r i
        · rw [Set.indicator_of_mem h']; nlinarith [sq_nonneg (ε/2)]
        rw [Set.indicator_of_not_mem h']; nlinarith [sq_nonneg (ε/2)]
      rw [Set.indicator_of_not_mem h, add_zero]
      obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (show x ∈ ⋃ j, well d j from not_not.mp h)
      have hw' : x ∈ well r j := by
        obtain ⟨y,hy₁,hy₂⟩ := (well_iff _ _ _).mp hj
        exact (well_iff _ _ _).mpr ⟨y,ball_subset_ball hdr.le hy₁,hy₂⟩
      have hid : (well r i).indicator (fun _ => (1:ℝ)) x = if i=j then 1 else 0 := by
        split
        · subst j; exact Set.indicator_of_mem hw' _
        · rename_i hij
          exact Set.indicator_of_not_mem (Set.disjoint_left.mp (disjoint_wells hs (Ne.symm hij)) hw') _
      rw [hid,← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hv j x hj).le _
    rw [integral_add' (integrable_const _) hi, integral_const, integral_indicator hS, setIntegral_const]
    simp [μ]
  rw [dif_pos ht,Real.dist_eq,sub_zero,abs_norm]
  change ‖f‖ < ε
  change μ.real S < (ε/2)^2 at ho
  nlinarith

end MaxwellNetwork.Roots
