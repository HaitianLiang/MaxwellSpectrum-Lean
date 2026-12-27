import SeparationChart
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
/-! Density of the actual periodic smooth core in L² of every finite measure
carried by the half-open chart. No smoothness of the density is needed. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology
namespace BridgeSpectrum
namespace Vision
open Pair

theorem fundamental_measurable : MeasurableSet fundamental :=
  (measurable_snd.comp measurable_snd) measurableSet_Ico

variable {μ : Measure Pose} [IsFiniteMeasure μ] (h : chart μ)

theorem compact_pair {S : Set Pose} (hs : MeasurableSet S) {ε : ℝ} (he : 0 < ε) :
    ∃ A B : Set Pose, A ⊆ S ∩ fundamental ∧ B ⊆ Sᶜ ∩ fundamental ∧
      IsCompact A ∧ IsCompact B ∧ μ.real (fundamental \ (A ∪ B)) < ε := by
  have hpos := (ENNReal.ofReal_pos.mpr (half_pos he)).ne'
  obtain ⟨A,ha,hA,ea⟩ := (hs.inter fundamental_measurable).exists_isCompact_diff_lt
    (measure_ne_top μ _) hpos
  obtain ⟨B,hb,hB,eb⟩ := (hs.compl.inter fundamental_measurable).exists_isCompact_diff_lt
    (measure_ne_top μ _) hpos
  refine ⟨A,B,ha,hb,hA,hB,?_⟩
  have hh : fundamental \ (A ∪ B) ⊆ ((S ∩ fundamental) \ A) ∪ ((Sᶜ ∩ fundamental) \ B) := by
    rintro x ⟨hx,hy⟩
    by_cases hz : x ∈ S
    · exact Or.inl ⟨⟨hz,hx⟩,fun hu => hy (.inl hu)⟩
    · exact Or.inr ⟨⟨hz,hx⟩,fun hu => hy (.inr hu)⟩
  have ha' := ENNReal.toReal_lt_of_lt_ofReal ea
  have hb' := ENNReal.toReal_lt_of_lt_ofReal eb
  apply lt_of_le_of_lt ((measureReal_mono hh).trans (measureReal_union_le _ _))
  exact (add_lt_add ha' hb').trans_eq (add_halves _)

theorem indicator_close (hsup : ∀ᵐ x ∂μ, x ∈ fundamental)
    {S : Set Pose} (hs : MeasurableSet S) :
    ind μ hs ∈ (LinearMap.range (value h)).topologicalClosure := by
  apply Metric.mem_closure_iff.mpr
  intro ε he
  obtain ⟨A,B,ha,hb,hA,hB,hm⟩ := compact_pair (μ := μ) hs (pow_pos he 2)
  have hd : Disjoint A B := disjoint_left.mpr fun _ h₁ h₂ => (hb h₂).1 (ha h₁).1
  obtain ⟨f,hf1,hf0,hf⟩ := separate_chart hA hB (fun _ hx => (ha hx).2)
    (fun _ hx => (hb hx).2) hd
  refine ⟨value h f,⟨f,rfl⟩,?_⟩
  let Z := fundamental \ (A ∪ B)
  have hZ : MeasurableSet Z := fundamental_measurable.diff (hA.union hB).measurableSet
  have hi : (ind μ hs : Pose → ℝ) =ᵐ[μ] S.indicator (fun _ => (1:ℝ)) := indicatorConstLp_coeFn
  have hv : (value h f : Pose → ℝ) =ᵐ[μ] f.val := (mem_value h f).coeFn_toLp
  have hu : (fun x => ((ind μ hs - value h f) x)^2) ≤ᵐ[μ] Z.indicator (fun _ => (1:ℝ)) := by
    filter_upwards [hsup,hi,hv,Lp.coeFn_sub (ind μ hs) (value h f)] with x hx hi' hv' hsub
    change ((ind μ hs - value h f) x)^2 ≤ Z.indicator (fun _ => (1:ℝ)) x
    rw [hsub,Pi.sub_apply,hi',hv']
    by_cases hz : x ∈ Z
    · rw [Set.indicator_of_mem hz]
      have hr := hf x
      rcases hr with ⟨hr₁,hr₂⟩
      by_cases hxs : x ∈ S
      · rw [Set.indicator_of_mem hxs]; nlinarith
      · rw [Set.indicator_of_not_mem hxs]; nlinarith
    · rw [Set.indicator_of_not_mem hz]
      have hu : x ∈ A ∪ B := by by_contra ht; exact hz ⟨hx,ht⟩
      rcases hu with hxa|hxb
      · rw [Set.indicator_of_mem (ha hxa).1,hf1 x hxa]; norm_num
      · rw [Set.indicator_of_not_mem (show x ∉ S from (hb hxb).1),hf0 x hxb]; norm_num
  rw [dist_eq_norm]
  apply (sq_lt_sq₀ (norm_nonneg _) he.le).mp
  rw [l2_square]
  have ht := integral_mono_of_nonneg (Eventually.of_forall fun x => sq_nonneg _)
    ((integrable_const (1:ℝ)).indicator hZ) hu
  rw [integral_indicator hZ,setIntegral_const,smul_eq_mul,mul_one] at ht
  exact ht.trans_lt hm

theorem dense_periodic (hsup : ∀ᵐ x ∂μ, x ∈ fundamental) : DenseRange (value h) := by
  let W := (LinearMap.range (value h)).topologicalClosure
  intro y
  change y ∈ W
  refine Lp.induction (by norm_num : (2:ENNReal) ≠ ⊤) (fun x : Lp ℝ 2 μ => x ∈ W)
    ?_ ?_ (LinearMap.range (value h)).isClosed_topologicalClosure y
  · intro c S hs hS
    rw [Lp.simpleFunc.coe_indicatorConst]
    have hc : indicatorConstLp 2 hs hS.ne c = c • ind μ hs := by
      apply Lp.ext
      have hi : (ind μ hs : Pose → ℝ) =ᵐ[μ] S.indicator (fun _ => (1:ℝ)) := indicatorConstLp_coeFn
      have hv : (indicatorConstLp 2 hs hS.ne c : Pose → ℝ) =ᵐ[μ] S.indicator (fun _ => c) :=
        indicatorConstLp_coeFn
      filter_upwards [hi,hv,Lp.coeFn_smul c (ind μ hs)] with x hx hy hz
      rw [hy,hz,Pi.smul_apply,hx]
      by_cases hxs : x ∈ S <;> simp [hxs]
    rw [hc]
    exact W.smul_mem _ (indicator_close h hsup hs)
  · intro f g hf hg _ hx hy
    exact W.add_mem hx hy

theorem law_support {K : Kernel Pose} (hvol : K.vol = (volume : Measure Pose).restrict fundamental)
    (p : Parameters K) : ∀ᵐ x ∂p.law, x ∈ fundamental := by
  have h : p.law ≪ K.vol := by
    intro s hs
    unfold Parameters.law Kernel.mid
    rw [Measure.smul_apply,withDensity_absolutelyContinuous _ _ hs,smul_zero]
  exact (show ∀ᵐ x ∂K.vol, x ∈ fundamental by
    rw [hvol]; exact ae_restrict_mem fundamental_measurable).filter_mono h.ae_le

theorem law_dense {K : Kernel Pose} (hvol : K.vol = (volume : Measure Pose).restrict fundamental)
    (p : Parameters K) : DenseRange (value (law_chart hvol p)) :=
  dense_periodic _ (law_support hvol p)

end Vision
end BridgeSpectrum
