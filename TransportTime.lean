import TransportIdentity

/-! Continuity of the spatial Hessian in positive time using a fixed earlier leg. -/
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

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (A : Wiener μ)

theorem speed_at {t : ℝ} (a : ℝ) (w : Ω × Point) (hw : good (gram A t w.1)) :
    ContinuousAt (fun r => speed A r a w) t := by
  let M := fun t => gram A t w.1
  have ha : Continuous (fun r => (M r).a) := gram_cont A w.1 (fun x => cos x^2)
    (by fun_prop) (by intro x; rw [abs_pow]; exact pow_le_one₀ (by positivity) (abs_cos_le_one _))
  have hb : Continuous (fun r => (M r).b) := gram_cont A w.1 (fun x => sin x*cos x)
    (by fun_prop) (by intro x; rw [abs_mul]; exact mul_le_one₀ (abs_sin_le_one _) (by positivity) (abs_cos_le_one _))
  have hd : Continuous (fun r => (M r).d) := gram_cont A w.1 (fun x => sin x^2)
    (by fun_prop) (by intro x; rw [abs_pow]; exact pow_le_one₀ (by positivity) (abs_sin_le_one _))
  have he : Continuous (fun r => (M r).det) := (ha.mul hd).sub (hb.pow 2)
  have hm : (M t).a ≠ 0 := hw.1.ne'
  change ContinuousAt (fun t => pose (spin a (tri (M t) w.2)) (A.W w.1 1)) t
  have hv : ContinuousAt (fun t => tri (M t) w.2) t :=
    (ha.continuousAt.sqrt.mul continuousAt_const).prodMk_nhds
      (((hb.continuousAt.div ha.continuousAt hm).mul
        (ha.continuousAt.sqrt.mul continuousAt_const)).add
        ((he.continuousAt.div ha.continuousAt hm).sqrt.mul continuousAt_const))
  exact (show Continuous (fun q => pose (spin a q) (A.W w.1 1)) by
    unfold pose spin; fun_prop).continuousAt.comp hv


variable {k : Pose → ℝ} {L t : ℝ}

theorem pullTwo_cont (hk : ContDiff ℝ 2 k) (z u v : Pose) (w : Ω × Point)
    (hw : good (gram A t w.1)) :
    ContinuousAt (fun r => pullTwo A k r z u v w) t := by
  have he := speed_at A z.2.2 w hw
  have hr : ContinuousAt (fun r => √r) t := continuousAt_id.sqrt
  have hc : Continuous J := by unfold J; fun_prop
  have hx : ContinuousAt (fun r => draw A r z w) t := continuousAt_const.add (hr.smul he)
  have hp (a : Pose) : ContinuousAt (fun r => push A r z a w) t :=
    continuousAt_const.add ((hr.mul continuousAt_const).smul (hc.continuousAt.comp he))
  have hb : ContinuousAt (fun r => bend A r z u v w) t :=
    ((hr.mul continuousAt_const).mul continuousAt_const).smul
      (hc.continuousAt.comp (hc.continuousAt.comp he))
  have h₁ := (d₂ hk).continuous.continuousAt.comp hx
  have h₂ := ((hk.fderiv_right (m := 1) (by norm_num)).continuous_fderiv le_rfl).continuousAt.comp hx
  have aux {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {F : ℝ → Pose →L[ℝ] E} {V : ℝ → Pose} (hf : ContinuousAt F t) (hv : ContinuousAt V t) :
      ContinuousAt (fun r => F r (V r)) t :=
    (show Continuous (fun a : (Pose →L[ℝ] E) × Pose => a.1 a.2) from
      continuous_fst.clm_apply continuous_snd).continuousAt.comp (hf.prodMk_nhds hv)
  exact (aux (aux h₂ (hp u)) (hp v)).add (aux h₁ hb)

variable [IsProbabilityMeasure μ]

theorem avg_hessian_cont (hk : Control k L) (ht : 0 < t) (z u v : Pose) :
    ContinuousAt (fun r => ∫ w, pullTwo A k r z u v w ∂sampleLaw μ) t := by
  have hh : ∀ᵐ w ∂sampleLaw μ, good (gram A t w.1) :=
    Measure.quasiMeasurePreserving_fst.ae (gram_good A ht)
  apply continuousAt_of_dominated (F := fun r => pullTwo A k r z u v)
    (Eventually.of_forall fun r => (pull_meas A hk.smooth r z u v).2.aestronglyMeasurable)
    _ ((mass_int A (t+1) 2).const_mul (2*L*‖u‖*‖v‖))
  · exact hh.mono fun w hw => pullTwo_cont A hk.smooth z u v w hw
  · filter_upwards [Ioc_mem_nhds ht (lt_add_one t)] with r hr
    exact (pull_bounds A hk hr.1 hr.2 u v).mono fun w hw => (hw z).2

theorem run_profile {s h : ℝ} (hs : 0 < s) (hh : 0 < h) (d : ℝ) :
    run (pinned A) h (profile (pinned A) s d) = profile (pinned A) (s+2*h) d := by
  funext z
  rw [run,flow,if_neg hh.ne']
  exact Cut.action _ (pinned_law A) (twice_of_bridge _ (pinned_law A)) hs (by positivity) d z

theorem hessian_time (ht : 0 < t) (d : ℝ) (z u v : Pose) :
    ContinuousAt (fun r => fderiv ℝ (fderiv ℝ (profile (pinned A) r d)) z u v) t := by
  let s := t/2
  have hs := half_pos ht
  have hu : 0 < t-s := by unfold s; linarith
  let g := profile (pinned A) s d
  obtain ⟨L,hg⟩ : ∃ L, Control g L := profile_control _ (pinned_law A) hs d
  have h := (avg_hessian_cont A hg hu z u v).comp (f := fun r => r-s) (x := t)
    (show ContinuousAt (fun r => r-s) t by fun_prop)
  refine h.congr ?_
  filter_upwards [lt_mem_nhds (show s < t by linarith)] with r hr
  have hp := half_pos (sub_pos.mpr hr)
  have e : run (pinned A) ((r-s)/2) g = profile (pinned A) r d := by
    unfold g
    rw [run_profile A hs hp,show s+2*((r-s)/2)=r by ring]
  have hc : ContDiff ℝ 2 (run (pinned A) ((r-s)/2) g) := by
    rw [e]; exact twice_of_bridge _ (pinned_law A) r (hs.trans hr) d
  have he := pullTwo_eq A hg hp z u v hc
  rw [e,show 2*((r-s)/2)=r-s by ring] at he
  exact he.symm

end Regularity
end Sew
end Lift
end Vision
end BridgeSpectrum
