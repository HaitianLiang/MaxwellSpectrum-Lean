import ArcPoint

/-! Integrability and summation on the original graph core. The full sum of horizontal squares equals the physical energy. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree

open Pair.Rotating Regularity


variable {T : ℝ} {f g : Full n → ℝ}

theorem arc_form_int (hn : 3 ≤ n) (ht : 0 < T) (hf : testClass f) (hg : testClass g)
    (L : ℝ) (u : Dir n) :
    Integrable (fun z : State n => arcForm hn L u f g z.val) (maxwellMeasure hn T) := by
  have ha := arc_test_int hn ht (pulse_sq_test (arc_D_test hn hf u))
  have hb := arc_test_int hn ht (arc_times_test (arc_D_test hn hg u) (arc_const_test 2 hf).1)
  have hc := arc_test_int hn ht (pulse_sq_test hg)
  have hd := arc_test_int hn ht (arc_size_test (pulse_sq_test hf))
  exact ((ha.sub hb).add hc).add (hd.const_mul (2*L))

theorem arc_action_sum (hn : 3 ≤ n) (ht : 0 < T) (hu : T/2 ≤ 1) (hv : speed n (T/2) ≤ 1)
    (hf : testClass f) :
    let F (z : State n) := ∑ i, arcAction hn (arcPenalty n (T/2)) f i z.val
    Integrable F (maxwellMeasure hn T) ∧ 0 ≤ ∫ z, F z ∂maxwellMeasure hn T := by
  let L := arcPenalty n (T/2)
  have hf' := arcF_test hn hf
  have hi (i : Fin n) := arc_form_int hn ht hf' (arcH_test hn hf L i (.inr i)) L (.inl i)
  have hj (i : Fin n) := arc_form_int hn ht hf' (arcH_test hn hf (-L) i (.inl i)) L (.inr i)
  have h (i : Fin n) (_ : i ∈ Finset.univ) :
      Integrable (fun z : State n => arcAction hn L f i z.val) (maxwellMeasure hn T) := (hi i).add (hj i)
  refine ⟨integrable_finset_sum _ h,?_⟩
  dsimp only
  rw [integral_finset_sum _ h]
  refine sum_nonneg fun i _ => ?_
  unfold arcAction
  rw [integral_add (hi i) (hj i)]
  exact add_nonneg (arc_weak hn ht hu hv hf' (arcH_test hn hf _ _ _) _)
    (arc_weak hn ht hu hv hf' (arcH_test hn hf _ _ _) _)

theorem arc_square_sum (hn : 3 ≤ n) (ht : 0 < T) (hf : testClass f) :
    let F (z : State n) := ∑ i, arcSquare hn f i z.val
    Integrable F (maxwellMeasure hn T) ∧
      (∫ z, F z ∂maxwellMeasure hn T) = physicalEnergy hn T f := by
  have hi (u : Dir n) := arc_test_int hn ht (pulse_sq_test (arc_D_test hn hf u))
  have h (i : Fin n) (_ : i ∈ Finset.univ) :
      Integrable (fun z : State n => arcSquare hn f i z.val) (maxwellMeasure hn T) :=
    (hi (.inl i)).add (hi (.inr i))
  refine ⟨integrable_finset_sum _ h,?_⟩
  dsimp only
  rw [integral_finset_sum _ h,physicalEnergy,Fintype.sum_sum_type,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold arcSquare
  rw [integral_add (hi (.inl i)) (hi (.inr i))]
  rfl

theorem arc_velocity_int (hn : 3 ≤ n) (ht : 0 < T) (hf : testClass f) :
    Integrable (fun z : State n => pulseVelocity f 1 (liftState hn z.val)) (maxwellMeasure hn T) := by
  haveI := maxwell_probability hn ht
  obtain ⟨C,hC⟩ := pulse_velocity_bound hn hf
  exact (integrable_const C).mono' ((pulse_velocity_cont hf).measurable.comp
    (measurable_const.prodMk ((liftState_meas hn).comp measurable_subtype_coe))).aestronglyMeasurable
      (ae_of_all _ fun z => hC z 1 (Metric.mem_ball_self (by norm_num)))

theorem arcPenalty_ge (hn : 3 ≤ n) {t : ℝ} (ht : 0 < t) (hu : t ≤ 1) : 1 ≤ arcPenalty n t := by
  rw [arcPenalty,le_div_iff₀ (by positivity),one_mul]
  exact (pow_le_one₀ ht.le hu).trans (by linarith [arcCeiling_pos hn])

theorem arc_euler (hn : 3 ≤ n) (ht : 0 < T) (hu : T/2 ≤ 1) (hv : speed n (T/2) ≤ 1)
    (hf : testClass f) :
    pulseEuler hn T (pulseDiv f) ≤
      n*(16*secondMoment hn T f)+16*arcPenalty n (T/2)*physicalEnergy hn T f := by
  obtain ⟨hi,hpos⟩ := arc_action_sum hn ht hu hv hf
  obtain ⟨hj,he⟩ := arc_square_sum hn ht hf
  have hk := arc_velocity_int hn ht (pulse_div_test hn hf)
  have hl := arc_test_int hn ht (pulse_sq_test hf)
  let L := arcPenalty n (T/2)
  let A := arcOmega n*L
  have ha : 0 < A := mul_pos (zero_lt_one.trans_le (arcOmega_ge hn)) (arcPenalty_pos hn (half_pos ht))
  have H := integral_mono (hi.add (hk.const_mul A)) (((hl.const_mul 16).const_mul (n:ℝ)).add
    (hj.const_mul (16*L)) |>.const_mul A) (fun z => arc_sum_point hn hf (arcPenalty_ge hn (half_pos ht) hu) z.val)
  simp only [Pi.add_apply] at H
  rw [integral_add hi (hk.const_mul A),integral_const_mul,integral_const_mul,
    integral_add ((hl.const_mul 16).const_mul (n:ℝ)) (hj.const_mul (16*L)),
    integral_const_mul,integral_const_mul,integral_const_mul,he] at H
  exact le_of_mul_le_mul_left ((le_add_of_nonneg_left hpos).trans H) ha

end Roots
end MaxwellNetwork
