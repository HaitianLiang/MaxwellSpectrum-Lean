import MoveMeasure

/-! Energy estimate for one short step integrated over the starting points. -/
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

open Metric

theorem steer_bound (f : smooth) (x : Pose) (i : Fin 2) (g : ℝ → ℝ)
    (hg : |g x.2.2| ≤ 1) :
    (f.val (steer i g 1 x)-f.val x)^2 ≤ ∫ t in Icc (0:ℝ) 1, flat f (steer i g t x) := by
  let a := g x.2.2
  let z := fun t => steer i g t x
  let D := f.val (steer i g 1 x)-f.val x
  let G := fun u => a*differentiate i f.val (z u)
  have hc : Continuous z := by unfold z steer travel; fun_prop
  have hd (u : ℝ) : HasDerivAt (fun t => f.val (z t)) (G u) u := by
    have hx := (ray_derivative x (direction i x) (u*a)).scomp u
      ((hasDerivAt_id' u).mul_const a)
    have he := ((test_C1 f).differentiable le_rfl (z u)).hasFDerivAt.comp_hasDerivAt u hx
    have hdir : direction i (z u) = direction i x := travel_direction x i _
    convert he using 1
    unfold G differentiate
    rw [hdir,map_smul,smul_eq_mul,one_mul]
  have hg' : Continuous G := continuous_const.mul ((continuous_diff (test_C1 f) i).comp hc)
  have hh : Continuous (fun t => flat f (z t)) := (flat_cont f).comp hc
  have h : (∫ t in (0:ℝ)..1, (2*D)*G t) ≤ ∫ t in (0:ℝ)..1, flat f (z t) + D^2 := by
    refine intervalIntegral.integral_mono_on zero_le_one
      ((continuous_const.mul hg').intervalIntegrable _ _)
      ((hh.add continuous_const).intervalIntegrable _ _) ?_
    intro t _
    have ha := pow_le_one₀ (abs_nonneg a) hg (n := 2)
    rw [sq_abs] at ha
    have hb : (G t)^2 ≤ (differentiate i f.val (z t))^2 := by
      unfold G
      rw [mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) ha
    have hle : (differentiate i f.val (z t))^2 ≤ flat f (z t) := by
      fin_cases i
      · exact le_add_of_nonneg_right (sq_nonneg _)
      · exact le_add_of_nonneg_left (sq_nonneg _)
    linarith only [sq_nonneg (D-G t),hb.trans hle]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add (hh.intervalIntegrable _ _)
    intervalIntegrable_const,intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ => hd u) (hg'.intervalIntegrable _ _),intervalIntegral.integral_const,
    sub_zero,one_smul,intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc] at h
  have hz : z 0 = x := steer_zero _ _ _
  rw [hz] at h
  change 2*D*D ≤ (∫ t in Icc (0:ℝ) 1, flat f (z t)) + D^2 at h
  change D^2 ≤ ∫ t in Icc (0:ℝ) 1, flat f (z t)
  linarith only [h]

theorem step_cost {B K : Set Pose} (hB : IsCompact B) (hK : IsCompact K) (f : smooth)
    {P : Pose → Pose} (hp : MeasurePreserving P volume volume) (hP : Continuous P)
    (i : Fin 2) {g : ℝ → ℝ} (hg : Continuous g) (hu : ∀ θ, |g θ| ≤ 1)
    (hv : ∀ t, MeasurePreserving (steer i g t) volume volume)
    (hsub : ∀ t ∈ Icc (0:ℝ) 1, MapsTo (steer i g t ∘ P) B K) :
    (∫ x in B, (f.val (steer i g 1 (P x))-f.val (P x))^2) ≤ ∫ y in K, flat f y := by
  let F := fun x t => flat f (steer i g t (P x))
  have hc : Continuous (Function.uncurry F) := (flat_cont f).comp
    ((steer_cont _ hg).comp ((hP.comp continuous_fst).prodMk continuous_snd))
  have hi : Integrable (Function.uncurry F)
      ((volume.restrict B).prod (volume.restrict (Icc (0:ℝ) 1))) := by
    rw [Measure.prod_restrict]
    exact hc.continuousOn.integrableOn_compact (hB.prod isCompact_Icc)
  have hfc := (test_C1 f).continuous
  have hh := ((hfc.comp ((steer_fixed i hg 1).comp hP)).sub (hfc.comp hP)).pow 2
  refine (setIntegral_mono_on (hh.continuousOn.integrableOn_compact hB)
    hi.integral_prod_left hB.measurableSet (fun x _ => steer_bound f (P x) i g (hu _))).trans ?_
  change (∫ x in B, ∫ t in Icc (0:ℝ) 1, F x t) ≤ _
  rw [integral_integral_swap hi]
  have h := setIntegral_mono_on (μ := (volume : Measure ℝ)) hi.integral_prod_right
    (integrableOn_const.mpr (Or.inr isCompact_Icc.measure_lt_top)) measurableSet_Icc
    (fun t ht => move_le hB hK ((hv t).comp hp) (hsub t ht) f)
  simpa only [setIntegral_const,Real.volume_real_Icc_of_le zero_le_one,sub_zero,one_smul] using h

end Trial
end Lift
end Vision
end BridgeSpectrum
