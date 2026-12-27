import KernelLimit
import Constant

/-! Closure approximation for bounded smooth periodic trials with bounded horizontal derivatives. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology ContDiff
namespace BridgeSpectrum
namespace Vision
namespace Lift
namespace Trial
open Pair

structure Test where
  f : Pose → ℝ
  smoothness : ContDiff ℝ ∞ f
  periodic : ∀ z, f (translate z) = f z
  unit : ∀ z, 0 ≤ f z ∧ f z ≤ 1
  bound : ∃ C : ℝ, ∀ i z, ‖differentiate i f z‖ ≤ C

namespace Test
variable (w : Test) {μ : Measure Pose} [IsFiniteMeasure μ] {h : chart μ}

theorem unit_norm (x : Pose) : ‖w.f x‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (w.unit x).1]; exact (w.unit x).2

theorem c1 : ContDiff ℝ 1 w.f := w.smoothness.of_le (by simp)

def approx (n : ℕ) : smooth := by
  refine ⟨fun x => (cutoff n).val x * w.f x, (cutoff n).property.1.mul w.smoothness,
    fun x => by simp only [(cutoff n).property.2.1,w.periodic], ?_⟩
  obtain ⟨R,hR⟩ := (cutoff n).property.2.2
  exact ⟨R,fun x hx => by simp only [hR x hx,zero_mul]⟩

theorem approx_deriv (n : ℕ) (i : Fin 2) (x : Pose) :
    action i (w.approx n) x = (cutoff n).val x * differentiate i w.f x +
      w.f x * action i (cutoff n) x :=
  differentiate_mul (test_C1 (cutoff n)) w.c1 i x

theorem mem : MemLp w.f 2 μ :=
  MemLp.of_bound w.smoothness.continuous.aestronglyMeasurable 1 (Eventually.of_forall w.unit_norm)

theorem grad (i : Fin 2) : MemLp (differentiate i w.f) 2 μ := by
  obtain ⟨C,hC⟩ := w.bound
  exact MemLp.of_bound (continuous_diff w.c1 i).aestronglyMeasurable C (Eventually.of_forall (hC i))

theorem cut_lim (x : Pose) : Tendsto (fun n => (cutoff n).val x) atTop (𝓝 1) := by
  have hh := (profile_smooth.continuous.tendsto _).comp (shrink_limit.smul_const x)
  rw [zero_smul,profile_at_zero] at hh
  exact hh

theorem cut_norm (n : ℕ) (x : Pose) : ‖(cutoff n).val x‖ ≤ 1 := by
  have hu := profile_unit (shrink n • x)
  exact (Real.norm_of_nonneg hu.1).le.trans hu.2

theorem values (h : chart μ) :
    Tendsto (fun n => value h (w.approx n)) atTop (𝓝 ((w.mem (μ := μ)).toLp _)) := by
  apply l2_dominated _ _ (fun n x => (cutoff n).val x * w.f x - w.f x) _ _ 2
  · intro n
    refine Eventually.of_forall fun x => (norm_sub_le ..).trans ?_
    rw [norm_mul]
    linarith [mul_le_mul (cut_norm n x) (w.unit_norm x) (norm_nonneg _) zero_le_one,w.unit_norm x]
  · exact Eventually.of_forall fun x => by simpa using ((cut_lim x).mul_const (w.f x)).sub_const (w.f x)
  · exact fun n => ((cutoff n).property.1.continuous.mul w.smoothness.continuous).sub w.smoothness.continuous
  · intro n
    have hv : (value h (w.approx n) : Pose → ℝ) =ᵐ[μ] (w.approx n).val :=
      (mem_value h _).coeFn_toLp
    exact (Lp.coeFn_sub _ _).trans (hv.sub w.mem.coeFn_toLp)

theorem gradients (h : chart μ) (i : Fin 2) :
    Tendsto (fun n => field h i (w.approx n)) atTop (𝓝 ((w.grad (μ := μ) i).toLp _)) := by
  obtain ⟨C,hC,hb⟩ := profile_gradient
  obtain ⟨D,hD⟩ := w.bound
  apply l2_dominated _ _ (fun n x => action i (w.approx n) x - differentiate i w.f x) _ _ (2*D+C)
  · intro n
    filter_upwards [h] with x hx
    have hn := (cutoff_bound hb i n x hx).trans (mul_le_of_le_one_right hC (shrink_le n))
    rw [w.approx_deriv]
    refine (norm_sub_le ..).trans ?_
    refine (add_le_add (norm_add_le ..) le_rfl).trans ?_
    rw [norm_mul,norm_mul]
    linarith only [mul_le_mul (cut_norm n x) (hD i x) (norm_nonneg _) zero_le_one,
      mul_le_mul (w.unit_norm x) hn (norm_nonneg _) zero_le_one,hD i x]
  · filter_upwards [h] with x hx
    have hc := shrink_limit.const_mul C
    rw [mul_zero] at hc
    have hi := squeeze_zero_norm (fun n => cutoff_bound hb i n x hx) hc
    simp_rw [w.approx_deriv]
    simpa using (((cut_lim x).mul_const (differentiate i w.f x)).add
      (hi.const_mul (w.f x))).sub_const (differentiate i w.f x)
  · intro n
    exact (continuous_diff (test_C1 (w.approx n)) i).sub (continuous_diff w.c1 i)
  · intro n
    have hv : (field h i (w.approx n) : Pose → ℝ) =ᵐ[μ] action i (w.approx n) :=
      (mem_action h i _).coeFn_toLp
    exact (Lp.coeFn_sub _ _).trans (hv.sub (w.grad i).coeFn_toLp)

theorem closed (R : Regular h) :
    ∃ u : (closedFrame R).domain, (closedFrame R).evaluation u =ᵐ[μ] w.f ∧
      ∀ i, (closedFrame R).derivative i u =ᵐ[μ] differentiate i w.f := by
  let A := closedFrame R
  let v : Core.Ambient (Lp ℝ 2 μ) 2 := (WithLp.equiv 2 (Fin 3 → Lp ℝ 2 μ)).symm
    (Fin.cons (α := fun _ => Lp ℝ 2 μ) (w.mem.toLp _) (fun i => (w.grad i).toLp _))
  have hc : Tendsto (fun n => A.jet (w.approx n)) atTop (𝓝 v) := by
    change Tendsto (fun n => (fun j => A.jet (w.approx n) j)) atTop (𝓝 (fun j => v j))
    rw [tendsto_pi_nhds]
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [Core.jet,v,A,closedFrame] using w.values h
    · simpa [Core.jet,v,A,closedFrame] using w.gradients h j
  have hm : v ∈ A.domain := mem_closure_of_tendsto hc
    (Eventually.of_forall fun n => ⟨w.approx n,rfl⟩)
  refine ⟨⟨v,hm⟩,?_,?_⟩
  · change v 0 =ᵐ[μ] w.f
    simpa [v] using (w.mem (μ := μ)).coeFn_toLp
  · intro i
    change v i.succ =ᵐ[μ] differentiate i w.f
    simpa [v] using (w.grad (μ := μ) i).coeFn_toLp
end Test

end Trial
end Lift
end Vision
end BridgeSpectrum

