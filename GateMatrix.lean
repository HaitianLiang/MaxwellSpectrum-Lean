import WienerGate

/-! Convergence of a pair of angular covariances at a singular short leg. -/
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
variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
  {T a d b r : ι → ℝ} {α δ β : ℝ}

theorem shifted_arc (a d : ℝ) : covariance (fun u => a+d*u) = arc a d := by
  have ex {M N : Sym} (x : M.a=N.a) (y : M.b=N.b) (z : M.d=N.d) : M=N := by
    cases M; cases N; simp_all
  by_cases hd : d = 0
  · subst d
    obtain ⟨ha,hb,hc⟩ := arc_zero a
    apply ex <;> simp [covariance,unitTime,ha,hb,hc]
  obtain ⟨ha,hb,hc⟩ := arc_integrals a hd
  have h (f : ℝ → ℝ) : (∫ t in unitTime, f (a+d*t)) = (∫ t in a..a+d, f t) / d := by
    rw [unitTime,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_comp_mul_left (fun x => f (a+x)) hd,mul_zero,mul_one,
      intervalIntegral.integral_comp_add_left f,add_zero,smul_eq_mul,div_eq_inv_mul]
  apply ex
  · exact (h (fun t => cos t ^ 2)).trans ha.symm
  · exact (h (fun t => sin t * cos t)).trans hb.symm
  · exact (h (fun t => sin t ^ 2)).trans hc.symm

theorem arc_convergence (ht : Tendsto T l (𝓝 0)) (ha : Tendsto a l (𝓝 α))
    (hd : Tendsto d l (𝓝 δ)) {w : ℝ → ℝ} (hw : Continuous w) :
    let M := fun i => matrix (T i) (a i) (d i) w
    Tendsto (fun i => (M i).a) l (𝓝 (arc α δ).a) ∧
    Tendsto (fun i => (M i).b) l (𝓝 (arc α δ).b) ∧
    Tendsto (fun i => (M i).d) l (𝓝 (arc α δ).d) := by
  have h (f : ℝ → ℝ) (hf : Continuous f) (hb : ∀ x, |f x| ≤ 1) :
      Tendsto (fun i => ∫ u in unitTime, f (Sew.angle (T i) (a i) (d i) w u)) l
        (𝓝 (∫ u in unitTime, f (α+δ*u))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
      (Eventually.of_forall fun i => (hf.comp (show Continuous
        (Sew.angle (T i) (a i) (d i) w) by unfold Sew.angle; fun_prop)).aestronglyMeasurable)
      (Eventually.of_forall fun _ => Eventually.of_forall fun _ => ?_)
      continuous_const.integrableOn_Icc (Eventually.of_forall fun u => ?_)
    · rw [Real.norm_eq_abs]; exact hb _
    · apply (hf.tendsto _).comp
      simpa only [Sew.angle,Real.sqrt_zero,zero_mul,add_zero] using
        ((ha.add (hd.mul_const u)).add (ht.sqrt.mul_const (w u)))
  rw [← shifted_arc]
  exact ⟨h (fun x => cos x^2) (by fun_prop)
    (fun x => by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (abs_cos_le_one _)),
    h (fun x => sin x*cos x) (by fun_prop)
      (fun x => by rw [abs_mul]; exact mul_le_one₀ (abs_sin_le_one x) (abs_nonneg _) (abs_cos_le_one x)),
    h (fun x => sin x^2) (by fun_prop)
      (fun x => by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (abs_sin_le_one _))⟩

def axis (u : ℝ) : Prop := u = 0 ∨ u = π/2
def criticalLift (u : ℝ) : Prop := u = π/2 ∨ u = -(π/2)

theorem axis_det (ha : axis α) (hb : axis β) (hd : criticalLift δ) :
    (midM (arc α δ) (arc β 0)).det = prD*(1+1/(2*prD))/4 := by
  have h₁ : (arc α δ).det = prD := by
    rcases hd with rfl|rfl
    · exact (cut_det α).1
    · exact (cut_det α).2
  have h₂ : cos (2*α+δ) = 0 := by
    rcases ha with rfl|rfl <;> rcases hd with rfl|rfl <;>
      simp [show (2:ℝ)*(π/2)=π by ring,cos_add,cos_neg]
  have hm : (arc α δ).a = 1/2 ∧ (arc α δ).d = 1/2 := by simp [arc,h₂]
  have hn := arc_zero β
  have h₃ : (arc β 0).b = 0 := by rw [hn.2.1]; rcases hb with rfl|rfl <;> simp
  have h₄ := singular β
  have he : (midM (arc α δ) (arc β 0)).det = (prD+1/2)/4 := by
    rw [Sym.det,midM]
    simp only [hm.1,hm.2,h₃,add_zero]
    rw [Sym.det,hm.1,hm.2] at h₁
    obtain ⟨h₅,h₆⟩ := h₄
    rw [Sym.det,h₃] at h₅
    linarith
  rw [he]
  have := prD_pos
  field_simp
  ring

theorem amp_gate (ha : axis α) (hb : axis β) (hd : criticalLift δ) :
    amplitude (midM (arc α δ) (arc β 0)) = prK/2 := by
  have := prD_pos
  rw [amplitude,axis_det ha hb hd,Real.sqrt_div (by positivity),Real.sqrt_mul this.le,
    show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq two_pos.le]
  unfold prK
  ring

theorem amp_convergence (ht : Tendsto T l (𝓝 0)) (ha : Tendsto a l (𝓝 α))
    (hd : Tendsto d l (𝓝 δ)) (hb : Tendsto b l (𝓝 β)) (hr : Tendsto r l (𝓝 0))
    (hα : axis α) (hβ : axis β) (hδ : criticalLift δ)
    {w v : ℝ → ℝ} (hw : Continuous w) (hv : Continuous v) :
    Tendsto (fun i => amplitude (midM (matrix (T i) (a i) (d i) w)
      (matrix (T i) (b i) (r i) v))) l (𝓝 (prK/2)) := by
  obtain ⟨h₁,h₂,h₃⟩ := arc_convergence ht ha hd hw
  obtain ⟨k₁,k₂,k₃⟩ := arc_convergence ht hb hr hv
  have h := ((((h₁.add k₁).div_const 2).mul ((h₃.add k₃).div_const 2)).sub
    (((h₂.add k₂).div_const 2).pow 2)).sqrt.const_mul (2*π)
  rw [← amp_gate hα hβ hδ]
  have hp : 0 < (midM (arc α δ) (arc β 0)).det := by
    rw [axis_det hα hβ hδ]
    have := prD_pos
    positivity
  exact tendsto_const_nhds.div h (mul_pos (by positivity) (Real.sqrt_pos.mpr hp)).ne'

end Trial
end Lift
end Vision
end BridgeSpectrum
