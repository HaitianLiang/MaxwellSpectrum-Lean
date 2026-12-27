import Divergence
/-! Turn the integrated formula into the L² adjoint identity, then construct
Regular for the normalised midpoint law. No global score bound is assumed. -/
noncomputable section
open Real Filter MeasureTheory Set
open scoped Topology RealInnerProductSpace
namespace BridgeSpectrum
namespace Vision

def adjointFn (w : Pose → ℝ) (i : Fin 2) (g : smooth) (x : Pose) :=
  -differentiate i (fun y => w y*g.val y) x / w x

theorem adjoint_mem {μ : Measure Pose} [IsFiniteMeasure μ] (h : chart μ)
    {w : Pose → ℝ} (hw : Weight w) (i : Fin 2) (g : smooth) :
    MemLp (adjointFn w i g) 2 μ := by
  obtain ⟨R,hR⟩ := hw.spatial_mul g
  refine mem_chart h ((continuous_diff hR.C1 i).neg.div hw.C1.continuous
    (fun x => (hw.pos x).ne')) R ?_
  intro x hx
  change -differentiate i (fun y => w y * g.val y) x / w x = 0
  rw [differentiate,hR.outside_deriv hx,ContinuousLinearMap.zero_apply,neg_zero,zero_div]

theorem inner_repr {μ : Measure Pose} {f g : Lp ℝ 2 μ} {a b : Pose → ℝ}
    (ha : (f : Pose → ℝ) =ᵐ[μ] a) (hb : (g : Pose → ℝ) =ᵐ[μ] b) :
    ⟪f,g⟫ = ∫ x, a x * b x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ha,hb] with x hx hy
  rw [hx,hy]; simp [mul_comm]

theorem parts_of_weight {μ : Measure Pose} [IsFiniteMeasure μ] (h : chart μ)
    {w : Pose → ℝ} (hw : Weight w)
    (hμ : ∀ f : Pose → ℝ, (∫ x, f x ∂μ) = ∫ x, w x*f x ∂base)
    (i : Fin 2) (g : smooth) :
    ∃ a : Lp ℝ 2 μ, ∀ f, ⟪field h i f,value h g⟫ = ⟪value h f,a⟫ := by
  refine ⟨(adjoint_mem h hw i g).toLp _, ?_⟩
  intro f
  have he (u : smooth) : (value h u : Pose → ℝ) =ᵐ[μ] u.val := (mem_value h u).coeFn_toLp
  have hf : (field h i f : Pose → ℝ) =ᵐ[μ] action i f := (mem_action h i f).coeFn_toLp
  rw [inner_repr hf (he g),inner_repr (he f) (adjoint_mem h hw i g).coeFn_toLp,hμ,hμ]
  exact hw.parts i f g

variable {K : Kernel Pose}

/-- Spatial C¹ regularity and periodicity of the supplied transition density.
The analytic properties of the weighted operator are derived below. -/
structure SmoothKernel (K : Kernel Pose) : Prop where
  C1 : ∀ t, 0 < t → ∀ a, ContDiff ℝ 1 (fun x => (K.p t a x).toReal)
  periodic : ∀ t, 0 < t → ∀ a x, K.p t a (translate x) = K.p t a x

namespace Parameters
variable (u : Parameters K)
def density (x : Pose) :=
  (K.normalizer u.T origin (target u.angle)).toReal⁻¹ *
    ((K.p (u.T/2) origin x).toReal * (K.p (u.T/2) (target u.angle) x).toReal)

theorem density_pos (x : Pose) : 0 < u.density x := by
  have hp (t : ℝ) (ht : 0 < t) (a b : Pose) : 0 < (K.p t a b).toReal :=
    ENNReal.toReal_pos (K.pos _ ht _ _) (K.finite _ ht _ _)
  exact mul_pos (inv_pos.mpr (ENNReal.toReal_pos (K.norm_pos u.time _ _) (K.norm_finite u.time _ _)))
    (mul_pos (hp _ (half_pos u.time) _ _) (hp _ (half_pos u.time) _ _))

theorem weight (hK : SmoothKernel K) : Weight u.density where
  pos := u.density_pos
  C1 := contDiff_const.mul ((hK.C1 _ (half_pos u.time) _).mul (hK.C1 _ (half_pos u.time) _))
  period := by
    intro x
    unfold density
    rw [hK.periodic _ (half_pos u.time),hK.periodic _ (half_pos u.time)]

theorem integrate (hvol : K.vol = (volume : Measure Pose).restrict fundamental)
    (f : Pose → ℝ) : (∫ x, f x ∂u.law) = ∫ x, u.density x * f x ∂base := by
  have ht : ∀ᵐ x ∂K.vol, K.weight u.T origin (target u.angle) x < ⊤ :=
    Eventually.of_forall fun _ => lt_top_iff_ne_top.mpr
      (ENNReal.mul_ne_top (K.finite _ (half_pos u.time) _ _) (K.finite _ (half_pos u.time) _ _))
  rw [law,Kernel.mid,integral_smul_measure,
    integral_withDensity_eq_integral_toReal_smul (K.weight_measurable u.time _ _) ht,
    ENNReal.toReal_inv,smul_eq_mul,← integral_const_mul,hvol]
  simp only [base,density,Kernel.weight,ENNReal.toReal_mul,smul_eq_mul,mul_assoc]

theorem regular (hvol : K.vol = (volume : Measure Pose).restrict fundamental)
    (hK : SmoothKernel K) : Regular (law_chart hvol u) :=
  ⟨law_dense hvol u,parts_of_weight _ (u.weight hK) (u.integrate hvol)⟩

end Parameters
end Vision
end BridgeSpectrum
