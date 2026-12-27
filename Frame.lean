import Midpoint
import Mathlib.Analysis.Calculus.ContDiff.Operations
/-! Concrete periodic core and the two derivatives of the visual frame.
All measures are represented in a single angular chart. -/
noncomputable section
open Filter Real MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace
namespace BridgeSpectrum
namespace Vision

def radius (x : Pose) := max ‖x.1‖ ‖x.2.1‖
def translate (x : Pose) : Pose := (x.1,x.2.1,x.2.2+π)

def smooth : Submodule ℝ (Pose → ℝ) where
  carrier := {f | ContDiff ℝ ∞ f ∧ (∀ x, f (translate x) = f x) ∧
    ∃ R : ℝ, ∀ x, R < radius x → f x = 0}
  zero_mem' := ⟨contDiff_const,fun _ => rfl,0,fun _ _ => rfl⟩
  add_mem' := by
    rintro f g ⟨hf,h₁,R,hR⟩ ⟨hg,h₂,Q,hQ⟩
    refine ⟨hf.add hg,fun x => by simp [h₁,h₂],max R Q,?_⟩
    intro x hx
    simp [hR x (max_lt_iff.mp hx).1,hQ x (max_lt_iff.mp hx).2]
  smul_mem' := by
    rintro c f ⟨hf,h₁,R,hR⟩
    exact ⟨hf.const_smul c,fun x => by simp [h₁],R,fun x hx => by simp [hR x hx]⟩

def direction (i : Fin 2) (x : Pose) : Pose :=
  if i = 0 then (cos x.2.2,sin x.2.2,0) else (0,0,1)

theorem turn (x : Pose) : direction 0 (translate x) = -direction 0 x ∧
    direction 1 (translate x) = direction 1 x := by
  simp [direction,translate,cos_add_pi,sin_add_pi]

theorem direction_continuous (i : Fin 2) : Continuous (direction i) := by
  unfold direction
  by_cases h : i = 0 <;> simp only [h,↓reduceIte] <;> fun_prop

def action (i : Fin 2) : smooth →ₗ[ℝ] (Pose → ℝ) where
  toFun f x := fderiv ℝ f.val x (direction i x)
  map_add' := by
    intro f g
    funext x
    change fderiv ℝ (fun y => f.val y + g.val y) x (direction i x) = _
    rw [fderiv_add (f.property.1.differentiable (by simp) x)
      (g.property.1.differentiable (by simp) x)]
    rfl
  map_smul' := by
    intro c f
    funext x
    change fderiv ℝ (fun y => c • f.val y) x (direction i x) = _
    rw [fderiv_const_smul (f.property.1.differentiable (by simp) x)]
    rfl

def chart (μ : Measure Pose) := ∀ᵐ x ∂μ, ‖x.2.2‖ ≤ π

variable {μ : Measure Pose} [IsFiniteMeasure μ]

theorem mem_chart (h : chart μ) {f : Pose → ℝ}
    (hf : Continuous f) (R : ℝ) (hs : ∀ x, R < radius x → f x = 0) :
    MemLp f 2 μ := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : Pose) (max R π)).exists_bound_of_continuousOn
    hf.continuousOn
  apply MemLp.of_bound hf.aestronglyMeasurable (max C 0)
  filter_upwards [h] with x hx
  by_cases hb : R < radius x
  · rw [hs x hb,norm_zero]; exact le_max_right _ _
  apply le_trans (hC x _) (le_max_left _ _)
  rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,Prod.norm_def]
  have hp := max_le_iff.mp (le_of_not_gt hb : max ‖x.1‖ ‖x.2.1‖ ≤ R)
  exact max_le (hp.1.trans (le_max_left _ _))
    (max_le (hp.2.trans (le_max_left _ _)) (hx.trans (le_max_right _ _)))

theorem mem_value (h : chart μ) (f : smooth) : MemLp f.val 2 μ := by
  obtain ⟨R,hR⟩ := f.property.2.2
  exact mem_chart h f.property.1.continuous R hR

theorem mem_action (h : chart μ) (i : Fin 2) (f : smooth) : MemLp (action i f) 2 μ := by
  obtain ⟨R,hR⟩ := f.property.2.2
  have hd := f.property.1.continuous_fderiv (by simp)
  apply mem_chart h (hd.clm_apply (direction_continuous i)) R
  intro x hx
  have hc : Continuous radius := by unfold radius; fun_prop
  have he : f.val =ᶠ[𝓝 x] fun _ => (0:ℝ) :=
    ((hc.tendsto x).eventually (lt_mem_nhds hx)).mono fun y hy => hR y hy
  change fderiv ℝ f.val x (direction i x) = 0
  rw [he.fderiv_eq,fderiv_const]
  rfl

def toL2 (A : smooth →ₗ[ℝ] (Pose → ℝ)) (h : ∀ f, MemLp (A f) 2 μ) :
    smooth →ₗ[ℝ] Lp ℝ 2 μ where
  toFun f := (h f).toLp _
  map_add' := by
    intro f g
    exact ((h _).toLp_congr ((h f).add (h g)) (Eventually.of_forall fun x =>
      congrFun (map_add A f g) x)).trans ((h f).toLp_add (h g))
  map_smul' := by
    intro c f
    exact ((h _).toLp_congr ((h f).const_smul c) (Eventually.of_forall fun x =>
      congrFun (map_smul A c f) x)).trans ((h f).toLp_const_smul c)

def value (h : chart μ) := toL2 smooth.subtype (mem_value h)
def field (h : chart μ) (i : Fin 2) := toL2 (action i) (mem_action h i)

structure Regular (h : chart μ) : Prop where
  dense : DenseRange (value h)
  parts : ∀ i y, ∃ a : Lp ℝ 2 μ, ∀ x, ⟪field h i x,value h y⟫ = ⟪value h x,a⟫

def closedFrame {h : chart μ} (R : Regular h) : Core smooth (Lp ℝ 2 μ) 2 :=
  ⟨value h,field h,R.dense,R.parts⟩

end Vision
end BridgeSpectrum
