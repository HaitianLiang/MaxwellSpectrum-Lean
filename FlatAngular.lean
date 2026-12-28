import NormalCrossing
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! A coordinate presentation of a compact flat quotient. The covering
dimension is independent of the number of centres. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal RealInnerProductSpace
namespace MaxwellNetwork.Roots
open BridgeSpectrum
variable {n : ℕ}
namespace Angular
variable {d : ℕ}
open scoped Manifold ContDiff
variable {Q : Type*} [MetricSpace Q] [ChartedSpace (Coord d) Q] {ℓ T : ℝ}

structure Cover (Q : Type*) [MetricSpace Q] (d n : ℕ) [ChartedSpace (Coord d) Q] (ℓ : ℝ) where
  proj : Coord d → Q
  smooth : ContMDiff 𝓘(ℝ,Coord d) 𝓘(ℝ,Coord d) ∞ proj
  metric : ∀ x y, dist (proj x) (proj y) ^ 2 ≤ lengthSq (x-y)
  deck : ∀ x y, proj x = proj y → ∀ z, proj (z+x) = proj (z+y)
  compact : ∃ K : Set (Coord d), IsCompact K ∧ ∀ x, ∃ y ∈ K, proj x = proj y
  h : Fin n → Coord d
  equidist : ∀ i j, i ≠ j → dist (proj (h i)) (proj (h j)) = ℓ
  nearest : ∀ i j, ∃ y, proj y = proj (h j) ∧ lengthSq (y - h i) ≤ ℓ^2

namespace Cover
variable (A : Cover Q d n ℓ)
def tests : Submodule ℝ (Coord d → ℝ) where
  carrier := {f | ContDiff ℝ ∞ f ∧ ∀ x y, A.proj x = A.proj y → f x = f y}
  zero_mem' := ⟨contDiff_const,by simp⟩
  add_mem' := fun hf hg => ⟨hf.1.add hg.1,fun x y h => by
    simp only [Pi.add_apply,hf.2 x y h,hg.2 x y h]⟩
  smul_mem' := fun c f hf => ⟨contDiff_const.smul hf.1,fun x y h => by
    simp only [Pi.smul_apply,hf.2 x y h]⟩

def fee (f : A.tests) (x : Coord d) := ∑ j : Fin d, (fderiv ℝ f.val x (Pi.single j 1))^2

theorem fee_nonneg (f : A.tests) (x) : 0 ≤ A.fee f x := sum_nonneg fun _ _ => sq_nonneg _

theorem fee_cont (f : A.tests) : Continuous (A.fee f) :=
  continuous_finset_sum _ fun j _ =>
    ((f.property.1.continuous_fderiv (by simp)).clm_apply continuous_const).pow 2

theorem fee_deck (f : A.tests) (x y) (he : A.proj x = A.proj y) : A.fee f x = A.fee f y := by
  have h : (fun z => f.val (z+x)) = fun z => f.val (z+y) :=
    funext fun z => f.property.2 _ _ (A.deck x y he z)
  have ht (w : Coord d) : HasFDerivAt (fun z => f.val (z+w)) (fderiv ℝ f.val w) 0 := by
    have h' := (f.property.1.differentiable (by simp) (0+w)).hasFDerivAt.comp
      (0 : Coord d) ((hasFDerivAt_id _).add_const w)
    simpa [Function.comp_def] using h'
  have hx := ht x
  rw [h] at hx
  unfold fee
  rw [hx.unique (ht y)]

theorem bounded {g : Coord d → ℝ} (hc : Continuous g)
    (he : ∀ x y, A.proj x = A.proj y → g x = g y) : ∃ C : ℝ, ∀ x, ‖g x‖ ≤ C := by
  obtain ⟨K,hK,h⟩ := A.compact
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨C,fun x => ?_⟩
  obtain ⟨y,hy,hxy⟩ := h x
  rw [he x y hxy]
  exact hC y hy

def sample (T : ℝ) (i : Fin n) (x : Coord d) := Real.sqrt (T/4) • x + A.h i
theorem sample_cont (i) : Continuous (A.sample T i) := by unfold sample; fun_prop

theorem mem (f : A.tests) (i) :
    MemLp (fun x => f.val (A.sample T i x)) 2 (vectorLaw d) := by
  obtain ⟨C,h⟩ := A.bounded f.property.1.continuous f.property.2
  exact MemLp.of_bound (f.property.1.continuous.comp (A.sample_cont i)).aestronglyMeasurable
    C (ae_of_all _ fun _ => h _)

theorem grad_mem (f : A.tests) (i) :
    Integrable (fun x => A.fee f (A.sample T i x)) (vectorLaw d) := by
  obtain ⟨C,h⟩ := A.bounded (A.fee_cont f) (A.fee_deck f)
  exact (MemLp.of_bound (p := 2) ((A.fee_cont f).comp (A.sample_cont i)).aestronglyMeasurable
    C (ae_of_all _ fun _ => h _)).integrable (by norm_num)

def means (T : ℝ) : A.tests →ₗ[ℝ] Coeff n where
  toFun f i := ∫ x, f.val (A.sample T i x) ∂vectorLaw d
  map_add' f g := funext fun i => integral_add
    ((A.mem (T:=T) f i).integrable (by norm_num)) ((A.mem (T:=T) g i).integrable (by norm_num))
  map_smul' c f := funext fun i => integral_const_mul c (fun x => f.val (A.sample T i x))

def square (T : ℝ) (f : A.tests) (i : Fin n) :=
  ∫ x, f.val (A.sample T i x)^2 ∂vectorLaw d
def grad (T : ℝ) (f : A.tests) (i : Fin n) :=
  ∫ x, A.fee f (A.sample T i x) ∂vectorLaw d
def mass (T : ℝ) (f : A.tests) := ∑ i, A.square T f i
def cost (T : ℝ) (f : A.tests) := ∑ i, A.grad T f i
theorem sq0 (f : A.tests) (i) : 0 ≤ A.square T f i := integral_nonneg fun _ => sq_nonneg _
theorem grad0 (f : A.tests) (i) : 0 ≤ A.grad T f i := integral_nonneg fun _ => A.fee_nonneg _ _
theorem jensen (f : A.tests) (i) : (A.means T f i)^2 ≤ A.square T f i := by
  have hx := wind_variance_aux (A.mem (T:=T) f i) (A.means T f i)
  have h0 : 0 ≤ ∫ x, (A.means T f i - f.val (A.sample T i x))^2 ∂vectorLaw d :=
    integral_nonneg fun _ => sq_nonneg _
  rw [hx] at h0
  change 0 ≤ (A.means T f i)^2 - 2*A.means T f i*A.means T f i + A.square T f i at h0
  linarith
end Cover
end Angular
end MaxwellNetwork.Roots
