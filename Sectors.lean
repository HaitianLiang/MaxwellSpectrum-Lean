import Poincare
import Mathlib.MeasureTheory.Function.L2Space

/-! The sector embedding and physical variance for any finite measure. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology RealInnerProductSpace
namespace BridgeSpectrum
namespace Pair
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {S R : Set X}

def ind (μ : Measure X) [IsFiniteMeasure μ] (hS : MeasurableSet S) : Lp ℝ 2 μ :=
  indicatorConstLp 2 hS (measure_ne_top μ S) (1:ℝ)

theorem ind_inner (hS : MeasurableSet S) (f : Lp ℝ 2 μ) :
    ⟪ind μ hS,f⟫ = ∫ x in S, f x ∂μ :=
  L2.inner_indicatorConstLp_one _ _ _

theorem ind_pair (μ : Measure X) [IsFiniteMeasure μ] (hS : MeasurableSet S)
    (hR : MeasurableSet R) : ⟪ind μ hS,ind μ hR⟫ = μ.real (S ∩ R) := by
  rw [ind_inner]
  have he : (ind μ hR : X → ℝ) =ᵐ[μ] R.indicator (fun _ => (1:ℝ)) := indicatorConstLp_coeFn
  rw [integral_congr_ae (ae_restrict_of_ae he),setIntegral_indicator hR,setIntegral_const]
  simp

theorem complement_sum (μ : Measure X) [IsFiniteMeasure μ] (hS : MeasurableSet S) :
    ind μ hS + ind μ hS.compl = ind μ MeasurableSet.univ := by
  unfold ind
  rw [← indicatorConstLp_disjoint_union hS hS.compl _ _ disjoint_compl_right]
  simp

def includePair (μ : Measure X) [IsFiniteMeasure μ] (hS : MeasurableSet S) :
    Vertices 2 →ₗ[ℝ] Lp ℝ 2 μ where
  toFun x := (x 0 / Real.sqrt (μ.real S)) • ind μ hS +
    (x 1 / Real.sqrt (μ.real Sᶜ)) • ind μ hS.compl
  map_add' := by
    intro x y
    simp only [PiLp.add_apply,add_div,add_smul]
    abel
  map_smul' := by
    intro r x
    simp only [PiLp.smul_apply,smul_eq_mul,mul_div_assoc,mul_smul,RingHom.id_apply,smul_add]

theorem include_inner (hS : MeasurableSet S)
    (hm : 0 < μ.real S) (hn : 0 < μ.real Sᶜ) (x y : Vertices 2) :
    ⟪includePair μ hS x,includePair μ hS y⟫ = ⟪x,y⟫ := by
  have h (a b v : ℝ) (hv : 0 < v) : a/Real.sqrt v * (b/Real.sqrt v * v) = a*b := by
    rw [← mul_assoc,div_mul_div_comm,← sq,Real.sq_sqrt hv.le,div_mul_cancel₀ _ hv.ne']
  simp only [includePair,LinearMap.coe_mk,AddHom.coe_mk,inner_add_left,inner_add_right,
    real_inner_smul_left,real_inner_smul_right,ind_pair,inter_self,inter_compl_self,
    compl_inter_self,measureReal_empty,mul_zero,zero_add,add_zero,h _ _ _ hm,h _ _ _ hn,
    pair_inner]
  ring

def embedding (hS : MeasurableSet S)
    (hm : 0 < μ.real S) (hn : 0 < μ.real Sᶜ) : Vertices 2 →ₗᵢ[ℝ] Lp ℝ 2 μ :=
  (includePair μ hS).isometryOfInner (include_inner hS hm hn)

theorem embed_coords (hS : MeasurableSet S)
    (hm : 0 < μ.real S) (hn : 0 < μ.real Sᶜ) (u v : ℝ) :
    embedding hS hm hn (coords (μ.real S) (μ.real Sᶜ) u v) =
      u • ind μ hS + v • ind μ hS.compl := by
  change (Real.sqrt (μ.real S)*u / Real.sqrt (μ.real S)) • ind μ hS +
      (Real.sqrt (μ.real Sᶜ)*v / Real.sqrt (μ.real Sᶜ)) • ind μ hS.compl = _
  rw [mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr hm).ne',
      mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr hn).ne']

theorem embed_one (hS : MeasurableSet S)
    (hm : 0 < μ.real S) (hn : 0 < μ.real Sᶜ) :
    embedding hS hm hn (coords (μ.real S) (μ.real Sᶜ) 1 1) = ind μ MeasurableSet.univ := by
  rw [embed_coords,one_smul,one_smul,complement_sum]

theorem embed_step (hS : MeasurableSet S)
    (hm : 0 < μ.real S) (hn : 0 < μ.real Sᶜ) :
    embedding hS hm hn (coords (μ.real S) (μ.real Sᶜ) 0 1) = ind μ hS.compl := by
  rw [embed_coords,zero_smul,one_smul,zero_add]


/-- The usual (unnormalised) variance integral for a finite measure. -/
def integratedVariance (f : Lp ℝ 2 μ) : ℝ :=
  ∫ x, (f x - (∫ y, f y ∂μ)/μ.real univ)^2 ∂μ

omit [IsFiniteMeasure μ] in
theorem l2_square (f : Lp ℝ 2 μ) : ‖f‖^2 = ∫ x, (f x)^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun x => by simp [sq])

variable {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  {L : D →L[ℝ] Lp ℝ 2 μ}

theorem variance_integral {one : D} (h : L one = ind μ MeasurableSet.univ) (x : D) :
    BridgeSpectrum.variance L one x = integratedVariance (L x) := by
  have h1 : ‖L one‖^2 = μ.real univ := by
    rw [h,← real_inner_self_eq_norm_sq,ind_pair,inter_self]
  have h2 : ⟪L one,L x⟫ = ∫ y, L x y ∂μ := by
    rw [h,ind_inner,setIntegral_univ]
  let a := (∫ y, L x y ∂μ)/μ.real univ
  rw [BridgeSpectrum.variance,centered,map_sub,map_smul,h1,h2,h,l2_square,integratedVariance]
  apply integral_congr_ae
  have he : (ind μ MeasurableSet.univ : X → ℝ) =ᵐ[μ] fun _ => (1:ℝ) := by
    simpa [ind] using (indicatorConstLp_coeFn (μ := μ) (p := 2)
      (hs := MeasurableSet.univ) (hμs := measure_ne_top μ univ) (c := (1:ℝ)))
  filter_upwards [Lp.coeFn_sub (L x) (a • ind μ MeasurableSet.univ),
    Lp.coeFn_smul a (ind μ MeasurableSet.univ),he] with y hy hy' hu
  change ((L x-a • ind μ MeasurableSet.univ) y)^2 = (L x y - a)^2
  rw [hy,Pi.sub_apply,hy',Pi.smul_apply,hu,smul_eq_mul,mul_one]

/-- Input inequalities in L² of the actual finite measure, with no sector
embedding, graph operator or eigenvalue supplied as an assumption. -/
structure Tests (L : D →L[ℝ] Lp ℝ 2 μ) (hS : MeasurableSet S) (c δ b : ℝ) where
  m : 0 < μ.real S
  n : 0 < μ.real Sᶜ
  injective : Function.Injective L
  a : D →ₗ[ℝ] ℝ
  z : D →ₗ[ℝ] ℝ
  one : D
  step : D
  constant : L one = ind μ MeasurableSet.univ
  null : WeakMode L 0 one
  d0 : 0 ≤ δ
  b0 : 0 < b
  localize : ∀ f, ‖L f - (a f • ind μ hS + z f • ind μ hS.compl)‖ ≤
    δ * ‖L f‖ + Real.sqrt (b * energy L f)
  lower : ∀ f, c * (a f - z f)^2 ≤ (1+δ)*energy L f
  test : ‖L step - ind μ hS.compl‖^2 ≤ δ^2 * variance (μ.real S) (μ.real Sᶜ)
  upper : energy L step ≤ (1+δ)*c

variable {hS : MeasurableSet S} {c δ b : ℝ}
def Tests.toLocal (A : Tests L hS c δ b) : Local L (μ.real S) (μ.real Sᶜ) c δ b where
  J := embedding hS A.m A.n
  injective := A.injective
  a := A.a
  z := A.z
  one := A.one
  step := A.step
  constant := A.constant.trans (embed_one hS A.m A.n).symm
  null := A.null
  d0 := A.d0
  b0 := A.b0
  localize := by intro f; rw [embed_coords]; exact A.localize f
  lower := A.lower
  test := by rw [embed_step]; exact A.test
  upper := A.upper

theorem Tests.best [CompleteSpace D] (A : Tests L hS c δ b)
    (hL : ∀ x, 0 ≤ energy L x) (hc : 0 < c) (hd : δ ≤ 1/8)
    (hb : b*rate (μ.real S) (μ.real Sᶜ) c ≤ 1/64) :
    0 < lowValue L 1 ∧
      IsGreatest {r : ℝ | ∀ x, r * integratedVariance (L x) ≤ energy L x} (lowValue L 1) ∧
      ∃ x, integratedVariance (L x) = 1 ∧ energy L x = lowValue L 1 := by
  obtain ⟨hp,ho,x,_,hx,he,_⟩ := local_optimal A.toLocal hL A.m A.n hc hd hb
  have hset : {r : ℝ | ∀ x, r * integratedVariance (L x) ≤ energy L x} = rates L A.one := by
    ext r
    simp only [rates,Set.mem_setOf_eq,variance_integral A.constant]
  rw [hset]
  exact ⟨hp,ho,x,(variance_integral A.constant x).symm.trans hx,he⟩

end Pair
end BridgeSpectrum
