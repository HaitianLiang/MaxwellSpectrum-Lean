import MassLocalization

/-! Closedness of gradient images of affine fibers under the localization bound. The gradient-minimizing extension is unique. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


open scoped RealInnerProductSpace

theorem affine_minimum {D G H : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [CompleteSpace D] [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] (A : D →L[ℝ] G) (P : D →L[ℝ] H)
    {C : ℝ} (hC : 0 ≤ C) (hs : ∀ x, P x = 0 → ‖x‖ ≤ C * ‖A x‖)
    (a : H) (ha : ∃ x, P x = a) :
    ∃! x, P x = a ∧ ∀ y, P y = a → ‖A x‖^2 ≤ ‖A y‖^2 := by
  let F := {x | P x = a}
  have hf : IsClosed F := isClosed_eq P.continuous continuous_const
  have hv : Convex ℝ F := (convex_singleton a).linear_preimage P.toLinearMap
  haveI : CompleteSpace F := hf.completeSpace_coe
  have hb : AntilipschitzWith ⟨C,hC⟩ (fun x : F => A x.val) := by
    rw [antilipschitzWith_iff_le_mul_dist]
    intro x y
    change dist x.val y.val ≤ C * dist (A x.val) (A y.val)
    rw [dist_eq_norm,dist_eq_norm,← map_sub]
    exact hs _ (by rw [map_sub,show P x.val = a from x.property,show P y.val = a from y.property,sub_self])
  have hc : IsClosed (A '' F) := by
    rw [Set.image_eq_range]
    exact hb.isClosed_range (A.uniformContinuous.comp uniformContinuous_subtype_val)
  obtain ⟨z,⟨⟨x,hx,rfl⟩,hm⟩,huniq⟩ := unique_nearest_zero hc (hv.linear_image A.toLinearMap)
    (Set.Nonempty.image _ (show F.Nonempty from ha))
  refine ⟨x,⟨hx,fun y hy => pow_le_pow_left₀ (norm_nonneg _) (hm _ ⟨y,hy,rfl⟩) 2⟩,?_⟩
  rintro y ⟨hy,hmin⟩
  have he : A y = A x := by
    apply huniq
    refine ⟨⟨y,hy,rfl⟩,?_⟩
    rintro _ ⟨w,hw,rfl⟩
    exact le_of_sq_le_sq (hmin w hw) (norm_nonneg _)
  exact congrArg Subtype.val (hb.injective (a₁ := (⟨y,hy⟩ : F)) (a₂ := (⟨x,hx⟩ : F)) he)

variable (hn : 3 ≤ n) {T r δ : ℝ} (ht : 0 < T)

def readWells (r : ℝ) := (scoreMap hn ht r).comp (formDomain hn T).subtypeL

def derivativeMap (T : ℝ) : formDomain hn T →L[ℝ] Gradient hn T :=
  (horizontalSlots hn T).mkContinuous 1 fun x => by
    rw [one_mul]
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [slots_sq,energy]
    exact sub_le_self _ (sq_nonneg _)

def minimalRead (r : ℝ) (a : Vertices n) (x : formDomain hn T) : Prop :=
  readWells hn ht r x = a ∧
    ∀ y, readWells hn ht r y = a → energy (inclusion hn T) x ≤ energy (inclusion hn T) y

theorem exists_minimalRead (h : Localizes hn T r δ) (hs : exp (-δ/T) ≤ 1/2)
    (a : Vertices n) (ha : ∃ x, readWells hn ht r x = a) :
    ∃! x, minimalRead hn ht r a x := by
  let C := 1+2*exp ((1/4-δ)/T)
  have hC : 0 ≤ C := by unfold C; positivity
  have hb (x) (hx : readWells hn ht r x = 0) :
      ‖x‖ ≤ √C * ‖derivativeMap hn T x‖ := by
    have he := localizes_domain hn ht h x
    change scoreMap hn ht r x.val = 0 at hx
    rw [hx,norm_zero,zero_pow (by decide : 2 ≠ 0),sub_zero] at he
    have hh := mul_le_mul_of_nonneg_right hs (sq_nonneg ‖inclusion hn T x‖)
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt hC]
    change _ ≤ C * ‖horizontalSlots hn T x‖^2
    rw [slots_sq]
    unfold C energy at *
    linarith
  have hh := affine_minimum (derivativeMap hn T) (readWells hn ht r) (sqrt_nonneg C) hb a ha
  have he (x) : ‖derivativeMap hn T x‖^2 = energy (inclusion hn T) x := slots_sq hn x
  simp_rw [he] at hh
  exact hh

end Roots
end MaxwellNetwork
