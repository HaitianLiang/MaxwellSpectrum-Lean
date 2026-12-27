import PulseCriterion

/-! A continuous restriction on the physical L² space. This lets the exterior mass estimate pass to the relaxed form domain. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree

open Pair.Rotating Regularity


section
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) (S : Set X)

def pulseRestrict' : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 (μ.restrict S) where
  toFun x := ((Lp.memLp x).restrict S).toLp x
  map_add' x y := by
    apply Lp.ext
    refine (MemLp.coeFn_toLp _).trans (EventuallyEq.trans (ae_restrict_of_ae (Lp.coeFn_add x y)) ?_)
    refine EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm
    exact ((MemLp.coeFn_toLp _).symm.add (MemLp.coeFn_toLp _).symm)
  map_smul' c x := by
    apply Lp.ext
    refine (MemLp.coeFn_toLp _).trans (EventuallyEq.trans (ae_restrict_of_ae (Lp.coeFn_smul c x)) ?_)
    refine EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm
    filter_upwards [((Lp.memLp x).restrict S).coeFn_toLp] with z hz
    simp [hz]

def pulseRestrict : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 (μ.restrict S) :=
  (pulseRestrict' μ S).mkContinuous 1 (by
    intro x
    rw [one_mul,Lp.norm_def,Lp.norm_def]
    refine ENNReal.toReal_mono (Lp.memLp x).2.ne ?_
    rw [eLpNorm_congr_ae (show ⇑(pulseRestrict' μ S x) =ᵐ[μ.restrict S] x from
      ((Lp.memLp x).restrict S).coeFn_toLp)]
    exact eLpNorm_mono_measure _ Measure.restrict_le_self)

theorem pulseRestrict_eq {x : Lp ℝ 2 μ} {g : X → ℝ} (h : ⇑x =ᵐ[μ] g) :
    ‖pulseRestrict μ S x‖^2 = ∫ z in S, (g z)^2 ∂μ := by
  rw [Pair.l2_square]
  have h' : ⇑(pulseRestrict μ S x) =ᵐ[μ.restrict S] x := ((Lp.memLp x).restrict S).coeFn_toLp
  exact integral_congr_ae ((h'.trans (ae_restrict_of_ae h)).mono fun z hz => congrArg (· ^2) hz)
end

def pulseMap (hn : 3 ≤ n) (T : ℝ) :=
  pulseRestrict (maxwellMeasure hn T) (exterior n (pulseRadius T))

def pulseTight (hn : 3 ≤ n) (T : ℝ) (x : formDomain hn T) :=
  ‖pulseMap hn T (inclusion hn T x)‖^2 < exp (-(1/8)/T) * ‖inclusion hn T x‖^2

theorem pulseOuter_eq (hn : 3 ≤ n) {T : ℝ} {f : Full n → ℝ} {v : Jet hn T}
    (hv : ∀ j, ∀ᵐ x ∂maxwellMeasure hn T, v j x = component hn f x j) :
    ‖pulseMap hn T (valueMap hn T v)‖^2 = pulseOuter hn T f :=
  pulseRestrict_eq _ _ (x := valueMap hn T v) (g := fun x => f x.val) (hv none)

end Roots
end MaxwellNetwork
