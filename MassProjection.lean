import MassData

/-! The trace energy is a quadratic form. Projection in the gradient space avoids assuming existence of harmonic extensions. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


open scoped RealInnerProductSpace

variable (hn : 3 ≤ n) {T r : ℝ}
abbrev Gradient (T : ℝ) := PiLp 2 (fun _ : Dir n => Physical hn T)

def zeroBoundary (T r : ℝ) : Submodule ℝ (formDomain hn T) where
  carrier := {v | prescribes hn r 0 v}
  zero_mem' := prescribed_zero hn T r
  add_mem' := by
    intro v w hv hw
    simpa only [zero_add] using prescribed_add hn (a := 0) (b := 0) (u := v) (v := w) hv hw
  smul_mem' := by
    intro c v hv
    simpa only [smul_zero] using prescribed_scale hn (a := 0) (u := v) hv c

def gradSpace (T r : ℝ) :=
  ((zeroBoundary hn T r).map (horizontalSlots hn T)).topologicalClosure

instance gradient_complete (hn : 3 ≤ n) (T : ℝ) : CompleteSpace (Gradient hn T) := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Dir n => Physical hn T)
  let U : Gradient hn T ≃ᵤ (Dir n → Physical hn T) :=
    { toEquiv := e.toEquiv
      uniformContinuous_toFun := e.toContinuousLinearMap.uniformContinuous
      uniformContinuous_invFun := e.symm.toContinuousLinearMap.uniformContinuous }
  exact U.completeSpace_iff.mpr inferInstance

instance grad_complete (T r : ℝ) : CompleteSpace (gradSpace hn T r) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

def traceGrad (T r : ℝ) : formDomain hn T →ₗ[ℝ] Gradient hn T :=
  let W := gradSpace hn T r
  horizontalSlots hn T - W.subtype.comp (W.orthogonalProjection.toLinearMap.comp (horizontalSlots hn T))

theorem traceGrad_eq (r : ℝ) (v : formDomain hn T) :
    traceGrad hn T r v = horizontalSlots hn T v -
      ((gradSpace hn T r).orthogonalProjection (horizontalSlots hn T v) : Gradient hn T) := rfl

theorem gradient_minimum {v : formDomain hn T} {a : Coord n} (hv : prescribes hn r a v) :
    traceEnergy hn T r a = ‖traceGrad hn T r v‖^2 := by
  let D := horizontalSlots hn T
  let W := gradSpace hn T r
  rw [traceGrad_eq]
  refine IsGLB.csInf_eq (s := traceSet hn T r a) ⟨?_,?_⟩ ⟨_,v,hv,rfl⟩
  · rintro _ ⟨u,hu,rfl⟩
    have hw : v-u ∈ zeroBoundary hn T r := by
      change prescribes hn r 0 (v-u)
      simpa only [sub_self] using prescribed_sub hn hv hu
    have h : D v - D u ∈ W :=
      Submodule.le_topologicalClosure _ (Submodule.mem_map.mpr ⟨v-u,hw,map_sub D _ _⟩)
    rw [← slots_sq,Submodule.orthogonalProjection_minimal]
    apply pow_le_pow_left₀ (Real.iInf_nonneg fun _ => norm_nonneg _)
    have hl := ciInf_le (f := fun w : W => ‖D v - (w : Gradient hn T)‖)
      ⟨0,by rintro _ ⟨w,rfl⟩; exact norm_nonneg _⟩ ⟨D v-D u,h⟩
    simpa only [sub_sub_cancel] using hl
  · intro c hc
    have hsub : (↑((zeroBoundary hn T r).map D) : Set (Gradient hn T)) ⊆
        {w | c ≤ ‖D v-w‖^2} := by
      rintro _ ⟨u,hu,rfl⟩
      change c ≤ ‖D v - D u‖^2
      rw [← map_sub,slots_sq]
      have hp := prescribed_sub hn hv (show prescribes hn r 0 u from hu)
      rw [sub_zero] at hp
      exact hc ⟨v-u,hp,rfl⟩
    have hh : (↑W : Set (Gradient hn T)) ⊆ {w | c ≤ ‖D v-w‖^2} := by
      rw [show W = ((zeroBoundary hn T r).map D).topologicalClosure from rfl,
        Submodule.topologicalClosure_coe]
      exact closure_minimal hsub (isClosed_le continuous_const (by fun_prop))
    exact hh (W.orthogonalProjection (D v)).property

end Roots
end MaxwellNetwork
