import SplitLaw

/-! Continuity at a moving join and equality of the resulting measures on continuous paths. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology
namespace BridgeSpectrum
namespace Vision
namespace Lift
open Pair.Rotating
namespace Sew
open scoped ENNReal
namespace Cut
open Offset

variable (C : Ratio)
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (B : PinnedGaussian μ)

def leg (s v : ℝ) (β : ℝ → ℝ) (u : ℝ) := u*√(C.r*C.h)*v+√s*β u

theorem paste_left (z : ℝ × Ω × Ω) {u : ℝ} (hu : u ≤ C.r) :
    paste C B z u = leg C C.r z.1 (B.path z.2.1) (u/C.r) := by
  simp [paste,hat,L,R,leg,hu,B.pin0]

theorem paste_right (z : ℝ × Ω × Ω) {u : ℝ} (hu : C.r ≤ u) :
    paste C B z u = leg C C.h z.1 (B.path z.2.2) ((1-u)/C.h) := by
  rcases hu.eq_or_lt with e|e
  · subst u
    rw [paste_left C B z le_rfl,show 1-C.r=C.h by linarith [C.total],
      div_self C.hp.ne',div_self C.rp.ne']
    simp [leg,B.pin1]
  · simp [paste,hat,L,R,leg,not_le.mpr e,B.pin0]

theorem paste_continuous (z : ℝ × Ω × Ω) : Continuous (paste C B z) := by
  have h₁ := B.cont z.2.1
  have h₂ := B.cont z.2.2
  have e : paste C B z = fun u => if u ≤ C.r then leg C C.r z.1 (B.path z.2.1) (u/C.r)
      else leg C C.h z.1 (B.path z.2.2) ((1-u)/C.h) := by
    funext u
    split
    · exact paste_left C B z (by assumption)
    · exact paste_right C B z (by linarith)
  rw [e]
  apply Continuous.if_le (by unfold leg; fun_prop) (by unfold leg; fun_prop) continuous_id continuous_const
  intro u hu
  change u = C.r at hu
  exact (paste_left C B z hu.le).symm.trans (paste_right C B z hu.ge)

theorem paste_joint : Measurable (Function.uncurry (paste C B)) := by
  have hL : Measurable (L C) := by
    unfold L; exact Measurable.ite (measurableSet_le measurable_id measurable_const) (by fun_prop) measurable_const
  have hR : Measurable (R C) := by
    unfold R; exact Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const (by fun_prop)
  have hm : Measurable (hat C) := (hL.add hR).mul measurable_const
  exact ((hm.comp measurable_snd).mul (measurable_fst.comp measurable_fst)).add
    ((measurable_const.mul (B.joint.comp ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk
      (hL.comp measurable_snd)))).add (measurable_const.mul
        (B.joint.comp ((measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk
          (hR.comp measurable_snd)))))

variable [IsProbabilityMeasure μ] (hB : BridgeLaw B)

def joined (hB : BridgeLaw B) : PinnedGaussian (law μ) where
  path := paste C B
  joint := paste_joint C B
  cont := paste_continuous C B
  pin0 := by intro z; simp [paste_left C B z C.rp.le,leg,B.pin0]
  pin1 := by
    intro z
    rw [paste_right C B z (show C.r ≤ 1 by linarith [C.total,C.hp])]
    simp [leg,B.pin0]
  marginal := by
    intro s hs
    obtain ⟨v,hv,he⟩ := paste_law C B hB (fun _ : Fin 1 => s) (fun _ => 1) (fun _ => hs)
    simp [linearObs] at he
    simp [pinVar] at hv
    rw [he]
    congr 1
    ext
    change (v:ℝ) = s*(1-s)
    rw [hv]; ring

theorem identical : (law μ).map (pathTrack (joined C B hB)) = μ.map (pathTrack B) :=
  bridge_unique _ B (fun _ u c hu => paste_law C B hB u c hu) hB

theorem average_eq (T a l : ℝ) (q : Point) :
    averaged (joined C B hB) T a l q = averaged B T a l q := by
  have h := congrArg (fun m => ∫⁻ w, trackPlane T a l q w ∂m) (identical C B hB)
  simp only [lintegral_map (trackPlane_meas T a l q) (pathTrack_meas _),plane_track] at h
  exact h

end Cut
end Sew
end Lift
end Vision
end BridgeSpectrum
