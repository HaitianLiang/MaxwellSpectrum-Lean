import Frame
/-! Assembly at the midpoint of the projective model.
The analytic assumptions are named in the statement. -/
noncomputable section
open Filter Real MeasureTheory Set
open scoped Topology
namespace BridgeSpectrum
namespace Vision
open Pair

def fundamental : Set Pose := {x | x.2.2 ∈ Ico 0 π}

theorem chart_volume : chart ((volume : Measure Pose).restrict fundamental) := by
  have hm : MeasurableSet fundamental :=
    (measurable_snd.comp measurable_snd) measurableSet_Ico
  filter_upwards [ae_restrict_mem (μ := (volume : Measure Pose)) hm] with x hx
  rw [Real.norm_eq_abs,abs_of_nonneg hx.1]
  exact hx.2.le

variable {K : Kernel Pose}

theorem law_chart (hvol : K.vol = (volume : Measure Pose).restrict fundamental)
    (p : Parameters K) : chart p.law := by
  have h : p.law ≪ K.vol := by
    intro s hs
    unfold Parameters.law Kernel.mid
    rw [Measure.smul_apply,withDensity_absolutelyContinuous _ _ hs,smul_zero]
  have ha : chart K.vol := by rw [hvol]; exact chart_volume
  exact ha.filter_mono h.ae_le

/-- The physical test-function energy. It is evaluated using the two concrete
directional derivatives in Frame.lean. -/
theorem smooth_energy {μ : Measure Pose} [IsFiniteMeasure μ] {h : chart μ}
    (R : Regular h) (f : smooth) :
    energy (closedFrame R).evaluation ((closedFrame R).test f) =
      ∑ i : Fin 2, ∫ x, (fderiv ℝ f.val x (direction i x))^2 ∂μ := by
  rw [Core.test_energy]
  apply Finset.sum_congr rfl
  intro i _
  rw [l2_square]
  apply integral_congr_ae
  have hz : ((closedFrame R).grad i f : Pose → ℝ) =ᵐ[μ] action i f :=
    (mem_action h i f).coeFn_toLp
  exact hz.mono fun x hx => congrArg (fun a : ℝ => a^2) hx

/-- The top-level implication for the projective application. K is not
constructed here. Regularity, the two sector masses and the local estimates
are separate inputs. The conclusion includes sharpness, not just a bound. -/
theorem midpoint_gap {ι : Type*} {l : Filter ι}
    (hvol : K.vol = (volume : Measure Pose).restrict fundamental)
    (p : ι → Parameters K) {s ρ : ℝ} {δ : ι → ℝ}
    (R : ∀ z, Regular (law_chart hvol (p z)))
    (hs : s < π^2/8)
    (ht : Tendsto (fun z => (p z).T) l (𝓝[>] (0:ℝ)))
    (hr : Tendsto (fun z => (p z).tilt) l (𝓝 ρ))
    (hp : Tendsto (fun z => (p z).data.m/(p z).data.plus) l (𝓝 1))
    (hm : Tendsto (fun z => (p z).data.n/(p z).data.minus) l (𝓝 1))
    (hd : Tendsto δ l (𝓝 0))
    (B : ∀ᶠ z in l, Nonempty ((closedFrame (R z)).Bounds (sector_measurable (p z).angle)
        (p z).data.gate (δ z) (Real.exp (s/(p z).T)))) :
    let F := fun z => closedFrame (R z)
    let gapT := fun z => gap (F z).evaluation (F z).derivative
    Tendsto (fun z => (p z).T ^ ((3:ℝ)/2) * Real.exp (π^2/(8*(p z).T)) * gapT z)
      l (𝓝 (16*√(2*(π^2-4)/(π*(3*π^2-4))) * Real.cosh (π*ρ/2))) ∧
    ∀ᶠ z in l, 0 < gapT z ∧
      IsLeast (quotients (F z).evaluation (F z).derivative) (gapT z) ∧
      (∀ x, gapT z * integratedVariance ((F z).evaluation x) ≤ horizontal (F z).derivative x) ∧
      gapT z = lowValue (F z).evaluation 1 := by
  exact projective_rayleigh (p := fun z => (p z).data) (r := fun z => (p z).tilt)
    (A := fun z => (closedFrame (R z)).evaluation) (V := fun z => (closedFrame (R z)).derivative)
    hs ht hr (Eventually.of_forall fun _ => ⟨rfl,rfl⟩)
    (Eventually.of_forall fun z => (p z).coefficient_identity)
    (Eventually.of_forall fun z => (closedFrame (R z)).graph_norm)
    (fun z => sector_measurable (p z).angle) (Eventually.of_forall fun _ => ⟨rfl,rfl⟩)
    hp hm hd (B.mono fun _ h => h.map Core.Bounds.extend)

end Vision
end BridgeSpectrum
