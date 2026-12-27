import TreeFinite

/-! Characteristic functions pass to the pathwise limit. This verifies every finite observation, including repeated times. -/
noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal
namespace BridgeSpectrum
namespace Vision
namespace Lift
namespace Sew
namespace WienerTree

theorem gaussian_limit {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {f : ℕ → X → ℝ} {g : X → ℝ} {a : ℕ → ℝ} {b : ℝ}
    (hf : ∀ n, Measurable (f n)) (hg : Measurable g)
    (hc : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    (ha : ∀ n, ∃ v : ℝ≥0, (v:ℝ) = a n ∧ μ.map (f n) = gaussianReal 0 v)
    (hb : Tendsto a atTop (𝓝 b)) :
    ∃ v : ℝ≥0, (v:ℝ) = b ∧ μ.map g = gaussianReal 0 v := by
  choose v hv hl using ha
  have hnn : 0 ≤ b := ge_of_tendsto hb (Eventually.of_forall fun n => by
    rw [← hv n]; exact (v n).2)
  refine ⟨⟨b,hnn⟩,rfl,?_⟩
  apply Measure.ext_of_charFun
  funext t
  let E := fun x : ℝ => Complex.exp (↑(t*x)*Complex.I)
  have he : Continuous E := by unfold E; fun_prop
  have H {p : X → ℝ} (hp : Measurable p) :
      charFun (μ.map p) t = ∫ x, E (p x) ∂μ := by
    rw [← integral_map hp.aemeasurable he.aestronglyMeasurable,charFun_apply_real]
    simp only [E,Complex.ofReal_mul]
  have h₁ : Tendsto (fun n => charFun (μ.map (f n)) t) atTop (𝓝 (charFun (μ.map g) t)) := by
    simp_rw [H hg,H (hf _)]
    refine tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
      (fun n => (he.measurable.comp (hf n)).aestronglyMeasurable)
      (integrable_const _) (fun n => Eventually.of_forall fun x =>
        (Complex.norm_exp_ofReal_mul_I _).le) ?_
    exact hc.mono fun x hx => (he.tendsto _).comp hx
  refine tendsto_nhds_unique h₁ ?_
  simp_rw [hl,charFun_gaussianReal,hv]
  exact (show Continuous (fun x : ℝ => Complex.exp
    ((t:ℂ)*↑(0:ℝ)*Complex.I-(x:ℂ)*(t:ℂ)^2/2)) by fun_prop).continuousAt.tendsto.comp hb

theorem bridge_law {k : ℕ} (u c : Fin k → ℝ) (hu : ∀ i, u i ∈ unitTime) :
    ∃ v : ℝ≥0, (v:ℝ) = pinVar u c ∧
    source.map (fun w => linearObs u c (bridge w)) = gaussianReal 0 v := by
  refine gaussian_limit (fun n => obs_meas (stage_joint n) u c)
    (obs_meas bridge_joint u c) ?_ (fun n => stage_law n u c) (form_limit u c hu)
  filter_upwards [tame_full] with w hw
  exact tendsto_finset_sum _ fun i _ => (stage_limit hw (hu i)).const_mul (c i)

def pinnedPath : PinnedGaussian source where
  path := bridge
  joint := bridge_joint
  cont := bridge_cont
  pin0 := fun w => (bridge_ends w).1
  pin1 := fun w => (bridge_ends w).2
  marginal := by
    intro s hs
    obtain ⟨v,hv,he⟩ := bridge_law (fun _ : Fin 1 => s) (fun _ => 1) (fun _ => hs)
    have he' : v = ⟨s*(1-s),mul_nonneg hs.1 (sub_nonneg.mpr hs.2)⟩ := by
      apply NNReal.eq
      simp [pinVar] at hv
      change (v:ℝ) = s*(1-s)
      rw [hv]; ring
    simpa [linearObs,he'] using he

theorem full_law : BridgeLaw pinnedPath := fun _ u c hu => bridge_law u c hu

end WienerTree
end Sew
end Lift
end Vision
end BridgeSpectrum
