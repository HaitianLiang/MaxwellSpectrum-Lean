import ArcLaw

/-! Bounded convergence along horizontal translations and their symmetric difference quotients. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree

open Pair.Rotating Regularity


structure ArcLimit (F : ℝ → Full n → ℝ) (f : Full n → ℝ) : Prop where
  meas : ∀ s, Measurable (F s)
  bound : ∃ C : ℝ, ∀ s : ℝ, |s| ≤ 1 → ∀ z : State n, ‖F s z.val‖ ≤ C
  limit : ∀ z, Tendsto (fun s => F s z) (𝓝[≠] 0) (𝓝 (f z))

variable {F G : ℝ → Full n → ℝ} {f g : Full n → ℝ}

theorem ArcLimit.add (h : ArcLimit F f) (k : ArcLimit G g) :
    ArcLimit (fun s z => F s z+G s z) (fun z => f z+g z) := by
  obtain ⟨C,hC⟩ := h.bound
  obtain ⟨D,hD⟩ := k.bound
  exact ⟨fun s => (h.meas s).add (k.meas s),⟨C+D,fun s hs z =>
    (norm_add_le _ _).trans (add_le_add (hC s hs z) (hD s hs z))⟩,fun z => (h.limit z).add (k.limit z)⟩

theorem ArcLimit.mul (h : ArcLimit F f) (k : ArcLimit G g) :
    ArcLimit (fun s z => F s z*G s z) (fun z => f z*g z) := by
  obtain ⟨C,hC⟩ := h.bound
  obtain ⟨D,hD⟩ := k.bound
  refine ⟨fun s => (h.meas s).mul (k.meas s),⟨C*D,fun s hs z => ?_⟩,fun z => (h.limit z).mul (k.limit z)⟩
  rw [norm_mul]
  exact mul_le_mul (hC s hs z) (hD s hs z) (norm_nonneg _) ((norm_nonneg _).trans (hC s hs z))

theorem ArcLimit.const_mul (a : ℝ) (h : ArcLimit F f) :
    ArcLimit (fun s z => a*F s z) (fun z => a*f z) :=
  (show ArcLimit (fun _ _ => a) (fun _ : Full n => a) from
    ⟨fun _ => measurable_const,⟨‖a‖,fun _ _ _ => le_rfl⟩,fun _ => tendsto_const_nhds⟩).mul h

theorem ArcLimit.sub (h : ArcLimit F f) (k : ArcLimit G g) :
    ArcLimit (fun s z => F s z-G s z) (fun z => f z-g z) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using h.add (k.const_mul (-1))

theorem ArcLimit.sq (h : ArcLimit F f) : ArcLimit (fun s z => F s z^2) (fun z => f z^2) := by
  simpa only [pow_two] using h.mul h

theorem ArcLimit.scale (h : ArcLimit F f) : ArcLimit (fun s z => s*F s z) (fun _ => 0) := by
  have hi : ArcLimit (fun s _ => s) (fun _ : Full n => 0) :=
    ⟨fun _ => measurable_const,⟨1,fun _ hs _ => by simpa using hs⟩,fun _ => nhdsWithin_le_nhds⟩
  simpa only [zero_mul] using hi.mul h

theorem ArcLimit.rev (h : ArcLimit F f) : ArcLimit (fun s => F (-s)) f := by
  obtain ⟨C,hC⟩ := h.bound
  refine ⟨fun _ => h.meas _,⟨C,fun s hs => hC _ (by rwa [abs_neg])⟩,fun z => (h.limit z).comp ?_⟩
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,?_⟩
  · simpa using (show Tendsto (fun s : ℝ => s) (𝓝[≠] 0) (𝓝 0) from nhdsWithin_le_nhds).neg
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact neg_ne_zero.mpr hs

theorem ArcLimit.integral_nonneg (hn : 3 ≤ n) {T : ℝ} (ht : 0 < T) (h : ArcLimit F f)
    (hpos : ∀ s, s ≠ 0 → 0 ≤ ∫ z, F s z.val ∂maxwellMeasure hn T) :
    0 ≤ ∫ z, f z.val ∂maxwellMeasure hn T := by
  haveI := maxwell_probability hn ht
  obtain ⟨C,hC⟩ := h.bound
  have hb : ∀ᶠ s : ℝ in 𝓝[≠] 0, |s| ≤ 1 := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds (by norm_num : (-1:ℝ)<0)
      (by norm_num : (0:ℝ)<1))] with s hs
    exact abs_le.mpr hs
  have hl := tendsto_integral_filter_of_dominated_convergence (μ := maxwellMeasure hn T)
    (F := fun s (z : State n) => F s z.val) (f := fun z => f z.val) (fun _ => C)
    (Eventually.of_forall fun s => ((h.meas s).comp measurable_subtype_coe).aestronglyMeasurable)
    (hb.mono fun s hs => ae_of_all _ (hC s hs)) (integrable_const _)
    (ae_of_all _ fun z => h.limit z.val)
  apply ge_of_tendsto hl
  filter_upwards [self_mem_nhdsWithin] with s hs using hpos s hs

end Roots
end MaxwellNetwork
