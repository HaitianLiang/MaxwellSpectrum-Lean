import GatePhase

/-! Uniform comparison with the optimal density throughout each bounded rescaled window. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology
namespace BridgeSpectrum
namespace Vision
namespace Lift
namespace Trial
open Pair
open Sew Sew.Regularity
open scoped ENNReal

open Pair.Rotating
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] (B : PinnedGaussian μ)
    {t d : ℝ}
open scoped ContDiff

variable {C : ℝ} (g : Shape C)

def fee (t r x : ℝ) :=
  scaled B t (moveAngle t r) x * ENNReal.ofReal (phaseSlope g t r x ^ 2)

omit [IsProbabilityMeasure μ] in
theorem fee_period (t r x : ℝ) : fee B g t r (x+π) = fee B g t r x := by
  simp only [fee,scaled_period,phaseSlope,phase_period]

theorem rate_strict (x : ℝ) :
    prK*cosh (π*x) * (deriv g.f x)^2 < C*rate x := by
  have h := mul_lt_mul_of_pos_left (g.cap x) (cosh_pos (π*x))
  have he : cosh (π*x)*(C*rate x^2) = C*rate x := by
    have hp := cosh_pos (π*x)
    unfold rate; field_simp; ring
  rw [he] at h
  exact lt_of_eq_of_lt (by ring) h

theorem uniform_closed {ι : Type*} {l : Filter ι} {S : Set ℝ} (hs : IsCompact S)
    {P : ι → ℝ → Prop}
    (h : ∀ v : ℝ, ∀ᶠ z in l ×ˢ 𝓝 v, P z.1 z.2) :
    ∀ᶠ i in l, ∀ v ∈ S, P i v := by
  refine hs.induction_on (p := fun s => ∀ᶠ i in l, ∀ v ∈ s, P i v) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun _ _ hv => hv.elim
  · exact fun _ _ hsub h' => h'.mono fun _ hi v hv => hi v (hsub hv)
  · intro a b h₁ h₂
    filter_upwards [h₁,h₂] with i hi hj
    rintro v (hv|hv)
    · exact hi _ hv
    · exact hj _ hv
  · intro v _
    obtain ⟨_,h₁,Q,h₂,h₃⟩ := eventually_prod_iff.mp (h v)
    exact ⟨{u | Q u},mem_nhdsWithin_of_mem_nhds h₂,h₁.mono fun _ hi _ hv => h₃ hi hv⟩

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {T r v x : ι → ℝ} {ρ σ : ℝ}

omit [IsProbabilityMeasure μ] [l.IsCountablyGenerated] in
theorem fee_near (hv : Tendsto v l (𝓝 σ)) {τ : ℝ} (hτ : τ = σ ∨ τ = -σ)
    (hs : Tendsto (fun i => scaled B (T i) (moveAngle (T i) (r i)) (x i)) l
      (𝓝 (ENNReal.ofReal (prK*cosh (π*σ)))))
    (hp : Tendsto (fun i => phase (T i) (r i) (x i)) l (𝓝 τ)) :
    ∀ᶠ i in l, fee B g (T i) (r i) (x i) ≤ ENNReal.ofReal (C*rate (v i)) := by
  have hd := (g.smooth.continuous_deriv (by simp)).tendsto τ
  have he := ENNReal.Tendsto.mul hs (Or.inr ENNReal.ofReal_ne_top)
    (ENNReal.tendsto_ofReal ((hd.comp hp).pow 2)) (Or.inr ENNReal.ofReal_ne_top)
  have hw := ENNReal.tendsto_ofReal (((rate_smooth.continuous.tendsto σ).comp hv).const_mul C)
  refine (he.eventually_lt hw ?_).mono fun _ hi => hi.le
  rw [← ENNReal.ofReal_mul (mul_pos prK_pos (cosh_pos _)).le,
    ENNReal.ofReal_lt_ofReal_iff_of_nonneg (mul_nonneg
      (mul_pos prK_pos (cosh_pos _)).le (sq_nonneg _))]
  rcases hτ with rfl|rfl
  · exact rate_strict g _
  · simpa only [rate_neg,mul_neg,cosh_neg] using rate_strict g (-σ)

theorem fee_uniform (ht : Tendsto T l (𝓝[>] 0)) (hr : Tendsto r l (𝓝 ρ)) (L : ℝ) :
    ∀ᶠ i in l, ∀ y ∈ Icc (-L) L,
      fee B g (T i) (r i) (moveAngle (T i) y) ≤ ENNReal.ofReal (C*rate y) ∧
      fee B g (T i) (r i) (-(T i*(r i+y))) ≤ ENNReal.ofReal (C*rate y) := by
  apply uniform_closed isCompact_Icc
  intro u
  have ht' := ht.comp (tendsto_fst (g := 𝓝 u))
  have hr' := hr.comp (tendsto_fst (g := 𝓝 u))
  have hu : Tendsto Prod.snd (l ×ˢ 𝓝 u) (𝓝 u) := tendsto_snd
  exact (fee_near B g hu (Or.inr rfl) (first_gate B ht' hr' hu) (first_phase ht' hr' hu)).and
    (fee_near B g hu (Or.inl rfl) (second_gate B ht' hr' hu) (second_phase ht' hr' hu))

end Trial
end Lift
end Vision
end BridgeSpectrum
