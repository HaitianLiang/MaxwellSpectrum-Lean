import Sectors
import Projective
/-! The moving-measure statement. The Hilbert spaces L²(μ_z) and graph
domains D_z need not be identified for different parameters z. -/
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace BridgeSpectrum
namespace Pair

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]

/-- Defined in terms of the integral inequality, independently of min--max. -/
def bestRate (L : D →L[ℝ] Lp ℝ 2 μ) : ℝ :=
  sSup {r : ℝ | ∀ x, r * integratedVariance (L x) ≤ energy L x}

theorem measured_bounds [CompleteSpace D] {S : Set X} {hS : MeasurableSet S}
    {L : D →L[ℝ] Lp ℝ 2 μ} {p : Data} {δ b : ℝ}
    (A : Tests L hS p.gate δ b)
    (hL : ∀ x, 0 ≤ energy L x) (hm : μ.real S = p.m) (hn : μ.real Sᶜ = p.n)
    {w : ℝ} (hw : δ ≤ w) (hw' : w ≤ 1/8) (hb : b*p.graphRate ≤ w^2) :
    bestRate L = lowValue L 1 ∧ 0 < bestRate L ∧
    (∀ x, bestRate L * integratedVariance (L x) ≤ energy L x) ∧
    (∃ x, integratedVariance (L x) = 1 ∧ energy L x = bestRate L) ∧
    retain w ≤ bestRate L / p.graphRate ∧ bestRate L / p.graphRate ≤ gain δ := by
  have hw0 := A.d0.trans hw
  have hs : b*rate (μ.real S) (μ.real Sᶜ) p.gate ≤ 1/64 := by
    rw [hm,hn]
    exact hb.trans (by nlinarith [mul_le_mul_of_nonneg_left hw' hw0])
  obtain ⟨hp,hg,he⟩ := A.best hL p.gate_pos (hw.trans hw') hs
  have eq : bestRate L = lowValue L 1 := hg.csSup_eq
  have ht := rate_trial A.m A.n p.gate_pos
  have hv := rate_level A.m A.n p.gate_pos
  rw [hm,hn] at hv
  have hh := A.toLocal.comparison A.m A.n
  have hl : level LinearMap.id (edge (μ.real S) (μ.real Sᶜ) p.gate) 2 = p.graphRate := by
    rw [hm,hn,hv]; rfl
  obtain ⟨_,h1,h2⟩ := hh.comparison hw hw' ⟨_,ht⟩ (by rw [hl]; exact hb)
  rw [hl] at h1 h2
  rw [eq]
  exact ⟨rfl,hp,hg.1,he,(le_div_iff₀ p.rate_positive).mpr h1,
    (div_le_iff₀ p.rate_positive).mpr h2⟩

section Family
variable {ι : Type*} {l : Filter ι} {p : ι → Data}
  {ν : ι → Measure X} [∀ z, IsFiniteMeasure (ν z)] {S : ι → Set X}
  {E : ι → Type*} [∀ z, NormedAddCommGroup (E z)] [∀ z, InnerProductSpace ℝ (E z)]
  [∀ z, CompleteSpace (E z)] {L : ∀ z, E z →L[ℝ] Lp ℝ 2 (ν z)}
  {δ b : ι → ℝ}

/-- The spectral gap is the supremum of all rates in the integral inequality.
The data and estimates can hold eventually, with arbitrary changes elsewhere. -/
theorem measured_limit
    (hL : ∀ᶠ z in l, ∀ x, 0 ≤ energy (L z) x)
    (hS : ∀ z, MeasurableSet (S z))
    (mass : ∀ᶠ z in l, (ν z).real (S z) = (p z).m ∧ (ν z).real (S z)ᶜ = (p z).n)
    (hp : Tendsto (fun z => (p z).m/(p z).plus) l (𝓝 1))
    (hm : Tendsto (fun z => (p z).n/(p z).minus) l (𝓝 1))
    (hd : Tendsto δ l (𝓝 0))
    (hb : Tendsto (fun z => b z * (p z).sharp) l (𝓝 0))
    (tests : ∀ᶠ z in l, Nonempty (Tests (L z) (hS z) (p z).gate (δ z) (b z))) :
    Tendsto (fun z => bestRate (L z)/(p z).sharp) l (𝓝 1) ∧
    ∀ᶠ z in l, bestRate (L z) = lowValue (L z) 1 ∧ 0 < bestRate (L z) ∧
      (∀ x, bestRate (L z) * integratedVariance (L z x) ≤ energy (L z) x) ∧
      (∃ x, integratedVariance (L z x) = 1 ∧ energy (L z) x = bestRate (L z)) := by
  have hg := graph_asymptotic hp hm
  have hs : Tendsto (fun z => b z * (p z).graphRate) l (𝓝 0) := by
    have h := hb.mul hg
    rw [mul_one] at h
    exact h.congr' (Eventually.of_forall fun z => by
      have := (p z).sharp_pos
      field_simp
      ring)
  let w := fun z => δ z + Real.sqrt (b z * (p z).graphRate)
  have hw : Tendsto w l (𝓝 0) := by simpa [w] using hd.add hs.sqrt
  have hall := (tests.and (hL.and (mass.and
    (hw.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/8)))))).mono
    (fun z hz => by
      have h : b z * (p z).graphRate ≤ w z ^ 2 := by
        rw [← Real.sq_sqrt (mul_pos hz.1.some.b0 (p z).rate_positive).le]
        exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_add_of_nonneg_left hz.1.some.d0) _
      exact measured_bounds hz.1.some hz.2.1 hz.2.2.1.1 hz.2.2.1.2
        (le_add_of_nonneg_right (Real.sqrt_nonneg _)) hz.2.2.2 h)
  have hup : Tendsto (fun z => gain (δ z)) l (𝓝 1) := by
    have hh : ContinuousAt gain 0 := by unfold gain; fun_prop (disch := norm_num)
    simpa [gain,Function.comp_def] using hh.tendsto.comp hd
  have hlo : Tendsto (fun z => retain (w z)) l (𝓝 1) := by
    have hh : ContinuousAt retain 0 := by unfold retain; fun_prop (disch := norm_num)
    simpa [retain,Function.comp_def] using hh.tendsto.comp hw
  have hrel : Tendsto (fun z => bestRate (L z)/(p z).graphRate) l (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hup
      (hall.mono fun _ h => h.2.2.2.2.1) (hall.mono fun _ h => h.2.2.2.2.2)
  have hh := hrel.mul hg
  rw [mul_one] at hh
  exact ⟨hh.congr' (Eventually.of_forall fun z => div_mul_div_cancel₀ (p z).rate_positive.ne'),
    hall.mono fun _ h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩⟩


/-- Critical-window conclusion for the integral Poincaré rate on varying
finite measure spaces. Includes vanishing or moving tilt. -/
theorem measured_projective {s ρ : ℝ} {r : ι → ℝ}
    (hs : s < π^2/8)
    (ht : Tendsto (fun z => (p z).T) l (𝓝[>] (0:ℝ)))
    (hr : Tendsto r l (𝓝 ρ))
    (hde : ∀ᶠ z in l, (p z).d = π/2-(p z).T*r z ∧ (p z).e = π/2+(p z).T*r z)
    (hK : Tendsto (fun z => (p z).K) l (𝓝 (prK+prK)))
    (hwp : Tendsto (fun z => (p z).Wp) l (𝓝 prW))
    (hwm : Tendsto (fun z => (p z).Wm) l (𝓝 prW))
    (hL : ∀ᶠ z in l, ∀ x, 0 ≤ energy (L z) x)
    (hS : ∀ z, MeasurableSet (S z))
    (mass : ∀ᶠ z in l, (ν z).real (S z) = (p z).m ∧ (ν z).real (S z)ᶜ = (p z).n)
    (hp : Tendsto (fun z => (p z).m/(p z).plus) l (𝓝 1))
    (hm : Tendsto (fun z => (p z).n/(p z).minus) l (𝓝 1))
    (hd : Tendsto δ l (𝓝 0))
    (tests : ∀ᶠ z in l, Nonempty (Tests (L z) (hS z) (p z).gate (δ z)
        (Real.exp (s/(p z).T)))) :
    Tendsto (fun z => magnify (p z).T * bestRate (L z)) l (𝓝 (prC*Real.cosh (π*ρ/2))) ∧
    ∀ᶠ z in l, bestRate (L z) = lowValue (L z) 1 ∧ 0 < bestRate (L z) ∧
      (∀ x, bestRate (L z) * integratedVariance (L z x) ≤ energy (L z) x) ∧
      (∃ x, integratedVariance (L z x) = 1 ∧ energy (L z) x = bestRate (L z)) := by
  have hb := window_separation hs ht hr hde hK hwp hwm
  obtain ⟨hrel,he⟩ := measured_limit hL hS mass hp hm hd hb tests
  have hh := (profile_limit ht hr hde hK hwp hwm).mul hrel
  rw [mul_one] at hh
  refine ⟨hh.congr' (Eventually.of_forall fun z => ?_),he⟩
  have := (p z).sharp_pos
  field_simp
  ring

end Family
end Pair
end BridgeSpectrum
