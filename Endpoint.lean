import Coefficients
/-! A Rayleigh-quotient formulation with a varying finite measure and a
varying horizontal graph domain. The gradient and the analytic estimates
still need to be constructed in the diffusion model. -/
noncomputable section
open Real Filter MeasureTheory
open scoped Topology
namespace BridgeSpectrum
namespace Pair

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D] {k : ℕ}

/-- The sum of the squared L² norms of the prescribed gradient components. -/
def horizontal (Y : Fin k → D →ₗ[ℝ] Lp ℝ 2 μ) (x : D) : ℝ :=
  ∑ i, ∫ z, (Y i x z)^2 ∂μ

def quotients (L : D →L[ℝ] Lp ℝ 2 μ) (Y : Fin k → D →ₗ[ℝ] Lp ℝ 2 μ) : Set ℝ :=
  {r | ∃ x, 0 < integratedVariance (L x) ∧ horizontal Y x / integratedVariance (L x) = r}

def gap (L : D →L[ℝ] Lp ℝ 2 μ) (Y : Fin k → D →ₗ[ℝ] Lp ℝ 2 μ) :=
  sInf (quotients L Y)

variable {L : D →L[ℝ] Lp ℝ 2 μ} {Y : Fin k → D →ₗ[ℝ] Lp ℝ 2 μ}

omit [IsFiniteMeasure μ] in
theorem horizontal_energy
    (h : ∀ x, ‖x‖^2 = ‖L x‖^2 + ∑ i, ‖Y i x‖^2) (x : D) :
    0 ≤ energy L x ∧ horizontal Y x = energy L x := by
  rw [energy,h,add_sub_cancel_left]
  exact ⟨Finset.sum_nonneg (fun _ _ => sq_nonneg _),
    Finset.sum_congr rfl (fun i _ => (l2_square (Y i x)).symm)⟩

omit [IsFiniteMeasure μ] in
theorem rayleigh
    (h : ∀ x, ‖x‖^2 = ‖L x‖^2 + ∑ i, ‖Y i x‖^2)
    (hP : ∀ x, bestRate L * integratedVariance (L x) ≤ energy L x)
    (ha : ∃ x, integratedVariance (L x) = 1 ∧ energy L x = bestRate L) :
    IsLeast (quotients L Y) (bestRate L) := by
  obtain ⟨x,hx,he⟩ := ha
  refine ⟨⟨x,by rw [hx]; exact one_pos,?_⟩,?_⟩
  · rw [hx,div_one,(horizontal_energy h x).2,he]
  · rintro r ⟨y,hy,rfl⟩
    rw [(horizontal_energy h y).2]
    exact (le_div_iff₀ hy).mpr (hP y)

open Rotating
/-- Conditional projective law for the infimum of the integrated Rayleigh
quotient. It includes eventual attainment, positivity and the sharp inequality.
The coefficients here are determinant formulas, not a postulated limit. -/
theorem projective_rayleigh
    {ι : Type*} {l : Filter ι} {p : ι → Data} {r δ : ι → ℝ} {s ρ : ℝ}
    {ν : ι → Measure X} [∀ z, IsFiniteMeasure (ν z)] {S : ι → Set X}
    {E : ι → Type*} [∀ z, NormedAddCommGroup (E z)] [∀ z, InnerProductSpace ℝ (E z)]
    [∀ z, CompleteSpace (E z)] {A : ∀ z, E z →L[ℝ] Lp ℝ 2 (ν z)}
    {V : ∀ z, Fin 2 → E z →ₗ[ℝ] Lp ℝ 2 (ν z)}
    (hs : s < π^2/8)
    (ht : Tendsto (fun z => (p z).T) l (𝓝[>] (0:ℝ)))
    (hr : Tendsto r l (𝓝 ρ))
    (hde : ∀ᶠ z in l, (p z).d = π/2-(p z).T*r z ∧ (p z).e = π/2+(p z).T*r z)
    (hc : ∀ᶠ z in l, coefficients (p z))
    (hgraph : ∀ᶠ z in l, ∀ x, ‖x‖^2 = ‖A z x‖^2 + ∑ i, ‖V z i x‖^2)
    (hS : ∀ z, MeasurableSet (S z))
    (mass : ∀ᶠ z in l, (ν z).real (S z) = (p z).m ∧ (ν z).real (S z)ᶜ = (p z).n)
    (hp : Tendsto (fun z => (p z).m/(p z).plus) l (𝓝 1))
    (hm : Tendsto (fun z => (p z).n/(p z).minus) l (𝓝 1))
    (hd : Tendsto δ l (𝓝 0))
    (tests : ∀ᶠ z in l, Nonempty (Tests (A z) (hS z) (p z).gate (δ z)
        (Real.exp (s/(p z).T)))) :
    Tendsto (fun z => (p z).T ^ ((3:ℝ)/2) * Real.exp (π^2/(8*(p z).T)) * gap (A z) (V z))
      l (𝓝 (16*√(2*(π^2-4)/(π*(3*π^2-4))) * Real.cosh (π*ρ/2))) ∧
    ∀ᶠ z in l, 0 < gap (A z) (V z) ∧
      IsLeast (quotients (A z) (V z)) (gap (A z) (V z)) ∧
      (∀ x, gap (A z) (V z) * integratedVariance (A z x) ≤ horizontal (V z) x) ∧
      gap (A z) (V z) = lowValue (A z) 1 := by
  obtain ⟨hp',hm',hk⟩ := limits ht hr hde hc
  have hL := hgraph.mono fun _ h x => (horizontal_energy h x).1
  obtain ⟨hlim,he⟩ := measured_projective hs ht hr hde hk hp' hm' hL hS mass hp hm hd tests
  have hmin : ∀ᶠ z in l, IsLeast (quotients (A z) (V z)) (bestRate (A z)) := by
    filter_upwards [hgraph,he] with z h hz
    exact rayleigh h hz.2.2.1 hz.2.2.2
  constructor
  · apply hlim.congr'
    filter_upwards [hmin] with z hz
    rw [gap,hz.csInf_eq]; rfl
  · filter_upwards [hgraph,he,hmin] with z h hz hmin'
    rw [gap,hmin'.csInf_eq]
    exact ⟨hz.2.1,hmin',fun x => (hz.2.2.1 x).trans_eq (horizontal_energy h x).2.symm,hz.1⟩

end Pair
end BridgeSpectrum
