import Recovery
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Exponential separation on compact angular parameter sets. -/
noncomputable section
open Filter
open scoped Topology
namespace BridgeSpectrum
namespace Pair
variable {ι : Type*} {l : Filter ι} {p : ι → Data}

def term (T s x : ℝ) := (T⁻¹)^((3:ℝ)/2)*Real.exp (-(x^2/2-s)*T⁻¹)

theorem scaled_rate (p : Data) (s : ℝ) :
    Real.exp (s/p.T)*p.sharp = Real.sqrt (2/Real.pi) *
      (p.K/p.Wp * term p.T s p.e + p.K/p.Wm * term p.T s p.d) := by
  have h (x : ℝ) : Real.exp (-(x^2/2-s)*p.T⁻¹) =
      Real.exp (s/p.T) * Real.exp (-(x^2)/(2*p.T)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  unfold Data.sharp term
  rw [Real.inv_rpow p.t0.le, h, h]
  simp only [div_eq_mul_inv]
  ring

theorem term_bound {T A s x : ℝ} (ht : 0 < T) (hx : A ≤ x^2/2) :
    term T s x ≤ (T⁻¹)^((3:ℝ)/2)*Real.exp (-(A-s)*T⁻¹) := by
  unfold term
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

/-- A lower bound for both barrier heights and a common upper bound
for the two prefactors suffice. s corresponds to twice epsilon. -/
theorem scale_separation {s A C : ℝ} (hs : s < A)
    (ht : Tendsto (fun z => (p z).T) l (𝓝[>] (0:ℝ)))
    (hc : ∀ᶠ z in l, A ≤ (p z).d^2/2 ∧ A ≤ (p z).e^2/2 ∧
      (p z).K/(p z).Wp ≤ C ∧ (p z).K/(p z).Wm ≤ C) :
    Tendsto (fun z => Real.exp (s/(p z).T)*(p z).sharp) l (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((3:ℝ)/2)
    (A-s) (sub_pos.mpr hs)).comp (tendsto_inv_nhdsGT_zero.comp ht)
  have hu := ((h.const_mul C).add (h.const_mul C)).const_mul (Real.sqrt (2/Real.pi))
  simp only [Function.comp_def, mul_zero, add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun z => mul_nonneg (Real.exp_pos _).le (p z).sharp_pos.le) ?_
  filter_upwards [hc] with z hz
  obtain ⟨hd,he,hp,hm⟩ := hz
  rw [scaled_rate]
  have hk := (p z).k0
  have hw := (p z).wp
  have ht' := (p z).t0
  have hC := (div_pos hk hw).le.trans hp
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  exact add_le_add (mul_le_mul hp (term_bound ht' he) (by unfold term; positivity) hC)
    (mul_le_mul hm (term_bound ht' hd) (by unfold term; positivity) hC)

variable {D H : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Conditional sharp rate in the two-sector model. No input about the
spectrum, about b times the gap or about the relative size of the wells. -/
theorem two_sector {s A C : ℝ} {L : ι → D →L[ℝ] H} {δ : ι → ℝ}
    (hs : s < A)
    (ht : Tendsto (fun z => (p z).T) l (𝓝[>] (0:ℝ)))
    (hc : ∀ᶠ z in l, A ≤ (p z).d^2/2 ∧ A ≤ (p z).e^2/2 ∧
      (p z).K/(p z).Wp ≤ C ∧ (p z).K/(p z).Wm ≤ C)
    (hp : Tendsto (fun z => (p z).m/(p z).plus) l (𝓝 1))
    (hm : Tendsto (fun z => (p z).n/(p z).minus) l (𝓝 1))
    (hd : Tendsto δ l (𝓝 0))
    (Q : ∀ᶠ z in l, Nonempty (Local (L z) (p z).m (p z).n
      (p z).gate (δ z) (Real.exp (s/(p z).T)))) :
    Tendsto (fun z => lowValue (L z) 1/(p z).sharp) l (𝓝 1) :=
  from_local hp hm Q hd (scale_separation hs ht hc)

end Pair
end BridgeSpectrum
