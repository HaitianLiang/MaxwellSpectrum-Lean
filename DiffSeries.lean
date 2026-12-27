import DiffContinuity

/-! Locally uniform Gaussian summation on the full lattice of zero-sum aliases. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


theorem radial_cont (n : ℕ) (t : ℝ) : Continuous (radial (n := n) t) := by
  unfold radial lengthSq
  exact ENNReal.continuous_ofReal.comp (by fun_prop)

theorem radial_dom {t : ℝ} (ht : 0 < t) {x y : Coord n}
    (h : ∀ i, |x i - y i| ≤ 1) (k : Shift n) :
    radial t (x + shift k) ≤ ENNReal.ofReal (exp (n/(2*t))) * radial (2*t) (y + shift k) := by
  have ha : lengthSq (y + shift k) ≤ 2*lengthSq (x + shift k) + 2*n := by
    have hb (i : Fin n) : (y i + shift k i)^2 ≤ 2*(x i + shift k i)^2 + 2 := by
      obtain ⟨hl,hr⟩ := abs_le.mp (h i)
      nlinarith [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hl),
        sq_nonneg (2*(x i + shift k i) - (y i + shift k i))]
    have he := sum_le_sum (s := univ) (fun i _ => hb i)
    simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at he
    simpa only [lengthSq,Pi.add_apply,mul_comm (n:ℝ) 2] using he
  unfold radial
  rw [← ENNReal.ofReal_mul (exp_pos _).le,← exp_add]
  apply ENNReal.ofReal_le_ofReal
  rw [exp_le_exp]
  rw [show (n:ℝ)/(2*t) + -lengthSq (y+shift k)/(2*(2*t)) =
      ((n:ℝ) - lengthSq (y+shift k)/2)/(2*t) by ring]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith

theorem gaussian_series {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {t : ℝ} (ht : 0 < t) {c : X → Coord n} (hc : Continuous c)
    {F : Shift n → X → ℝ≥0∞} (hf : ∀ k, Continuous (F k))
    {C : ℝ≥0∞} (hC : C < ⊤) (hb : ∀ k x, F k x ≤ C) :
    Continuous (fun x => ∑' k, radial t (c x + shift k) * F k x) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  let G := fun z k => radial t (c z + shift k) * F k z
  let A := ENNReal.ofReal (exp (n/(2*t)))
  let D := fun k => A * radial (2*t) (c x + shift k) * C
  have hd : (∫⁻ k, D k ∂Measure.count) ≠ ⊤ := by
    unfold D
    rw [lintegral_count,ENNReal.tsum_mul_right,ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (wrapped_range (by positivity : 0 < 2*t) (c x)).2.ne) hC.ne
  have h := tendsto_lintegral_filter_of_dominated_convergence (μ := Measure.count)
    (l := 𝓝 x) (F := G) (f := G x) D (Eventually.of_forall fun _ => measurable_of_countable _)
    (by
      have he : ∀ᶠ z in 𝓝 x, ∀ i, |c z i - c x i| ≤ 1 := by
        apply eventually_all.mpr
        intro i
        have hh : Continuous (fun z => |c z i - c x i|) := by fun_prop
        exact (hh.continuousAt.eventually (gt_mem_nhds
          (by simp : |c x i - c x i| < 1))).mono fun _ e => e.le
      filter_upwards [he] with z hz
      exact Eventually.of_forall fun k => mul_le_mul' (radial_dom ht hz k) (hb k z))
    hd (Eventually.of_forall fun k => by
      have hr : Continuous (fun z => radial t (c z + shift k)) :=
        (radial_cont n t).comp (hc.add continuous_const)
      exact ENNReal.Tendsto.mul hr.continuousAt (.inr (hb k x |>.trans_lt hC).ne)
        (hf k).continuousAt (.inr ENNReal.ofReal_ne_top))
  simp only [lintegral_count] at h
  exact h

theorem wrapped_continuous {t : ℝ} (ht : 0 < t) :
    Continuous (wrapped (n := n) t) := by
  simpa only [mul_one] using gaussian_series ht (continuous_id (X := Coord n))
    (F := fun _ _ => 1) (fun _ => continuous_const) ENNReal.one_lt_top (fun _ _ => le_rfl)

end Roots
end MaxwellNetwork
