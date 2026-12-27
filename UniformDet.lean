import IntegralJets

/-! One common full-measure set for all lifted end angles. Deterministic control by one additional inverse moment. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology
namespace BridgeSpectrum
namespace Vision
namespace Lift
open Pair.Rotating

namespace Sew
open scoped ENNReal

namespace Regularity
open Metric
theorem ends_positive {φ : ℝ → ℝ} (hc : Continuous φ)
    (hs : sin (φ (1)-φ 0) ≠ 0) (x y : ℝ) (h : x ≠ 0 ∨ y ≠ 0) :
    0 < quadratic (covariance φ) x y := by
  rw [integrate_quad hc,unitTime,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  have hf : Continuous (sample φ x y) := by unfold sample; fun_prop
  refine intervalIntegral.integral_pos zero_lt_one hf.continuousOn (fun _ _ => sq_nonneg _) ?_
  by_cases ha : x*cos (φ 0)+y*sin (φ 0) = 0
  · refine ⟨1,by constructor <;> norm_num,sq_pos_of_ne_zero ?_⟩
    intro hb
    rw [sin_sub] at hs
    rcases h with hx|hy
    · apply (mul_ne_zero hx hs)
      linear_combination sin (φ (1))*ha - sin (φ 0)*hb
    · apply (mul_ne_zero hy hs)
      linear_combination cos (φ 0)*hb - cos (φ (1))*ha
  · exact ⟨0,⟨le_rfl,zero_le_one⟩,sq_pos_of_ne_zero ha⟩

theorem ends_good {φ : ℝ → ℝ} (hc : Continuous φ)
    (hs : sin (φ (1)-φ 0) ≠ 0) : good (covariance φ) := by
  let M := covariance φ
  have ha : 0 < M.a := by
    simpa [quadratic,M] using ends_positive hc hs 1 0 (Or.inl one_ne_zero)
  have hd : 0 < M.d := by
    simpa [quadratic,M] using ends_positive hc hs 0 1 (Or.inr one_ne_zero)
  refine ⟨ha,hd,?_⟩
  have he : 0 < quadratic M (-M.b) M.a := ends_positive hc hs _ _ (Or.inr ha.ne')
  change 0 < M.det
  apply pos_of_mul_pos_right _ ha.le
  unfold quadratic at he
  unfold Sym.det
  linarith only [he]


variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (B : PinnedGaussian μ)

theorem all_good {t : ℝ} (ht : 0 < t) (a : ℝ) :
    ∀ᵐ ω ∂μ, ∀ l : ℝ, good (matrix t a l (B.path ω)) := by
  filter_upwards [ae_all_iff.mpr (fun n : ℤ => matrix_good B ht a (n*π))] with ω h l
  by_cases he : sin l = 0
  · obtain ⟨n,hn⟩ := Real.sin_eq_zero_iff.mp he
    convert h n using 2
    all_goals first | exact hn | exact hn.symm
  · apply ends_good (leg_continuous B t a l ω)
    simpa [angle,B.pin0,B.pin1] using he

theorem det_le {M : Sym} (_h : good M) (tr : M.a + M.d = 1) : M.det ≤ 1 := by
  unfold Sym.det
  nlinarith [sq_nonneg (M.a-M.d),sq_nonneg M.b,congrArg (fun x => x^2) tr]

def patch (l : ℝ) := Icc (l-2) (l+2)
theorem patch_vol (l : ℝ) : volume.real (patch l) = 4 := by
  rw [patch,Real.volume_real_Icc, max_eq_left (by linarith)]; ring

theorem near_inv {d : ℝ → ℝ} {K l v : ℝ} (m : ℕ)
    (hp : ∀ u, 0 < d u) (hl : d v ≤ 1) (hk : 1 ≤ K)
    (hd : ∀ u, d u - d v ≤ K * |u-v|) (hv : |v-l| ≤ 1)
    (hi : IntegrableOn (fun u => (d u)⁻¹^(m+1)) (patch l)) :
    (d v)⁻¹^m ≤ (2^(m+1)*K) * ∫ u in patch l, (d u)⁻¹^(m+1) := by
  have hk' : 0 < K := by linarith
  have hv' := hp v
  let w := d v/K
  have hw : 0 < w := by unfold w; positivity
  have hw' : w ≤ 1 := (div_le_one hk').mpr (hl.trans hk)
  have hs : Icc v (v+w) ⊆ patch l := by
    intro y hy
    obtain ⟨h₁,h₂⟩ := abs_le.mp hv
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have h₁ : (∫ _ in Icc v (v+w), ((2*d v)⁻¹)^(m+1)) ≤
      ∫ u in Icc v (v+w), (d u)⁻¹^(m+1) := by
    refine setIntegral_mono_on (integrableOn_const.mpr (.inr ?_)) (hi.mono_set hs) measurableSet_Icc ?_
    · simp
    intro u hu
    apply pow_le_pow_left₀ (by positivity)
    apply (inv_le_inv₀ (by positivity) (hp u)).mpr
    have he := hd u
    rw [abs_of_nonneg (sub_nonneg.mpr hu.1)] at he
    have hb : u-v ≤ d v / K := by change u-v ≤ w; linarith [hu.2]
    nlinarith [(le_div_iff₀ hk').mp hb]
  have h₂ : (∫ u in Icc v (v+w), (d u)⁻¹^(m+1)) ≤
      ∫ u in patch l, (d u)⁻¹^(m+1) :=
    setIntegral_mono_set hi (Eventually.of_forall (fun u => by have := hp u; positivity)) (Eventually.of_forall (fun _ h => hs h))
  rw [setIntegral_const,Real.volume_real_Icc,smul_eq_mul,add_sub_cancel_left] at h₁
  have hh := mul_le_mul_of_nonneg_left (h₁.trans h₂) (by positivity : 0 ≤ (2:ℝ)^(m+1)*K)
  refine le_trans (le_of_eq ?_) hh
  dsimp [w]
  rw [mul_inv, mul_pow, inv_pow, inv_pow, inv_pow]
  field_simp
  ring

end Regularity

end Sew

end Lift
end Vision
end BridgeSpectrum

