import BridgeCovariance

/-! Fourth-moment bound for the negative half power of the conditional determinant. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology
namespace BridgeSpectrum
namespace Vision
namespace Lift
open Pair.Rotating

def moment4 (β : ℝ → ℝ) (u : ℝ) := (β u)^4 / (u*(1-u))^2
def mass4 (β : ℝ → ℝ) := ∫ u in unitTime, moment4 β u
def width (d B : ℝ) := 1/(2048*(1+d^2+B))
def liftPath (T d : ℝ) (β : ℝ → ℝ) (u : ℝ) := d*u + √T*β u
def winding (d : ℝ) (j : ℤ) := d+j*π

theorem moment4_nn (β : ℝ → ℝ) (u : ℝ) : 0 ≤ moment4 β u := by
  unfold moment4; positivity

theorem mass4_nn (β : ℝ → ℝ) : 0 ≤ mass4 β :=
  integral_nonneg (moment4_nn _)

theorem width_spec (d : ℝ) {B : ℝ} (hB : 0 ≤ B) :
    0 < width d B ∧ width d B ≤ 1 ∧
    width d B * d^2 ≤ 1/2048 ∧ width d B * B ≤ 1/2048 := by
  have hp : 0 < width d B := by unfold width; positivity
  have he : width d B * (1+d^2+B) = 1/2048 := by
    have : 0 < 1+d^2+B := by positivity
    unfold width
    field_simp; ring
  have hx := mul_nonneg hp.le (sq_nonneg d)
  have hy := mul_nonneg hp.le hB
  exact ⟨hp,by linarith,by linarith,by linarith⟩

variable {β : ℝ → ℝ} {u h T d : ℝ}

theorem small_variance (h₀ : β 0 = 0) (h₁ : β 1 = 0) (hu : u ∈ unitTime)
    (hsmall : u*(1-u) ≤ h) : (β u)^2 ≤ 1/64 + 16*h^2*moment4 β u := by
  have he : (u*(1-u))^2 * moment4 β u = (β u)^4 := by
    by_cases a : u=0
    · simp [a,h₀]
    by_cases b : u=1
    · simp [b,h₁]
    unfold moment4
    rw [mul_div_cancel₀ _ (pow_ne_zero 2 (mul_ne_zero a (sub_ne_zero.mpr (Ne.symm b))))]
  have hx := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (mul_nonneg hu.1 (sub_nonneg.mpr hu.2)) hsmall 2) (moment4_nn β u)
  rw [he] at hx
  linarith only [hx,sq_nonneg (4*(β u)^2-1/8)]

theorem endpoint_envelope (h₀ : β 0 = 0) (h₁ : β 1 = 0)
    (ht : 0 ≤ T) (ht' : T ≤ 1) (hu : u ∈ unitTime) (hsmall : u*(1-u) ≤ h)
    {v c : ℝ} (hv : |v| ≤ h) (hδ : |c| ≤ 1/16) :
    sin (d*v+√T*β u+c)^2 ≤ 1/12 + 4*d^2*h^2 + (64*h^2)*moment4 β u := by
  have hv' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hv 2) (sq_nonneg d)
  have hc := pow_le_pow_left₀ (abs_nonneg _) hδ 2
  rw [sq_abs] at hv' hc
  have hb : (√T*β u)^2 ≤ 1/64 + 16*h^2*moment4 β u := by
    rw [mul_pow,sq_sqrt ht]
    exact (mul_le_of_le_one_left (sq_nonneg _) ht').trans (small_variance h₀ h₁ hu hsmall)
  apply Real.sin_sq_le_sq.trans
  linarith only [hv',hc,hb,sq_nonneg (d*v - √T*β u),
    sq_nonneg (d*v + √T*β u - c),sq_nonneg c]

theorem integral_envelope {a b : ℝ} (h₀ : 0 ≤ a) (h₁ : b ≤ 1) (hl : b-a = h)
    (hh : 0 < h) (hh' : h ≤ 1) (hd : h*d^2 ≤ 1/2048)
    (hb : h*mass4 β ≤ 1/2048) (hi : IntegrableOn (moment4 β) unitTime)
    {g : ℝ → ℝ} (hg : Continuous g)
    (he : ∀ u ∈ Icc a b, g u ≤ 1/12 + 4*d^2*h^2 + (64*h^2)*moment4 β u) :
    (∫ u in Icc a b, g u) ≤ h/8 := by
  have hs : Icc a b ⊆ unitTime := Icc_subset_Icc h₀ h₁
  have hm : (∫ u in Icc a b, moment4 β u) ≤ mass4 β :=
    setIntegral_mono_set hi (Eventually.of_forall (moment4_nn _))
      (Eventually.of_forall fun _ => @hs _)
  have hf := (continuous_const (y := 1/12 + 4*d^2*h^2)).integrableOn_Icc
    (a := a) (b := b) (μ := volume)
  have hf' : IntegrableOn (fun u => 1/12 + 4*d^2*h^2 + (64*h^2)*moment4 β u) (Icc a b) :=
    hf.add (((hi.mono_set hs).const_mul _))
  refine (setIntegral_mono_on hg.integrableOn_Icc hf' measurableSet_Icc he).trans ?_
  rw [integral_add hf ((hi.mono_set hs).const_mul _),integral_const_mul,setIntegral_const,
    Real.volume_real_Icc,hl,max_eq_left hh.le,smul_eq_mul]
  have hz := mul_le_mul_of_nonneg_left hm (sq_nonneg h)
  have hv := mul_le_mul_of_nonneg_left hd (sq_nonneg h)
  linarith only [hz,hv,mul_le_mul_of_nonneg_left hb hh.le,
    mul_le_mul_of_nonneg_left hh' hh.le,hh]

theorem lift_continuous (hc : Continuous β) : Continuous (liftPath T d β) := by
  unfold liftPath; fun_prop

theorem winding_det (hc : Continuous β) (h₀ : β 0 = 0) (h₁ : β 1 = 0)
    (hi : IntegrableOn (moment4 β) unitTime) (ht : 0 ≤ T) (ht' : T ≤ 1)
    (ha : |d-π/2| ≤ 1/16) (j : ℤ) :
    (width (winding d j) (mass4 β)/8)^2 ≤ (covariance (liftPath T (winding d j) β)).det := by
  let l := winding d j
  let h := width l (mass4 β)
  obtain ⟨hh,hh',hd,hb⟩ := width_spec l (mass4_nn β)
  have hpath : Continuous (liftPath T l β) := lift_continuous hc
  apply covariance_lower hpath hh hh'
  · apply integral_envelope le_rfl hh' (sub_zero h) hh hh' hd hb hi
      ((Real.continuous_sin.comp hpath).pow 2)
    intro u hu
    have hu' : u ∈ unitTime := ⟨hu.1,hu.2.trans hh'⟩
    have hs := endpoint_envelope (d := l) h₀ h₁ ht ht' hu'
      (by have hle : u ≤ h := hu.2; linarith only [hle,sq_nonneg u] : u*(1-u) ≤ h)
      (by simpa [abs_of_nonneg hu.1] using hu.2 : |u| ≤ h) (c := 0) (by norm_num)
    simpa [liftPath,l,h] using hs
  · apply integral_envelope (sub_nonneg.mpr hh') le_rfl (by ring) hh hh' hd hb hi
      ((Real.continuous_cos.comp hpath).pow 2)
    intro u hu
    have hu' : u ∈ unitTime := ⟨(sub_nonneg.mpr hh').trans hu.1,hu.2⟩
    have hp : u*(1-u) ≤ h := by nlinarith [hu.1,sq_nonneg (1-u)]
    have hv : |u-1| ≤ h := by rw [abs_of_nonpos (sub_nonpos.mpr hu.2)]; linarith [hu.1]
    have he : liftPath T l β u = (l*(u-1)+√T*β u+(d-π/2) + π/2) + j*π := by
      unfold liftPath l winding; ring
    have hz : |(-1:ℝ)^j| = 1 := by rw [← Real.norm_eq_abs,norm_zpow]; simp
    rw [Function.comp_apply,he,cos_add_int_mul_pi,cos_add_pi_div_two,← sq_abs,abs_mul,hz,one_mul,abs_neg,sq_abs]
    exact endpoint_envelope h₀ h₁ ht ht' hu' hp hv ha

theorem score_nn (φ : ℝ → ℝ) : 0 ≤ score φ := by
  unfold score; positivity

theorem score_bound (hc : Continuous β) (h₀ : β 0 = 0) (h₁ : β 1 = 0)
    (hi : IntegrableOn (moment4 β) unitTime) (ht : 0 ≤ T) (ht' : T ≤ 1)
    (ha : |d-π/2| ≤ 1/16) (j : ℤ) :
    score (liftPath T (winding d j) β) ≤ 16384*(1+(winding d j)^2+mass4 β) := by
  let h := width (winding d j) (mass4 β)
  have hh : 0 < h := (width_spec _ (mass4_nn β)).1
  have hs := Real.sqrt_le_sqrt (winding_det hc h₀ h₁ hi ht ht' ha j)
  rw [Real.sqrt_sq (by positivity : 0 ≤ h/8)] at hs
  unfold score
  refine (one_div_le_one_div_of_le (by positivity : 0 < h/8)
    (hs.trans (le_mul_of_one_le_left (sqrt_nonneg _) (by linarith [pi_gt_three])))).trans ?_
  unfold h width
  rw [one_div,inv_div,one_div,div_inv_eq_mul]
  apply le_of_eq; ring
end Lift
end Vision
end BridgeSpectrum


