import FlowIntegrability

/-! Polynomial jet estimates with common constants on a compact interval of positive times. -/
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

def actionCost (t a : ℝ) (β : ℝ → ℝ) (n : ℤ) (z : Pose) :=
  -quadratic (dual (cov t a β n z)) z.1 z.2.1 + -(inc a n z)^2

theorem action_poly (t a : ℝ) : Poly t a (actionCost t a) :=
  (quad_poly t a).neg.add (Poly.inc t a).sq.neg

theorem rescale_valid {t a : ℝ} {β : ℝ → ℝ} (hv : Valid t a β) :
    Valid 1 a (fun s => √t*β s) ∧
    ∀ l, matrix 1 a l (fun s => √t*β s) = matrix t a l β := by
  have he (l : ℝ) : angle 1 a l (fun s => √t*β s) = angle t a l β := by
    funext u; simp [angle]
  have hm (l : ℝ) : matrix 1 a l (fun s => √t*β s) = matrix t a l β := by rw [matrix,he]; rfl
  exact ⟨⟨continuous_const.mul hv.1,fun l => by rw [hm]; exact hv.2 l⟩,hm⟩

theorem uniform_factors (a : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ m : ℕ, ∀ t β, Valid t a β → ∀ n z,
      Jet (fun y => √(cov t a β n y).det⁻¹) z (C*radius t a β n z^m) ∧
      Jet (actionCost t a β n) z (C*radius t a β n z^m) := by
  obtain ⟨C,hC,m,h⟩ := sqrt_poly 1 a
  obtain ⟨D,hD,k,j⟩ := action_poly 1 a
  refine ⟨C+D,by positivity,m+k,?_⟩
  intro t β hv n z
  obtain ⟨hv',he⟩ := rescale_valid hv
  have hh := h _ hv' n z
  have hj := j _ hv' n z
  have hr := (radius_ge hv n z).1
  have ha : C*radius t a β n z^m ≤ (C+D)*radius t a β n z^(m+k) :=
    mul_le_mul (by linarith) (pow_le_pow_right₀ hr (by omega))
      (pow_nonneg (zero_le_one.trans hr) _) (by positivity)
  have hb : D*radius t a β n z^k ≤ (C+D)*radius t a β n z^(m+k) :=
    mul_le_mul (by linarith) (pow_le_pow_right₀ hr (by omega))
      (pow_nonneg (zero_le_one.trans hr) _) (by positivity)
  have eu : actionCost 1 a (fun s => √t * β s) n = actionCost t a β n := by
    funext y
    simp only [actionCost,cov,he]
  rw [eu] at hj
  simp only [radius,cov,he] at hh hj ha hb ⊢
  exact ⟨hh.mono ha,hj.mono hb⟩

theorem base_anti {s t : ℝ} (hs : 0 < s) (ht : s ≤ t) : baseFactor t ≤ baseFactor s := by
  have h := hs.trans_le ht
  unfold baseFactor; gcongr

theorem common_jet {s : ℝ} (hs : 0 < s) (a : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ m : ℕ, ∀ t, s ≤ t → ∀ β, Valid t a β → ∀ n z,
      Jet (density t a β n) z (C * radius t a β n z ^ m * kinetic t a β n z) := by
  obtain ⟨C,hC,m,h⟩ := uniform_factors a
  let D := 4*C*(2*s)⁻¹
  have hD : 0 ≤ D := by unfold D; positivity
  have hb := base_pos hs
  refine ⟨4*(4*baseFactor s*C)*(1+D)^2,by positivity,m+m*2,?_⟩
  intro t ht β hv n z
  have ht' := hs.trans_le ht
  let R := radius t a β n z
  have hr : 1 ≤ R := (radius_ge hv n z).1
  have hr' := zero_le_one.trans hr
  obtain ⟨hu,hg⟩ := h t β hv n z
  have h₀ := ((Jet.const (baseFactor t) z).mono ((Real.norm_of_nonneg (base_pos ht').le).le.trans
    (base_anti hs ht))).mul hu
  have h₁ := (hg.mul ((Jet.const ((2*t)⁻¹) z).mono (show ‖(2*t)⁻¹‖ ≤ (2*s)⁻¹ by
    rw [Real.norm_of_nonneg (by positivity)]; gcongr))).exp
  have he (y : Pose) : exp (actionCost t a β n y * (2*t)⁻¹) = kinetic t a β n y := by
    rw [← div_eq_mul_inv,actionCost,add_div,exp_add]; rfl
  have he' : density t a β n =
      fun y => baseFactor t * √(cov t a β n y).det⁻¹ * kinetic t a β n y := by
    funext y
    simp only [density,baseFactor,kinetic,sqrt_inv,one_div,mul_inv]
    ring
  have ha := h₀.mul h₁
  simp only [he] at ha
  rw [he']
  apply ha.mono
  have hx : 1+4*(C*R^m)*(2*s)⁻¹ ≤ (1+D)*R^m := by
    unfold D; linarith only [one_le_pow₀ hr (n := m)]
  have hn := kinetic_pos t a β n z
  change 4*(4*baseFactor s*(C*R^m))*(kinetic t a β n z*(1+4*(C*R^m)*(2*s)⁻¹)^2) ≤ _
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hx 2) hn.le) (by positivity : 0 ≤ 4*(4*baseFactor s*(C*R^m)))).trans ?_
  apply le_of_eq
  rw [pow_add,pow_mul]; unfold R; ring

end Regularity
end Sew
end Lift
end Vision
end BridgeSpectrum
