import RootBounds

/-! Two-sided estimates and the common logarithmic barrier for every moving positive graph level. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open BridgeSpectrum
variable {T c r : ℝ} {d : Coord n}

theorem mass_exp (T : ℝ) (d : Coord n) (i : Fin n) :
    (amp T d i)⁻¹ ^ 2 = exp (d i/T) := by
  rw [amp,← exp_neg,sq,← exp_add]
  congr 1
  ring

theorem edge_exp (c T : ℝ) (d : Coord n) (i j : Fin n) :
    conductance c T d i j = c/2 * exp ((-(d i + d j)/2 - (d i-d j)^2/4)/T) := by
  rw [conductance,off,amp,amp,mul_assoc,mul_assoc,← exp_add,← exp_add]
  congr 2
  ring

theorem edge_bounds (hc : 0 < c) (ht : 0 < T) (hd : ∀ i, |d i| ≤ r) (i j : Fin n) :
    c * exp ((-r-r^2)/T) / 2 ≤ conductance c T d i j ∧
    conductance c T d i j ≤ c * exp (r/T) / 2 := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp (hd i)
  obtain ⟨h₃,h₄⟩ := abs_le.mp (hd j)
  have hh : (d i - d j)^2 ≤ (2*r)^2 := by
    apply sq_le_sq.mpr
    exact (abs_sub _ _).trans ((add_le_add (hd i) (hd j)).trans (by rw [two_mul]; exact le_abs_self _))
  rw [edge_exp,div_mul_eq_mul_div]
  constructor <;> gcongr <;> nlinarith [sq_nonneg (d i-d j)]

theorem exponential_bounds {k : ℕ} (hc : 0 < c) (ht : 0 < T)
    (hk : 2 ≤ k) (hn : k ≤ n) (hd : ∀ i, |d i| ≤ r) :
    n*c * exp ((-2*r-r^2)/T) ≤ (network hc T d).gamma k ∧
    (network hc T d).gamma k ≤ n*c * exp (2*r/T) := by
  have hm (i : Fin n) : exp (-r/T) ≤ (amp T d i)⁻¹ ^ 2 ∧ (amp T d i)⁻¹ ^ 2 ≤ exp (r/T) := by
    rw [mass_exp]
    obtain ⟨h1,h2⟩ := abs_le.mp (hd i)
    constructor <;> gcongr
  obtain ⟨h₁,h₂⟩ := level_bounds hc hk hn (by positivity) (by positivity) (by positivity)
    (by positivity) hm (edge_bounds hc ht hd)
  rw [mul_assoc (n:ℝ) _ _,mul_assoc c,← exp_add] at h₁ h₂
  rw [show (-r-r^2)/T + -r/T = (-2*r-r^2)/T by ring] at h₁
  rw [show r/T + r/T = 2*r/T by ring] at h₂
  exact ⟨by simpa only [mul_assoc] using h₁,by simpa only [mul_assoc] using h₂⟩

theorem log_bounds {k : ℕ} (hc : 0 < c) (ht : 0 < T)
    (hk : 2 ≤ k) (hn : k ≤ n) (hd : ∀ i, |d i| ≤ r) :
    T*log (n*c) + (-2*r-r^2) ≤ T*log ((network hc T d).gamma k) ∧
    T*log ((network hc T d).gamma k) ≤ T*log (n*c) + 2*r := by
  have hn' : 0 < n := by omega
  have he (v : ℝ) : T*log (n*c * exp (v/T)) = T*log (n*c) + v := by
    rw [Real.log_mul (by positivity) (by positivity),Real.log_exp,mul_add,mul_div_cancel₀ _ ht.ne']
  rw [← he,← he]
  obtain ⟨hl,hu⟩ := exponential_bounds hc ht hk hn hd
  exact ⟨mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hl) ht.le,
    mul_le_mul_of_nonneg_left (Real.log_le_log ((network hc T d).gamma_pos hk hn) hu) ht.le⟩

end Roots
end MaxwellNetwork
