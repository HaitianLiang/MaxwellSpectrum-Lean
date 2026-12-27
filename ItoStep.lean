import ItoRows

/-! Left endpoint dyadic sums, their deterministic coefficients and mesh control. -/
noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal
namespace BridgeSpectrum
namespace Vision
namespace Lift
namespace Sew
namespace SpatialIto

def sums : ℕ → (ℝ → ℝ) → ℝ → ℝ → (ℝ → ℝ) → ℝ
  | 0, f, a, b, w => f a * (w b - w a)
  | n+1, f, a, b, w => sums n f a ((a+b)/2) w + sums n f ((a+b)/2) b w

def left (n : ℕ) (f w : ℝ → ℝ) := sums n f 0 1 w

def coeff (n : ℕ) (f : ℝ → ℝ) (s : ℝ) := left n f (atom s)

theorem sums_row (n : ℕ) (f : ℝ → ℝ) {a b : ℝ} (ha : a ∈ unitTime) (hb : b ∈ unitTime) :
    IsRow (sums n f a b) := by
  induction n generalizing a b with
  | zero => simp only [show sums 0 f a b = (fun w => f a * (w b - w a)) from rfl]
            exact ((row_eval hb).sub (row_eval ha)).smul _
  | succ n ih =>
    have hm : (a+b)/2 ∈ unitTime := by
      obtain ⟨h,k⟩ := ha
      obtain ⟨g,l⟩ := hb
      constructor <;> linarith
    exact (ih ha hm).add (ih hm hb)

theorem left_row (n : ℕ) (f : ℝ → ℝ) : IsRow (left n f) :=
  sums_row n f (by constructor <;> norm_num) (by constructor <;> norm_num)

theorem left_linear (n : ℕ) (f g w : ℝ → ℝ) (u v : ℝ) :
    left n (fun s => u*f s + v*g s) w = u*left n f w + v*left n g w := by
  suffices ∀ a b, sums n (fun s => u*f s + v*g s) a b w =
      u*sums n f a b w + v*sums n g a b w from this 0 1
  induction n with
  | zero => intro a b; simp only [sums]; ring
  | succ n ih => intro a b; simp only [sums,ih]; ring

theorem left_meas {Z : Type*} [MeasurableSpace Z] (n : ℕ) {f w : Z → ℝ → ℝ}
    (hf : ∀ s, Measurable fun z => f z s) (hw : ∀ s, Measurable fun z => w z s) :
    Measurable (fun z => left n (f z) (w z)) := by
  suffices ∀ a b, Measurable (fun z => sums n (f z) a b (w z)) from this 0 1
  induction n with
  | zero => exact fun a b => (hf a).mul ((hw b).sub (hw a))
  | succ n ih => exact fun a b => (ih a _).add (ih _ b)

theorem off (n : ℕ) (f : ℝ → ℝ) {a b s : ℝ} (hab : a ≤ b) (hs : s ≤ a ∨ b < s) :
    sums n f a b (atom s) = 0 := by
  induction n generalizing a b with
  | zero =>
    rcases hs with h|h
    · simp [sums,atom,h,h.trans hab]
    · simp [sums,atom,not_le.mpr h,not_le.mpr (hab.trans_lt h)]
  | succ n ih =>
    rw [sums,ih (by linarith) (by rcases hs with h|h <;> [left;right] <;> linarith),
      ih (by linarith) (by rcases hs with h|h <;> [left;right] <;> linarith),add_zero]

theorem active (n : ℕ) (f : ℝ → ℝ) {a b s : ℝ} (ha : a < s) (hb : s ≤ b) :
    ∃ x ∈ Icc a b, |x-s| ≤ (b-a) * (1/2:ℝ)^n ∧ sums n f a b (atom s) = f x := by
  induction n generalizing a b with
  | zero =>
    exact ⟨a,⟨le_rfl,ha.le.trans hb⟩,by rw [pow_zero,mul_one,abs_of_neg (sub_neg.mpr ha)]; linarith,
      by simp [sums,atom,hb,not_le.mpr ha]⟩
  | succ n ih =>
    rw [sums,pow_succ]
    by_cases hm : s ≤ (a+b)/2
    · obtain ⟨x,⟨h,k⟩,hx,he⟩ := ih ha hm
      rw [off n f (by linarith : (a+b)/2 ≤ b) (.inl hm),add_zero]
      exact ⟨x,⟨h,by linarith⟩,hx.trans_eq (by ring),he⟩
    · obtain ⟨x,⟨h,k⟩,hx,he⟩ := ih (lt_of_not_ge hm) hb
      rw [off n f (by linarith : a ≤ (a+b)/2) (.inr (lt_of_not_ge hm)),zero_add]
      exact ⟨x,⟨by linarith,k⟩,hx.trans_eq (by ring),he⟩

theorem coeff_bound {C : ℝ} {f : ℝ → ℝ} (hf : ∀ s, |f s| ≤ C) (n : ℕ) (s : ℝ) :
    |coeff n f s| ≤ C := by
  by_cases h : s ≤ 0 ∨ 1 < s
  · rw [coeff,left,off n f zero_le_one h,abs_zero]
    exact (abs_nonneg _).trans (hf 0)
  push_neg at h
  obtain ⟨x,_,_,e⟩ := active n f h.1 h.2
  rw [coeff,left,e]
  exact hf x

theorem coeff_limit {f : ℝ → ℝ} (hf : Continuous f) {s : ℝ} (hs : s ∈ Ioc (0:ℝ) 1) :
    Tendsto (fun n => coeff n f s) atTop (𝓝 (f s)) := by
  choose x _ hx he using fun n => active n f hs.1 hs.2
  have ht : Tendsto x atTop (𝓝 s) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simp only [Real.dist_eq]
    apply squeeze_zero (fun n => abs_nonneg _) (fun n => hx n)
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
  simp only [coeff,left,he]
  exact (hf.tendsto s).comp ht

end SpatialIto
end Sew
end Lift
end Vision
end BridgeSpectrum
