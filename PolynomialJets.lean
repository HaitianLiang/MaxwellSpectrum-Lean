import PatchMoments

/-! Polynomial growth in the spatial coordinates, winding number and reciprocal determinant. -/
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

def Valid (t a : ℝ) (β : ℝ → ℝ) := Continuous β ∧ ∀ l, good (matrix t a l β)

def radius (t a : ℝ) (β : ℝ → ℝ) (n : ℤ) (z : Pose) :=
  (1+‖z‖)*(1+|(n:ℝ)|)*(cov t a β n z).det⁻¹

variable {t a : ℝ} {β : ℝ → ℝ} {n : ℤ} {z : Pose}

theorem Valid.det (h : Valid t a β) (n : ℤ) (z : Pose) : 0 < (cov t a β n z).det :=
  (h.2 _).2.2

theorem Valid.trace (h : Valid t a β) (n : ℤ) (z : Pose) :
    (cov t a β n z).a + (cov t a β n z).d = 1 := by
  have hc := h.1
  apply unit_trace (φ := angle t a (inc a n z) β)
  unfold angle; fun_prop

theorem Valid.top (h : Valid t a β) (n : ℤ) (z : Pose) : (cov t a β n z).det ≤ 1 :=
  det_le (h.2 _) (h.trace n z)

theorem Valid.one (h : Valid t a β) (n : ℤ) (z : Pose) : 1 ≤ (cov t a β n z).det⁻¹ :=
  (one_le_inv₀ (h.det n z)).mpr (h.top n z)

theorem radius_ge (h : Valid t a β) (n : ℤ) (z : Pose) :
    1 ≤ radius t a β n z ∧ 1+‖z‖ ≤ radius t a β n z ∧ |(n:ℝ)| ≤ radius t a β n z ∧
      (cov t a β n z).det⁻¹ ≤ radius t a β n z := by
  have ha : 1 ≤ 1+‖z‖ := by simp
  have hb : 1 ≤ 1+|(n:ℝ)| := by simp
  have hc := h.one n z
  have hd := one_le_mul_of_one_le_of_one_le ha hb
  have he := le_mul_of_one_le_right (zero_le_one.trans hd) hc
  exact ⟨hd.trans he,(le_mul_of_one_le_right (zero_le_one.trans ha) hb).trans he,
    (le_add_of_nonneg_left zero_le_one).trans
      ((le_mul_of_one_le_left (zero_le_one.trans hb) ha).trans he),
    le_mul_of_one_le_left (zero_le_one.trans hc) hd⟩

abbrev Family := (ℝ → ℝ) → ℤ → Pose → ℝ
def Poly (t a : ℝ) (f : Family) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ m : ℕ, ∀ β, Valid t a β → ∀ n z,
    Jet (f β n) z (C * radius t a β n z ^ m)

variable {f g : Family}

theorem Poly.bounded {C : ℝ} (hC : 0 ≤ C) (h : ∀ β, Valid t a β → ∀ n z, Jet (f β n) z C) :
    Poly t a f := by
  exact ⟨C,hC,0,fun β hβ n z => by simpa using h β hβ n z⟩

theorem Poly.const (t a c : ℝ) : Poly t a (fun _ _ _ => c) :=
  Poly.bounded (norm_nonneg c) fun _ _ _ z => Jet.const c z

theorem Poly.coord (t a : ℝ) (L : Pose →L[ℝ] ℝ) : Poly t a (fun _ _ z => L z) := by
  refine ⟨‖L‖,norm_nonneg _,1,fun β hβ n z => (Jet.lin L z).mono ?_⟩
  rw [pow_one]; exact mul_le_mul_of_nonneg_left (radius_ge hβ n z).2.1 (norm_nonneg _)

theorem Poly.idx (t a : ℝ) : Poly t a (fun _ n _ => (n:ℝ)) := by
  refine ⟨1,zero_le_one,1,fun β hβ n z => (Jet.const (n:ℝ) z).mono ?_⟩
  rw [pow_one,one_mul,Real.norm_eq_abs]; exact (radius_ge hβ n z).2.2.1

theorem Poly.add (hf : Poly t a f) (hg : Poly t a g) :
    Poly t a (fun β n z => f β n z + g β n z) := by
  obtain ⟨C,hC,m,h⟩ := hf
  obtain ⟨D,hD,k,j⟩ := hg
  refine ⟨C+D,by positivity,m+k,fun β hb n z => ((h β hb n z).add (j β hb n z)).mono ?_⟩
  rw [add_mul]
  have hr := (radius_ge hb n z).1
  exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (by omega)) hC)
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (by omega)) hD)

theorem Poly.neg (hf : Poly t a f) : Poly t a (fun β n z => - f β n z) := by
  obtain ⟨C,hC,m,h⟩ := hf
  exact ⟨C,hC,m,fun β hb n z => (h β hb n z).neg⟩

theorem Poly.mul (hf : Poly t a f) (hg : Poly t a g) :
    Poly t a (fun β n z => f β n z * g β n z) := by
  obtain ⟨C,hC,m,h⟩ := hf
  obtain ⟨D,hD,k,j⟩ := hg
  refine ⟨4*C*D,by positivity,m+k,fun β hb n z => ((h β hb n z).mul (j β hb n z)).mono ?_⟩
  rw [pow_add]; exact le_of_eq (by ring)

theorem Poly.sq (hf : Poly t a f) : Poly t a (fun β n z => f β n z ^ 2) := by
  simpa only [pow_two] using hf.mul hf

theorem Poly.inc (t a : ℝ) : Poly t a (fun _ => Regularity.inc a) := by
  exact ((Poly.coord t a θL).add (Poly.const t a a).neg).add ((Poly.idx t a).mul (Poly.const t a π))

theorem Poly.damped (hf : Poly t a f) (hg : Poly t a g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ m : ℕ, ∀ β, Valid t a β → ∀ n z,
      Jet (fun y => f β n y * exp (g β n y)) z (C * radius t a β n z ^ m * exp (g β n z)) := by
  obtain ⟨C,hC,m,h⟩ := hf
  obtain ⟨D,hD,k,j⟩ := hg
  refine ⟨4*C*(1+D)^2,by positivity,m+k*2,fun β hb n z =>
    ((h β hb n z).mul (j β hb n z).exp).mono ?_⟩
  let R := radius t a β n z
  have hr : 1 ≤ R := (radius_ge hb n z).1
  have hn := zero_le_one.trans hr
  have e : 1+D*R^k ≤ (1+D)*R^k := by
    rw [add_mul,one_mul]; exact add_le_add (one_le_pow₀ hr) le_rfl
  calc
    _ ≤ 4*(C*R^m)*(exp (g β n z)*((1+D)*R^k)^2) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) e _) (exp_pos _).le)
        (by change 0 ≤ 4*(C*R^m); positivity)
    _ = _ := by unfold R; rw [pow_add,pow_mul]; ring

theorem Poly.exp (hf : Poly t a f) (h : ∀ β, Valid t a β → ∀ n z, f β n z ≤ 0) :
    Poly t a (fun β n z => Real.exp (f β n z)) := by
  obtain ⟨C,hC,m,j⟩ := (Poly.const t a 1).damped hf
  refine ⟨C,hC,m,fun β hb n z => ?_⟩
  have e := j β hb n z
  simp only [one_mul] at e
  exact e.mono (mul_le_of_le_one_right (by
    have hr := zero_le_one.trans (radius_ge hb n z).1
    positivity) (Real.exp_le_one_iff.mpr (h β hb n z)))

end Regularity

end Sew

end Lift
end Vision
end BridgeSpectrum

