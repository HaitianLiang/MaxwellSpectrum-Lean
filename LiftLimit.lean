import EndpointMoment

/-! Convergence at both orthogonal lifts and the moving fundamental sectors. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology
namespace BridgeSpectrum
namespace Vision
namespace Lift
open Pair.Rotating

variable {ι : Type*} {l : Filter ι} {T d : ι → ℝ} {a : ℝ}

theorem path_limit (ht : Tendsto T l (𝓝 0)) (hd : Tendsto d l (𝓝 a)) (β : ℝ → ℝ) (u : ℝ) :
    Tendsto (fun i => liftPath (T i) (d i) β u) l (𝓝 (a*u)) := by
  simpa only [liftPath,Real.sqrt_zero,zero_mul,add_zero] using
    (hd.mul_const u).add (ht.sqrt.mul_const (β u))

theorem feature_limit [l.IsCountablyGenerated] (ht : Tendsto T l (𝓝 0))
    (hd : Tendsto d l (𝓝 a)) {β : ℝ → ℝ} (hc : Continuous β)
    (f : ℝ → ℝ) (hf : Continuous f) (hb : ∀ x, |f x| ≤ 1) :
    Tendsto (fun i => ∫ u in unitTime, f (liftPath (T i) (d i) β u)) l
      (𝓝 (∫ u in unitTime, f (a*u))) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (Eventually.of_forall fun _ => (hf.comp (lift_continuous hc)).aestronglyMeasurable)
    (Eventually.of_forall fun _ => Eventually.of_forall fun _ => ?_)
    (continuous_const.integrableOn_Icc) (Eventually.of_forall fun u => ?_)
  · rw [Real.norm_eq_abs]; exact hb _
  · exact (hf.tendsto _).comp (path_limit ht hd β u)

theorem score_limit [l.IsCountablyGenerated] (ht : Tendsto T l (𝓝 0))
    (hd : Tendsto d l (𝓝 a)) (ha : a = π/2 ∨ a = -(π/2))
    {β : ℝ → ℝ} (hc : Continuous β) :
    Tendsto (fun i => score (liftPath (T i) (d i) β)) l (𝓝 Pair.prW) := by
  have h₁ := feature_limit ht hd hc (fun x => cos x^2) (by fun_prop)
    (fun x => by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (abs_cos_le_one _))
  have h₂ := feature_limit ht hd hc (fun x => sin x*cos x) (by fun_prop)
    (fun x => by rw [abs_mul]; exact mul_le_one₀ (abs_sin_le_one x) (abs_nonneg _) (abs_cos_le_one x))
  have h₃ := feature_limit ht hd hc (fun x => sin x^2) (by fun_prop)
    (fun x => by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (abs_sin_le_one _))
  have hh : Tendsto (fun i => (covariance (liftPath (T i) (d i) β)).det) l
      (𝓝 (covariance (fun u => a*u)).det) := (h₁.mul h₃).sub (h₂.pow 2)
  rw [branch_covariance (by rcases ha with rfl|rfl <;> linarith [pi_pos] : a ≠ 0)] at hh
  have he : (arc 0 a).det = Pair.prD := by
    rcases ha with rfl|rfl
    · exact (cut_det 0).1
    · exact (cut_det 0).2
  rw [he] at hh
  have := prD_pos
  exact tendsto_const_nhds.div (hh.sqrt.const_mul (2*π)) (by positivity)

def east (a : ℝ) : Set ℝ := target ⁻¹' sectorPlus a
def sector (a : ℝ) (b : Bool) := if b then east a else (east a)ᶜ

theorem east_iff {d x : ℝ} :
    x ∈ east d ↔ ∃ j : ℤ, d-π/2 < x - j*π ∧ x - j*π < π/2 := by
  simp [east,sectorPlus,target]

theorem sector_borel (d : ℝ) (b : Bool) : MeasurableSet (sector d b) := by
  have h : MeasurableSet (east d) := (sector_measurable d).preimage
    (show Measurable target by unfold target; fun_prop)
  cases b
  · exact h.compl
  · exact h

theorem sector_period (d x : ℝ) (b : Bool) : x+π ∈ sector d b ↔ x ∈ sector d b := by
  have he : x+π ∈ east d ↔ x ∈ east d := by
    rw [east_iff,east_iff]
    constructor
    · rintro ⟨j,h⟩
      refine ⟨j-1,?_⟩
      rwa [Int.cast_sub,Int.cast_one,show x-((j:ℝ)-1)*π = x+π-j*π by ring]
    · rintro ⟨j,h⟩
      refine ⟨j+1,?_⟩
      rwa [Int.cast_add,Int.cast_one,show x+π-((j:ℝ)+1)*π = x-j*π by ring]
  cases b
  · exact not_congr he
  · exact he

theorem enters {x : ι → ℝ} (hd : Tendsto d l (𝓝 (π/2))) (hx : Tendsto x l (𝓝 (π/4))) :
    ∀ᶠ i in l, x i ∈ east (d i) := by
  filter_upwards [((hd.sub_const (π/2)).eventually_lt hx (by linarith [pi_pos])),
    hx.eventually (gt_mem_nhds (by linarith [pi_pos] : π/4 < π/2))] with i hi hi'
  apply east_iff.mpr
  exact ⟨0, by simpa using And.intro hi hi'⟩

theorem avoids {d x : ℝ} (hd : -(π/8) < d-π/2) (h₀ : -(π/2) < x)
    (h₁ : x < -(π/8)) : x ∉ east d := by
  rw [east_iff]
  rintro ⟨j,hj,hj'⟩
  by_cases hp : 0 ≤ j
  · have hjj : (0:ℝ) ≤ j := by exact_mod_cast hp
    linarith [mul_nonneg hjj pi_pos.le]
  · have hjj : (j:ℝ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
    linarith [mul_le_mul_of_nonneg_right hjj pi_pos.le]

theorem leaves {x : ι → ℝ} (hd : Tendsto d l (𝓝 (π/2))) (hx : Tendsto x l (𝓝 (-(π/4)))) :
    ∀ᶠ i in l, x i ∉ east (d i) := by
  filter_upwards [(hd.sub_const (π/2)).eventually
    (lt_mem_nhds (by linarith [pi_pos] : -(π/8) < π/2-π/2)),
    hx.eventually (lt_mem_nhds (by linarith [pi_pos] : -(π/2) < -(π/4))),
    hx.eventually (gt_mem_nhds (by linarith [pi_pos] : -(π/4) < -(π/8)))] with i h a b
  exact avoids h a b

end Lift
end Vision
end BridgeSpectrum

