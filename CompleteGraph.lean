import Network
import Band
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Explicit complete-graph levels and their transfer into the ambient form.
The comparison inequalities still have to be verified for each heat kernel. -/
noncomputable section
open Filter
open scoped Topology
namespace BridgeSpectrum

abbrev Vertices (n : ℕ) := EuclideanSpace ℝ (Fin n)
variable {n k : ℕ} {c : ℝ}

/-- Equal vertex masses, with both parallel gates already summed into c. -/
def completeForm (n : ℕ) (c : ℝ) (x : Vertices n) : ℝ :=
  c * ((∑ i, ∑ j, (x i - x j)^2) / 2)

def total (n : ℕ) : Vertices n →ₗ[ℝ] ℝ where
  toFun x := ∑ i, x i
  map_add' := by intros; simp [Finset.sum_add_distrib]
  map_smul' := by intros; simp [Finset.mul_sum]

theorem complete_identity (x : Vertices n) (c : ℝ) :
    completeForm n c x = c * (n * ‖x‖^2 - (total n x)^2) := by
  unfold completeForm
  rw [MaxwellNetwork.complete_energy (fun i => x i)]
  simp [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs,total]

def pad (n k : ℕ) : Coeff k →ₗ[ℝ] Vertices n where
  toFun x := (WithLp.equiv 2 (Fin n → ℝ)).symm fun j =>
    if h : j.val < k then x ⟨j.val,h⟩ else 0
  map_add' := by
    intro x y
    apply PiLp.ext
    intro j
    change (if h : j.val < k then (x+y) ⟨j.val,h⟩ else 0) =
      (if h : j.val < k then x ⟨j.val,h⟩ else 0) +
      (if h : j.val < k then y ⟨j.val,h⟩ else 0)
    split <;> simp
  map_smul' := by
    intro a x
    apply PiLp.ext
    intro j
    change (if h : j.val < k then (a • x) ⟨j.val,h⟩ else 0) =
      a * (if h : j.val < k then x ⟨j.val,h⟩ else 0)
    split <;> simp

theorem pad_injective (h : k ≤ n) : Function.Injective (pad n k) := by
  intro x y he
  funext i
  have hp (a : Coeff k) : pad n k a (Fin.castLE h i) = a i := by
    change (if hh : i.val < k then a ⟨i.val,hh⟩ else 0) = a i
    rw [dif_pos i.isLt]
  rw [← hp x,← hp y,he]

theorem graph_trial (hc : 0 ≤ c) (hk : k ≤ n) :
    (n : ℝ)*c ∈ bounds LinearMap.id (completeForm n c) k := by
  refine ⟨by positivity,pad n k,pad_injective hk,?_⟩
  intro x
  rw [complete_identity,LinearMap.id_apply]
  nlinarith [mul_nonneg hc (sq_nonneg (total n (pad n k x)))]

theorem graph_level (hc : 0 ≤ c) (h2 : 2 ≤ k) (hk : k ≤ n) :
    level LinearMap.id (completeForm n c) k = n*c := by
  have ht := graph_trial hc hk
  refine le_antisymm (level_le ht) (le_csInf ⟨_,ht⟩ ?_)
  rintro r ⟨_,U,hu,hU⟩
  have hker : ¬ Function.Injective ((total n).comp U) := by
    intro hi
    have h := LinearMap.finrank_le_finrank_of_injective hi
    simp [Coeff] at h
    omega
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot'] at hker
  push_neg at hker
  obtain ⟨x,hx,hne⟩ := hker
  have hp := norm_pos_iff.mpr ((map_ne_zero_iff U hu).mpr hne)
  change total n (U x) = 0 at hx
  have hr := hU x
  rw [complete_identity,hx,LinearMap.id_apply] at hr
  apply le_of_mul_le_mul_right _ (by positivity : 0 < ‖U x‖^2)
  linarith

def line (n : ℕ) : Coeff 1 →ₗ[ℝ] Vertices n where
  toFun x := (WithLp.equiv 2 (Fin n → ℝ)).symm fun _ => x 0
  map_add' := by intro x y; rfl
  map_smul' := by intro a x; rfl

theorem graph_zero (hn : 0 < n) (c : ℝ) :
    (0:ℝ) ∈ bounds LinearMap.id (completeForm n c) 1 := by
  refine ⟨le_rfl,line n,?_,?_⟩
  · intro x y he
    have h : x 0 = y 0 := congrArg (fun z : Vertices n => z ⟨0,hn⟩) he
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    rw [hi,h]
  · intro x
    have hl (j : Fin n) : line n x j = x 0 := rfl
    simp [completeForm,hl]

def scale (α T : ℝ) : ℝ := α * T ^ (-(3:ℝ)/2) * Real.exp (-(1:ℝ)/(4*T))

theorem scale_pos {α T : ℝ} (ha : 0 < α) (ht : 0 < T) : 0 < scale α T := by
  unfold scale
  positivity

variable {D H : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {L : D →L[ℝ] H} {δ b : ℝ}

theorem graph_first (C : Comparison L.toLinearMap (energy L) (completeForm n c) δ b)
    (hn : 0 < n) (hd : δ < 1) : lowValue L 0 = 0 := by
  have h := C.trial_up hd (graph_zero hn c)
  rw [mul_zero] at h
  exact le_antisymm (level_le h) (level_nonneg ⟨_,h⟩)

theorem complete_band [CompleteSpace D] [CompleteSpace H]
    (C : Comparison L.toLinearMap (energy L) (completeForm n c) δ b)
    (hq : ∀ x, 0 ≤ energy L x) (hc : 0 < c) (hn : 2 ≤ n)
    (hd : δ ≤ 1/8) (hb : b*(n*c) ≤ 1/64) :
    ∃ B : Band L C.J n δ b (n*c),
      lowValue L 0 = 0 ∧
      (∀ i : Fin n, 0 < i.val → 0 < lowValue L i.val) ∧
      (∀ i : Fin n, WeakMode L (lowValue L i.val) (B.family.v i)) := by
  have hdim : Module.finrank ℝ (Vertices n) = n := by simp [Vertices]
  obtain ⟨B⟩ := low_band C hq hd hdim (graph_trial hc.le le_rfl) hb
  refine ⟨B,graph_first C (by omega) (by linarith),?_,B.family.eigen⟩
  intro i hi
  have hk : i.val+1 ≤ n := i.isLt
  have hl := graph_level hc.le (by omega : 2 ≤ i.val+1) hk
  have hz := C.comparison hd le_rfl ⟨_,graph_trial hc.le hk⟩ (by rw [hl]; linarith)
  have he := hz.2.1
  rw [hl] at he
  have hn' : 0 < n := by omega
  exact lt_of_lt_of_le (mul_pos (retain_pos (by norm_num) le_rfl) (by positivity)) he

/-- The relative estimate for a moving slow index, conditional on the local
form comparisons only. Time tends to zero from the right. -/
theorem symmetric_rate {α : ℝ} (ha : 0 < α)
    {A : ℝ → D →L[ℝ] H} {d b : ℝ → ℝ} {j : ℝ → ℕ}
    (hi : ∀ᶠ T in 𝓝[>] (0:ℝ), 1 ≤ j T ∧ j T < n)
    (C : ∀ᶠ T in 𝓝[>] (0:ℝ), Nonempty (Comparison (A T).toLinearMap
      (energy (A T)) (completeForm n (scale α T)) (d T) (b T)))
    (hd : Tendsto d (𝓝[>] (0:ℝ)) (𝓝 0))
    (hb : Tendsto (fun T => b T * (n * scale α T)) (𝓝[>] (0:ℝ)) (𝓝 0)) :
    Tendsto (fun T => lowValue (A T) (j T) / (n * scale α T)) (𝓝[>] (0:ℝ)) (𝓝 1) := by
  let l := 𝓝[>] (0:ℝ)
  let v := fun T => level LinearMap.id (completeForm n (scale α T)) (j T+1)
  have he : ∀ᶠ T in l, v T = n * scale α T := by
    filter_upwards [hi,self_mem_nhdsWithin] with T hj ht
    exact graph_level (scale_pos ha ht).le (by omega) hj.2
  have ht : ∀ᶠ T in l, (bounds LinearMap.id (completeForm n (scale α T)) (j T+1)).Nonempty := by
    filter_upwards [hi,self_mem_nhdsWithin] with T hj hT
    exact ⟨_,graph_trial (scale_pos ha hT).le hj.2⟩
  have hp : ∀ᶠ T in l, 0 < v T := by
    filter_upwards [hi,he,self_mem_nhdsWithin] with T hj h hT
    rw [h]
    exact mul_pos (by exact_mod_cast (by omega : 0 < n)) (scale_pos ha hT)
  have hsmall : Tendsto (fun T => b T * v T) l (𝓝 0) :=
    hb.congr' (he.mono fun T h => congrArg (b T * ·) h.symm)
  have hrel := relative_limit (j := fun T => j T+1) C ht hp hd hsmall
  apply hrel.congr'
  filter_upwards [he] with T h
  exact congrArg (lowValue (A T) (j T) / ·) h
end BridgeSpectrum
