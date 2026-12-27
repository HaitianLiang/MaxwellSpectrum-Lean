import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
/-! The variational comparison for arbitrary form domains.
Indices in this file count the dimension of the trial space, starting at one.
An injection L represents the domain as a subspace of the physical normed space.
There is no compactness requirement on L. -/
noncomputable section
open Filter
open scoped Topology

namespace BridgeSpectrum

abbrev Coeff (k : ℕ) := Fin k → ℝ

variable {D H K : Type*} [AddCommGroup D] [Module ℝ D]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup K] [NormedSpace ℝ K]

/-- All nonnegative upper Rayleigh bounds carried by a k-dimensional space. -/
def bounds (L : D →ₗ[ℝ] H) (E : D → ℝ) (k : ℕ) : Set ℝ :=
  {r | 0 ≤ r ∧ ∃ U : Coeff k →ₗ[ℝ] D, Function.Injective U ∧
                 ∀ x, E (U x) ≤ r * ‖L (U x)‖ ^ 2}

/-- The min--max level, used only together with existence of a trial. -/
def level (L : D →ₗ[ℝ] H) (E : D → ℝ) (k : ℕ) : ℝ := sInf (bounds L E k)

variable {L : D →ₗ[ℝ] H} {E : D → ℝ} {g : K → ℝ} {k : ℕ} {r : ℝ}

theorem level_le (h : r ∈ bounds L E k) : level L E k ≤ r :=
  csInf_le (show BddBelow (bounds L E k) from ⟨0,fun _ hx => hx.1⟩) h

theorem level_nonneg (h : (bounds L E k).Nonempty) : 0 ≤ level L E k :=
  le_csInf h fun _ hz => hz.1

/-- The local estimate and the two form comparisons of (2.2)--(2.4).
No eigenvectors, projectors or spectral limits occur as fields. -/
structure Comparison (L : D →ₗ[ℝ] H) (E : D → ℝ) (g : K → ℝ) (δ b : ℝ) where
  P : D →ₗ[ℝ] K
  I : K →ₗ[ℝ] D
  J : K →ₗᵢ[ℝ] H
  incl : Function.Injective L
  d0 : 0 ≤ δ
  b0 : 0 < b
  approx : ∀ f, ‖L f - J (P f)‖ ≤ δ * ‖L f‖ + Real.sqrt (b * E f)
  down : ∀ f, g (P f) ≤ (1 + δ) * E f
  recover : ∀ u, ‖L (I u) - J u‖ ≤ δ * ‖u‖
  up : ∀ u, E (I u) ≤ (1 + δ) * g u

def gain (d : ℝ) : ℝ := (1 + d) / (1 - d)^2
def retain (d : ℝ) : ℝ := (1 - 3*d)^2 / (1 + d)

theorem gain_pos {t : ℝ} (ht : 0 ≤ t) (hm : t < 1) : 0 < gain t := by
  have : 0 < 1 - t := by linarith
  unfold gain
  positivity

theorem gain_le_two {t : ℝ} (_ht : 0 ≤ t) (hm : t ≤ 1 / 8) : gain t ≤ 2 := by
  have h1 : 0 < 1 - t := by linarith
  unfold gain
  apply (div_le_iff₀ (by positivity : 0 < (1-t)^2)).mpr
  nlinarith [sq_nonneg t]

theorem retain_pos {t : ℝ} (ht : 0 ≤ t) (hm : t ≤ 1 / 8) : 0 < retain t := by
  have : 0 < 1 - 3*t := by linarith
  unfold retain
  positivity

theorem retain_le_one {t : ℝ} (ht : 0 ≤ t) (hm : t ≤ 1 / 8) : retain t ≤ 1 := by
  unfold retain
  apply (div_le_iff₀ (by positivity : 0 < 1+t)).mpr
  nlinarith [mul_nonneg ht (show 0 ≤ 1-3*t by linarith)]

namespace Comparison

variable {δ b t : ℝ} (C : Comparison L E g δ b)
include C

theorem recovery_norm (u : K) : (1 - δ) * ‖u‖ ≤ ‖L (C.I u)‖ := by
  have h := norm_sub_norm_le (C.J u) (L (C.I u))
  rw [C.J.norm_map, norm_sub_rev] at h
  linarith [C.recover u]

theorem inject_recovery (hd : δ < 1) : Function.Injective C.I := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro u hu
  have h := C.recovery_norm u
  rw [hu, map_zero, norm_zero] at h
  by_contra hne
  exact (not_lt_of_ge h) (mul_pos (sub_pos.mpr hd) (norm_pos_iff.mpr hne))

theorem trial_up (hd : δ < 1)
    (hr : r ∈ bounds (LinearMap.id (R := ℝ) (M := K)) g k) :
    gain δ * r ∈ bounds L E k := by
  obtain ⟨hr,U,hu,hU⟩ := hr
  have hg := gain_pos C.d0 hd
  refine ⟨mul_nonneg hg.le hr, C.I.comp U, (C.inject_recovery hd).comp hu, ?_⟩
  intro x
  change E (C.I (U x)) ≤ gain δ * r * ‖L (C.I (U x))‖^2
  have hs := sq_le_sq₀ (mul_nonneg (sub_nonneg.mpr hd.le) (norm_nonneg (U x)))
    (norm_nonneg (L (C.I (U x))))
  calc
    _ ≤ (1+δ) * g (U x) := C.up _
    _ ≤ (1+δ) * (r * ‖U x‖^2) :=
       mul_le_mul_of_nonneg_left (hU x) (by linarith [C.d0])
    _ = gain δ * r * ((1-δ)*‖U x‖)^2 := by
      have hn : 0 < 1-δ := sub_pos.mpr hd
      unfold gain
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hs.mpr (C.recovery_norm _)) (mul_nonneg hg.le hr)

theorem projection_norm {w : ℝ} (f : D) (hw : 0 ≤ w) (hE : E f ≤ r * ‖L f‖^2)
    (hsmall : b * r ≤ w^2) :
    (1 - δ - w) * ‖L f‖ ≤ ‖C.P f‖ := by
  have hs : Real.sqrt (b * E f) ≤ w * ‖L f‖ := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨mul_nonneg hw (norm_nonneg _), ?_⟩
    calc
      _ ≤ b * (r * ‖L f‖^2) := mul_le_mul_of_nonneg_left hE C.b0.le
      _ = b*r*‖L f‖^2 := by ring
      _ ≤ w^2 * ‖L f‖^2 := mul_le_mul_of_nonneg_right hsmall (sq_nonneg _)
      _ = _ := (mul_pow _ _ _).symm
  have h := norm_sub_norm_le (L f) (C.J (C.P f))
  rw [C.J.norm_map] at h
  linarith [C.approx f]

theorem trial_injective {w : ℝ} {U : Coeff k →ₗ[ℝ] D}
    (hu : Function.Injective U) (hU : ∀ x, E (U x) ≤ r * ‖L (U x)‖^2)
    (hw : 0 ≤ w) (hs : b*r ≤ w^2) (hpos : δ + w < 1) :
    Function.Injective (C.P.comp U) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  change C.P (U x) = 0 at hx
  have hl := C.projection_norm (U x) hw (hU x) hs
  rw [hx, norm_zero] at hl
  have he : L (U x) = 0 := by
    by_contra h
    exact (not_lt_of_ge hl) (mul_pos (by linarith) (norm_pos_iff.mpr h))
  apply hu
  apply C.incl
  simpa using he

theorem no_extra [FiniteDimensional ℝ K] (hd : δ < 1 / 2)
    (hr : r ∈ bounds L E k) (hs : r ≤ 1/(4*b)) : k ≤ Module.finrank ℝ K := by
  obtain ⟨_,U,hu,hU⟩ := hr
  have hb := C.b0
  have hsm : b*r ≤ (1/2:ℝ)^2 := by
    have hz := (le_div_iff₀ (by positivity : 0 < 4*b)).mp hs
    nlinarith
  have h := LinearMap.finrank_le_finrank_of_injective
    (C.trial_injective hu hU (by norm_num : (0:ℝ) ≤ 1/2) hsm (by linarith))
  simpa [Coeff] using h


theorem trial_down (hd : δ ≤ t) (ht : t ≤ 1/8) (hr : r ∈ bounds L E k)
    (hs : b*r ≤ (2*t)^2) :
    r / retain t ∈ bounds (LinearMap.id (R := ℝ) (M := K)) g k := by
  obtain ⟨hr,U,hu,hU⟩ := hr
  have ht0 := C.d0.trans hd
  have hh := retain_pos ht0 ht
  have hi := C.trial_injective hu hU (by positivity : 0 ≤ 2*t) hs (by linarith)
  have ht1 : 0 < 1-3*t := by linarith
  refine ⟨div_nonneg hr hh.le,C.P.comp U,hi,?_⟩
  intro x
  change g (C.P (U x)) ≤ r / retain t * ‖C.P (U x)‖^2
  have h : (1-3*t)*‖L (U x)‖ ≤ ‖C.P (U x)‖ := by
    refine le_trans ?_ (C.projection_norm _ (by positivity : 0 ≤ 2*t) (hU x) hs)
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  calc
    _ ≤ (1+δ) * E (U x) := C.down _
    _ ≤ (1+δ) * (r * ‖L (U x)‖^2) :=
      mul_le_mul_of_nonneg_left (hU x) (by linarith [C.d0])
    _ ≤ (1+t) * (r * ‖L (U x)‖^2) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = r / retain t * ((1-3*t)*‖L (U x)‖)^2 := by
      unfold retain
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h _)
                (div_nonneg hr hh.le)

theorem upper_level (hd : δ < 1)
    (hk : (bounds (LinearMap.id (R := ℝ) (M := K)) g k).Nonempty) :
    level L E k ≤ gain δ * level (LinearMap.id (R := ℝ) (M := K)) g k := by
  rw [mul_comm, ← div_le_iff₀ (gain_pos C.d0 hd)]
  apply le_csInf hk
  intro a ha
  rw [div_le_iff₀ (gain_pos C.d0 hd), mul_comm]
  exact level_le (C.trial_up hd ha)

theorem comparison (hd : δ ≤ t) (ht : t ≤ 1/8)
    (hk : (bounds (LinearMap.id (R := ℝ) (M := K)) g k).Nonempty)
    (hs : b * level (LinearMap.id (R := ℝ) (M := K)) g k ≤ t^2) :
    (bounds L E k).Nonempty ∧
    retain t * level (LinearMap.id (R := ℝ) (M := K)) g k ≤ level L E k ∧
    level L E k ≤ gain δ * level (LinearMap.id (R := ℝ) (M := K)) g k := by
  obtain ⟨a,ha⟩ := hk
  have hn : (bounds L E k).Nonempty := ⟨_,C.trial_up (by linarith) ha⟩
  have htn := C.d0.trans hd
  refine ⟨hn,le_csInf hn ?_,C.upper_level (by linarith) ⟨a,ha⟩⟩
  intro y hy
  by_cases he : y ≤ level (LinearMap.id (R := ℝ) (M := K)) g k
  · have hs' : b*y ≤ (2*t)^2 := by
      apply le_trans (mul_le_mul_of_nonneg_left he C.b0.le)
      nlinarith [sq_nonneg t]
    rw [mul_comm]
    exact (le_div_iff₀ (retain_pos htn ht)).mp (level_le (C.trial_down hd ht hy hs'))
  · exact (mul_le_of_le_one_left (level_nonneg ⟨a,ha⟩) (retain_le_one htn ht)).trans
          (le_of_not_ge he)

theorem full_trial {n : ℕ} (hd : δ ≤ 1/8)
    (ht : r ∈ bounds (LinearMap.id (R := ℝ) (M := K)) g n)
    (hs : b*r ≤ 1/64) :
    ∃ r' ∈ bounds L E n, r' < 1/(4*b) := by
  refine ⟨_, C.trial_up (by linarith) ht, ?_⟩
  have h := mul_le_mul_of_nonneg_right (gain_le_two C.d0 hd) ht.1
  have hb := C.b0
  apply (lt_div_iff₀ (by positivity : 0 < 4*b)).mpr
  have hz := mul_le_mul_of_nonneg_right h hb.le
  nlinarith

end Comparison

/-- The family may approach zero through any filter. The index may itself depend
on time, and no common scale for the positive levels is required. -/
theorem relative_limit {ι : Type*} {l : Filter ι}
    {A : ι → D →ₗ[ℝ] H} {Q : ι → D → ℝ} {G : ι → K → ℝ} {d b : ι → ℝ}
    {j : ι → ℕ}
    (C : ∀ᶠ z in l, Nonempty (Comparison (A z) (Q z) (G z) (d z) (b z)))
    (hk : ∀ᶠ z in l, (bounds (LinearMap.id (R := ℝ) (M := K)) (G z) (j z)).Nonempty)
    (hg : ∀ᶠ z in l, 0 < level (LinearMap.id (R := ℝ) (M := K)) (G z) (j z))
    (hd : Tendsto d l (𝓝 0))
    (hs : Tendsto (fun z => b z * level (LinearMap.id (R := ℝ) (M := K))
              (G z) (j z)) l (𝓝 0)) :
    Tendsto (fun z => level (A z) (Q z) (j z) /
      level (LinearMap.id (R := ℝ) (M := K)) (G z) (j z)) l (𝓝 1) := by
  let v := fun z => level (LinearMap.id (R := ℝ) (M := K)) (G z) (j z)
  let t := fun z => d z + Real.sqrt (b z * v z)
  have ht : Tendsto t l (𝓝 0) := by simpa [t,v] using hd.add hs.sqrt
  have hup : Tendsto (fun z => gain (d z)) l (𝓝 1) := by
    have cc : ContinuousAt gain 0 := by
      unfold gain
      fun_prop (disch := norm_num)
    simpa [gain,Function.comp_def] using cc.tendsto.comp hd
  have hlo : Tendsto (fun z => retain (t z)) l (𝓝 1) := by
    have cc : ContinuousAt retain 0 := by
      unfold retain
      fun_prop (disch := norm_num)
    simpa [retain,Function.comp_def] using cc.tendsto.comp ht
  have hb : ∀ᶠ z in l, retain (t z) ≤ level (A z) (Q z) (j z) / v z ∧
          level (A z) (Q z) (j z) / v z ≤ gain (d z) := by
    filter_upwards [C,hk,hg,ht.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/8))]
      with z hz hn hp hm
    obtain ⟨c⟩ := hz
    have hdt : d z ≤ t z := le_add_of_nonneg_right (Real.sqrt_nonneg _)
    have hs' : b z * v z ≤ t z ^ 2 := by
      have hzero := c.d0
      have hmul := mul_pos c.b0 hp
      have hsq := Real.sq_sqrt hmul.le
      change Real.sqrt (b z * v z) ^ 2 = b z * v z at hsq
      calc
        _ = Real.sqrt (b z * v z)^2 := hsq.symm
        _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_add_of_nonneg_left hzero) _
    obtain ⟨_,hl,hu⟩ := c.comparison hdt hm hn hs'
    exact ⟨(le_div_iff₀ hp).mpr hl, (div_le_iff₀ hp).mpr hu⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hup
    (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2)

end BridgeSpectrum
