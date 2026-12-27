import MassFree

/-! Reading actual well averages from the orthogonal projection. The same normalization applies to all labels. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


variable (hn : 3 ≤ n) {T r : ℝ}

theorem boundary_sum {v : Fin n → Physical hn T} {a : Fin n → ℝ} {i : Fin n}
    (hv : ∀ j, boundaryData hn r i (a j) (v j)) (s : Finset (Fin n)) :
    boundaryData hn r i (∑ j ∈ s, a j) (∑ j ∈ s, v j) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty,sum_empty]
    exact (Lp.coeFn_zero _ _ _).mono fun _ hx _ => hx
  | @insert j s hj ih =>
    rw [sum_insert hj,sum_insert hj]
    filter_upwards [Lp.coeFn_add (v j) (∑ k ∈ s, v k),hv j,ih] with x hx ha hb
    intro hw
    rw [hx,Pi.add_apply,ha hw,hb hw]

theorem projection_boundary (ht : 0 < T) (hr : 0 < r) (hs : r ≤ 1/4)
    (a : Vertices n) (i j : Fin n) :
    boundaryData hn r i (a i / √((maxwellMeasure hn T).real (well r j)))
      (wellEmbedding hn ht hr hs a) := by
  haveI := maxwell_probability hn ht
  let m := (maxwellMeasure hn T).real (well r j)
  have h (k : Fin n) : boundaryData hn r i (if i=k then a k / √m else 0)
      (a k • unitWell hn ht r k) := by
    have hraw : ⇑(rawWell hn ht r k) =ᵐ[maxwellMeasure hn T] (well r k).indicator (fun _ => (1:ℝ)) :=
      indicatorConstLp_coeFn
    have he : (maxwellMeasure hn T).real (well r k) = m :=
      congrArg ENNReal.toReal (well_mass_eq hn ht r k j)
    unfold unitWell
    rw [norm_raw,he]
    filter_upwards [Lp.coeFn_smul (a k) ((√m)⁻¹ • rawWell hn ht r k),
      Lp.coeFn_smul (√m)⁻¹ (rawWell hn ht r k),hraw] with x h₁ h₂ h₃
    intro hw
    rw [h₁,Pi.smul_apply,h₂,Pi.smul_apply,h₃,smul_eq_mul,smul_eq_mul]
    by_cases hik : i=k
    · subst k
      rw [if_pos rfl,Set.indicator_of_mem hw,mul_one,div_eq_mul_inv]
    have hk : x ∉ well r k := fun hx => Set.disjoint_left.mp (disjoint_wells hs hik) hw hx
    rw [if_neg hik,Set.indicator_of_not_mem hk,mul_zero,mul_zero]
  have hh := boundary_sum hn (a := fun k => if i=k then a k / √m else 0)
    (v := fun k => a k • unitWell hn ht r k) h Finset.univ
  rw [sum_ite_eq _ i,if_pos (Finset.mem_univ i)] at hh
  exact hh

def discountedCost (T r : ℝ) (ht : 0 < T) (x : formDomain hn T) :=
  energy (inclusion hn T) x +
    discount T * (‖inclusion hn T x‖^2 - ‖scoreMap hn ht r x.val‖^2)

theorem discounted_eq (ht : 0 < T) (hr : 0 < r) (hs : r ≤ 1/4) (x : formDomain hn T) :
    discountedCost hn T r ht x = energy (inclusion hn T) x +
      discount T * ‖inclusion hn T x - wellEmbedding hn ht hr hs (scoreMap hn ht r x.val)‖^2 := by
  change _ = energy _ x + discount T *
    ‖valueMap hn T x.val - wellEmbedding hn ht hr hs (scoreMap hn ht r x.val)‖^2
  rw [residual_identity]
  rfl

theorem discounted_pair (hr : 0 < r) (hs : r ≤ 1/4) {u : ℝ} (hu : 1/4 < u) (i j : Fin n) :
    ∀ᶠ T : ℝ in 𝓝[>] 0, ∀ (ht : 0 < T) (x : formDomain hn T),
      exp (-u/T) * (scoreMap hn ht r x.val i - scoreMap hn ht r x.val j)^2 ≤
        discountedCost hn T r ht x := by
  by_cases h : i = j
  · subst j
    refine .of_forall fun T ht x => ?_
    rw [sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero,discounted_eq hn ht hr hs]
    exact add_nonneg (energy_positive hn T x) (mul_nonneg (exp_pos _).le (sq_nonneg _))
  filter_upwards [free_exponential hn hr hu h] with T hT
  intro ht x
  haveI := maxwell_probability hn ht
  let m := (maxwellMeasure hn T).real (well r i)
  have hm : 0 < m := ENNReal.toReal_pos (well_mass_pos hn ht hr i).ne' (measure_ne_top _ _)
  let a := scoreMap hn ht r x.val
  have h' := hT x _ _ _ (projection_boundary hn ht hr hs a i i) (projection_boundary hn ht hr hs a j i)
  rw [← sub_div,div_pow,Real.sq_sqrt hm.le] at h'
  rw [discounted_eq hn ht hr hs]
  exact (mul_le_mul_of_nonneg_left (le_div_self (sq_nonneg _) hm measureReal_le_one)
    (exp_pos _).le).trans h'

end Roots
end MaxwellNetwork
