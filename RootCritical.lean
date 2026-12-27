import RootPerturb

/-! The rank-one limiting matrix in the critical regime, and convergence of each variational level. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open BridgeSpectrum

def ratio (τ : Coord n) (i j : Fin n) := exp ((τ i - τ j)/2)
def ones (n : ℕ) : Fin n → Fin n → ℝ := fun _ _ => 1
def potential (τ : Coord n) (i : Fin n) := exp (-τ i/2)
def pole (τ : Coord n) (i : Fin n) := (∑ j, potential τ j)/potential τ i
def critical (τ : Coord n) (x : Vertices n) :=
  ∑ i, x i * (pole τ i*x i - ∑ j, x j)

theorem critical_eq (τ : Coord n) : critical τ = kernelForm (ratio τ) (ones n) := by
  funext x
  have h (i j : Fin n) : ratio τ i j = potential τ j / potential τ i := by
    rw [ratio,potential,potential,← exp_sub]
    congr 1
    ring
  apply sum_congr rfl
  intro i _
  simp only [h,ones,one_mul,← mul_sum,sum_sub_distrib,← sum_mul,← Finset.sum_div,pole]

theorem graph_form (T : ℝ) (d : Coord n) :
    (network one_pos T d).q = kernelForm (diagTerm T d) (off T d) := by
  funext x
  rw [network_matrix,one_mul]
  simp only [splitOp,coupling,kernelForm,mul_sum]

theorem form_finite {k : ℕ} (hk : k ≤ n) (a b : Fin n → Fin n → ℝ) :
    (bounds LinearMap.id (kernelForm a b) k).Nonempty := by
  have h := (network one_pos 1 (0 : Coord n)).trial hk
  rw [graph_form] at h
  obtain ⟨hr,U,hi,hu⟩ := h
  let e := coeffError a b (diagTerm 1 (0 : Coord n)) (off 1 0)
  have hp : 0 ≤ e := sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity
  refine ⟨_ + e,add_nonneg hr hp,U,hi,fun x => ?_⟩
  rw [add_mul]
  exact (perturb _ _ _ _ _).trans (add_le_add (hu x) le_rfl)

variable {d : ℝ → Coord n} {τ : Coord n}

theorem critical_coeff (hd : Tendsto (fun t : ℝ => t⁻¹ • d t) (𝓝[>] 0) (𝓝 τ))
    (i j : Fin n) :
    Tendsto (fun t => diagTerm t (d t) i j) (𝓝[>] 0) (𝓝 (ratio τ i j)) ∧
    Tendsto (fun t => off t (d t) i j) (𝓝[>] 0) (𝓝 1) := by
  have h₀ : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h (k : Fin n) : Tendsto (fun t => t⁻¹ * d t k) (𝓝[>] 0) (𝓝 (τ k)) :=
    (tendsto_pi_nhds.mp hd k)
  have ha := (h i).sub (h j)
  have hb := (h₀.mul (ha.pow 2)).div_const 4
  rw [zero_mul,zero_div] at hb
  have he := ((ha.div_const 2).sub hb).rexp
  have hf := hb.neg.rexp
  rw [sub_zero] at he
  rw [neg_zero,Real.exp_zero] at hf
  constructor
  · refine he.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hp : 0 < t := ht
    dsimp only [diagTerm]
    congr 1
    field_simp
    ring
  refine hf.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hp : 0 < t := ht
  dsimp only [off]
  congr 1
  field_simp
  ring

theorem critical_graph {k : ℕ} (hk : k ≤ n)
    (hd : Tendsto (fun t : ℝ => t⁻¹ • d t) (𝓝[>] 0) (𝓝 τ)) :
    Tendsto (fun t => (network one_pos t (d t)).gamma k) (𝓝[>] 0)
      (𝓝 (level LinearMap.id (critical τ) k)) := by
  rw [critical_eq,tendsto_iff_dist_tendsto_zero]
  simp only [Graph.gamma,graph_form,Real.dist_eq]
  apply squeeze_zero (fun _ => abs_nonneg _) (fun t =>
    perturb_level _ _ _ _ (form_finite hk _ _) (form_finite hk _ _))
  have h (i j) : Tendsto (fun t => |diagTerm t (d t) i j - ratio τ i j| +
      |off t (d t) i j - 1|) (𝓝[>] 0) (𝓝 0) := by
    obtain ⟨ha,hb⟩ := critical_coeff hd i j
    simpa using (ha.sub_const (ratio τ i j)).abs.add (hb.sub_const 1).abs
  simpa only [sum_const_zero,coeffError,ones] using
    tendsto_finset_sum univ (fun i _ => tendsto_finset_sum univ fun j _ => h i j)

theorem critical_ambient {D H : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {L : ℝ → D →L[ℝ] H}
    {b δ : ℝ → ℝ} {α : ℝ} (ha : 0 < α) {j : ℕ} (hj : 1 ≤ j) (hn : j < n)
    (hd : Tendsto (fun t : ℝ => t⁻¹ • d t) (𝓝[>] 0) (𝓝 τ))
    (C : ∀ᶠ t : ℝ in 𝓝[>] 0, Nonempty (Comparison (L t).toLinearMap (energy (L t))
      (scaled ha t (d t)).q (δ t) (b t)))
    (hδ : Tendsto δ (𝓝[>] 0) (𝓝 0))
    (hb : Tendsto (fun t => t*log (b t)) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun t => lowValue (L t) j / scale α t) (𝓝[>] 0)
      (𝓝 (level LinearMap.id (critical τ) (j+1))) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hd' : Tendsto d (𝓝[>] 0) (𝓝 0) := by
    have he := ht.smul hd
    rw [zero_smul] at he
    refine he.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t h
    exact smul_inv_smul₀ (show 0 < t from h).ne' _
  have hr := (moving_spectrum ha (by omega : 2 ≤ n) hd' (k := fun _ => j)
    (Eventually.of_forall fun _ => ⟨hj,hn⟩) C hδ hb).1
  have he := hr.mul (critical_graph (k := j+1) hn hd)
  rw [one_mul] at he
  refine he.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t h
  have h' : 0 < t := h
  have hx (x : Vertices n) : (scaled ha t (d t)).q x =
      scale α t * (network one_pos t (d t)).q x := by
    rw [scaled,dif_pos h',network_matrix,network_matrix,one_mul]
  have hg := scale_graph (scale_pos ha h') hx (show j+1 ≤ n from hn)
  have hp := (network one_pos t (d t)).gamma_pos (Nat.succ_le_succ hj) hn
  rw [hg]
  have hs := scale_pos ha h'
  field_simp
  ring

end Roots
end MaxwellNetwork
