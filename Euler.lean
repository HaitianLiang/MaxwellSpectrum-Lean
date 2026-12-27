import Doubling

/-! A norm-convergent definition of heat evolution by backward Euler steps.
Uniform comparison is proved for arbitrary late-time windows. -/
noncomputable section
open Filter
open scoped Topology
namespace BridgeSpectrum
def mesh (j : ℕ) : ℕ := 4*2^j
theorem mesh_pos (j : ℕ) : 0 < (mesh j : ℝ) := by unfold mesh; positivity
theorem step_pos {t : ℝ} (ht : 0 < t) (j : ℕ) : 0 < t/(mesh j : ℝ) :=
  div_pos ht (mesh_pos j)

namespace Form
variable {D H : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace D] [CompleteSpace H] (A : Form D H) {t : ℝ}

def euler (ht : 0 < t) (j : ℕ) : H →L[ℝ] H :=
  (A.R (step_pos ht j)) ^ mesh j

theorem mesh_estimate (ht : 0 < t) (j : ℕ) :
    dist (A.euler ht j) (A.euler ht (j+1)) ≤ 40*(1/2:ℝ)^j := by
  let s := t / (mesh (j+1) : ℝ)
  have hh : 0 < s := step_pos ht (j+1)
  have ht' : 0 < 2*s := by positivity
  have he : t/(mesh j:ℝ) = 2*s := by
    unfold s mesh
    push_cast
    rw [pow_succ]
    field_simp
    ring
  have hR : A.R (step_pos ht j) = A.R ht' := by congr 1
  rw [dist_eq_norm,euler,euler,hR]
  have hstep : mesh (j+1) = 8*2^j := by unfold mesh; rw [pow_succ]; ring
  have h := A.mesh_difference hh ht' (by positivity : 0 < 2^j)
  rw [← hstep] at h
  refine h.trans ?_
  rw [Nat.cast_pow,Nat.cast_ofNat,div_pow,one_pow,← mul_div_assoc,mul_one]

theorem euler_cauchy (ht : 0 < t) : CauchySeq (A.euler ht) :=
  cauchySeq_of_le_geometric (1/2) 40 (by norm_num) (A.mesh_estimate ht)

def heat (ht : 0 < t) : H →L[ℝ] H :=
  Classical.choose (cauchySeq_tendsto_of_complete (A.euler_cauchy ht))

theorem euler_tendsto (ht : 0 < t) : Tendsto (A.euler ht) atTop (𝓝 (A.heat ht)) :=
  Classical.choose_spec (cauchySeq_tendsto_of_complete (A.euler_cauchy ht))

theorem euler_error (ht : 0 < t) (j : ℕ) :
    ‖A.euler ht j - A.heat ht‖ ≤ 80*(1/2:ℝ)^j := by
  rw [← dist_eq_norm]
  apply (dist_le_of_le_geometric_of_tendsto (1/2) 40 (by norm_num)
    (A.mesh_estimate ht) (A.euler_tendsto ht) j).trans
  exact le_of_eq (by ring)

theorem heat_contract (ht : 0 < t) : ‖A.heat ht‖ ≤ 1 :=
  le_of_tendsto (A.euler_tendsto ht).norm
    (Eventually.of_forall fun _ => norm_power (A.norm_R _) _)

theorem heat_double (ht : 0 < t) :
    A.heat (show 0 < 2*t by positivity) = A.heat ht * A.heat ht := by
  have hc := (A.euler_tendsto (show 0 < 2*t by positivity)).comp (tendsto_add_atTop_nat 1)
  apply tendsto_nhds_unique hc
  apply ((A.euler_tendsto ht).mul (A.euler_tendsto ht)).congr'
  filter_upwards with j
  change A.euler ht j * A.euler ht j = A.euler _ (j+1)
  have hh : mesh (j+1) = mesh j + mesh j := by unfold mesh; rw [pow_succ]; ring
  have he : 2*t/(mesh (j+1):ℝ) = t/(mesh j:ℝ) := by
    rw [hh,Nat.cast_add]
    have h := mesh_pos j
    field_simp
    ring
  have hR : A.R (step_pos (show 0 < 2*t by positivity) (j+1)) =
      A.R (step_pos ht j) := by congr 1
  rw [euler,euler,hR,← pow_add,hh]
end Form

variable {D H K : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]
  [CompleteSpace D] [CompleteSpace H] [CompleteSpace K]
  {A : Form D H} {G : Form K H} {δ b t : ℝ}

theorem heat_error (C : Comparison A.L.toLinearMap A.q G.q δ b)
    (hJ : ∀ u, G.L u = C.J u) (ht : 0 < t) (j : ℕ) :
    ‖A.heat ht - G.heat ht‖ ≤
    160*(1/2:ℝ)^j + mesh j * boundR δ (b/(t/(mesh j:ℝ))) := by
  have hp := power_difference (A.norm_R (step_pos ht j)) (G.norm_R (step_pos ht j))
    (mesh j) 1 (Commute.one_right _)
  rw [mul_one,mul_one] at hp
  have hm : ‖A.euler ht j - G.euler ht j‖ ≤
      mesh j * boundR δ (b/(t/(mesh j:ℝ))) :=
    hp.trans (mul_le_mul_of_nonneg_left (norm_resolvent C hJ (step_pos ht j))
      (Nat.cast_nonneg _))
  have h1 := A.euler_error ht j
  rw [norm_sub_rev] at h1
  have h2 := G.euler_error ht j
  have h3 := norm_sub_le (A.heat ht - A.euler ht j) (G.heat ht - A.euler ht j)
  have h4 := norm_sub_le (G.heat ht - G.euler ht j) (A.euler ht j - G.euler ht j)
  rw [sub_sub_sub_cancel_right] at h3 h4
  rw [norm_sub_rev (G.heat ht) (G.euler ht j)] at h4
  linarith

theorem heat_limit {ι : Type*} {l : Filter ι}
    (F : ι → Form D H) (Q : ι → Form K H) (d a t : ι → ℝ)
    (ht : ∀ z, 0 < t z)
    (C : ∀ᶠ z in l, ∃ c : Comparison (F z).L.toLinearMap (F z).q (Q z).q (d z) (a z),
                          ∀ u, (Q z).L u = c.J u)
    (hd : Tendsto d l (𝓝 0)) (hb : Tendsto (fun z => a z / t z) l (𝓝 0)) :
    Tendsto (fun z => ‖(F z).heat (ht z) - (Q z).heat (ht z)‖) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1/2:ℝ)<1)).const_mul 160
  rw [mul_zero] at hp
  obtain ⟨j,hj⟩ := (hp.eventually (gt_mem_nhds (half_pos hε))).exists
  change 160*(1/2:ℝ)^j < ε/2 at hj
  have hu : Tendsto (fun z => mesh j * boundR (d z) (a z/(t z/(mesh j:ℝ)))) l (𝓝 0) := by
    have hh := continuous_boundR.continuousAt.tendsto.comp
      (hd.prodMk_nhds (hb.mul_const (mesh j : ℝ)))
    have hconv : Tendsto (fun z => boundR (d z) (a z / t z * mesh j)) l (𝓝 0) := by
      simpa [Function.comp_def,boundR_zero] using hh
    convert hconv.const_mul (mesh j:ℝ) using 1
    · funext z
      rw [div_div_eq_mul_div,div_mul_eq_mul_div]
    · simp
  filter_upwards [C,hu.eventually (gt_mem_nhds (half_pos hε))] with z hz hz'
  obtain ⟨c,hc⟩ := hz
  rw [Real.dist_eq,sub_zero,abs_norm]
  exact (heat_error c hc (ht z) j).trans_lt (by linarith)

end BridgeSpectrum
