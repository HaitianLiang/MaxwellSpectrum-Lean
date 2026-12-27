import Cluster
/-! Construction of the continuous spectral slice from a gapped graph slice.
The ambient cutoff at 1/t is derived, not supplied. -/
noncomputable section
open Filter
open scoped Topology RealInnerProductSpace
namespace BridgeSpectrum

variable {D H K : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]
  {L : D →L[ℝ] H} {G : Form K H} {n : ℕ} {t a c δ b w : ℝ}

theorem graph_cut_trial (S : Slice G n t a c) (ht : 0 < t) (ha : 0 ≤ a)
    (hJ : ∀ u, ‖G.L u‖ = ‖u‖) :
    a/t ∈ bounds LinearMap.id G.q n := by
  refine ⟨div_nonneg ha ht.le,combine S.v,?_,?_⟩
  · intro x y he
    exact funext fun i => by rw [← combine_coeff S.orth x i,← combine_coeff S.orth y i,he]
  intro y
  have he : G.q (combine S.v y) = ∑ i, S.r i * (y i)^2 := by
    unfold Form.q
    conv_lhs => lhs; change G.B (∑ i, y i • S.v i)
    rw [map_sum,ContinuousLinearMap.sum_apply]
    exact Finset.sum_congr rfl fun i _ => by
      rw [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,S.eigen i,
         combine_coeff S.orth y i]
      ring
  rw [he,LinearMap.id_apply,← hJ,combine_mass S.orth,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
    ((le_div_iff₀ ht).mpr (by rw [mul_comm]; exact S.low i)) (sq_nonneg _)

theorem graph_cut_barrier (S : Slice G n t a c) (ht : 0 < t)
    (hJ : ∀ u, ‖G.L u‖ = ‖u‖) {r : ℝ}
    (hr : r ∈ bounds LinearMap.id G.q (n+1)) :
    c ≤ t*r := by
  obtain ⟨_,U,hu,hU⟩ := hr
  let B : Coeff (n+1) →ₗ[ℝ] Coeff n :=
    { toFun := fun x i => ⟪G.L (S.v i),G.L (U x)⟫
      map_add' := by intros; ext i; simp [inner_add_right]
      map_smul' := by intros; ext i; simp [real_inner_smul_right] }
  have hn : ¬ Function.Injective B := by
    intro hi
    have h := LinearMap.finrank_le_finrank_of_injective hi
    simp [Coeff] at h
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot'] at hn
  push_neg at hn
  obtain ⟨x,hx,hx0⟩ := hn
  have he := S.high (U x) (fun i => congrFun hx i)
  rw [hJ] at he
  have hp := norm_pos_iff.mpr ((map_ne_zero_iff U hu).mpr hx0)
  apply le_of_mul_le_mul_right _ (pow_pos hp 2)
  rw [mul_assoc]
  exact he.trans (mul_le_mul_of_nonneg_left (hU x) ht.le)

theorem ambient_cut [CompleteSpace D] [FiniteDimensional ℝ K]
    (C : Comparison L.toLinearMap (energy L) G.q δ b)
    (hL : ∀ x, 0 ≤ energy L x) (hJ : ∀ u, G.L u = C.J u)
    (S : Slice G n t a c) (ht : 0 < t) (ha : 0 ≤ a) (ha' : a < 1)
    (hd : δ ≤ w) (hw : w ≤ 1/8) (hb : b/t ≤ w^2)
    (hg : gain δ*a ≤ (1+a)/2) (hr : 1/retain w < c) :
    Nonempty (Slice (Form.graphNorm L hL) n t ((1+a)/2) 1) := by
  have hnorm (u : K) : ‖G.L u‖ = ‖u‖ := by rw [hJ,C.J.norm_map]
  have htrial := C.trial_up (by linarith) (graph_cut_trial S ht ha hnorm)
  let s := gain δ*(a/t)
  have hn : 0 ≤ s := htrial.1
  have hs : t*s ≤ (1+a)/2 := by
    have he : t*s = gain δ*a := by unfold s; field_simp
    rw [he]; exact hg
  have hst : s ≤ 1/t := (le_div_iff₀ ht).mpr (by linarith)
  have hsm : b*s ≤ 1/4 := by
    refine (mul_le_mul_of_nonneg_left hst C.b0.le).trans ?_
    rw [← mul_div_assoc,mul_one]
    have h0 := C.d0.trans hd
    nlinarith [mul_le_mul_of_nonneg_left hw h0]
  obtain ⟨F⟩ := build_modes C hL (by linarith) hsm htrial n le_rfl
  change Modes L s n at F
  refine ⟨⟨F.v,fun i => lowValue L i.val,F.orth,?_,?_,?_,?_⟩⟩
  · intro i
    have hh := mode_energy (F.eigen i)
    rw [F.normalized,mul_one] at hh
    exact (hL _).trans hh.le
  · intro i y
    change ⟪F.v i,y⟫ - ⟪L (F.v i),L y⟫ = lowValue L i.val * ⟪L (F.v i),L y⟫
    rw [F.eigen i]
    ring
  · intro i
    exact (mul_le_mul_of_nonneg_left (F.cap i) ht.le).trans hs
  · intro y hy
    rw [Form.graphNorm_q]
    change 1*‖L y‖^2 ≤ t*energy L y
    by_contra! hbad
    have hne : y ≠ 0 := by
      intro h
      simp [h,energy] at hbad
    have hin : Function.Injective L := C.incl
    have hpos : 0 < ‖L y‖ := norm_pos_iff.mpr ((map_ne_zero_iff L hin).mpr hne)
    obtain ⟨x,hx,hx1,hxe⟩ := shell_normalize hin (show y ∈ rest L F.v from hy) hne
    have hq : energy L x ≤ 1/t := by
      rw [hxe,div_le_div_iff₀ (by positivity) ht]
      linarith
    have hz := F.trial_extend hx hx1 hq (by positivity) (fun i => (F.cap i).trans hst)
    have hz' := C.trial_down hd hw hz (by rw [← mul_div_assoc,mul_one]; nlinarith [sq_nonneg w])
    have hh := graph_cut_barrier S ht hnorm hz'
    have hmul : t * (1/t / retain w) = 1/retain w := by
      rw [← mul_div_assoc,mul_one_div_cancel ht.ne']
    rw [hmul] at hh
    exact (not_le_of_gt hr) hh

variable [CompleteSpace D] [CompleteSpace H] [FiniteDimensional ℝ K]

theorem separated_cutoff (C : Comparison L.toLinearMap (energy L) G.q δ b)
    (hL : ∀ x, 0 ≤ energy L x) (hJ : ∀ u, G.L u = C.J u)
    (S : Slice G n t a c) (ht : 0 < t) (ha : 0 ≤ a) (ha' : a < 1)
    (hc : 1 < c)
    (hd : δ ≤ w) (hw : w ≤ 1/8) (hb : b/t ≤ w^2)
    (hg : gain δ*a ≤ (1+a)/2) (hr : 1/retain w < c) :
    ∃ U : Slice (Form.graphNorm L hL) n t ((1+a)/2) 1,
      ‖U.proj-S.proj‖ ≤ (n * (4/(1-(1+a)/2)) + n * (4/(1-a))) * boundR δ (b/t) := by
  obtain ⟨U⟩ := ambient_cut C hL hJ S ht ha ha' hd hw hb hg hr
  have hC : ∃ c' : Comparison (Form.graphNorm L hL).L.toLinearMap
      (Form.graphNorm L hL).q G.q δ b, ∀ u, G.L u = c'.J u := by
    rw [Form.graphNorm_q]
    exact ⟨C,hJ⟩
  obtain ⟨c', hmatch⟩ := hC
  refine ⟨U, (U.cluster_estimate S ht (by linarith) ha' le_rfl hc.le).trans ?_⟩
  have hp : 0 < 1-(1+a)/2 := by linarith
  have hq : 0 < 1-a := by linarith
  have hnon : 0 ≤ (n:ℝ) * (4/(1-(1+a)/2)) + n * (4/(1-a)) := by positivity
  exact mul_le_mul_of_nonneg_left (norm_resolvent c' hmatch ht) hnon

end BridgeSpectrum
