import RootMultiplicity

/-! Finite-rank observation of a closed quadratic form. The observation can
have any bounded norm. No matching recovery operator or compact embedding is needed. -/
noncomputable section
open Filter Finset
open scoped Topology RealInnerProductSpace
namespace BridgeSpectrum
structure Observation {D H : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (L : D →L[ℝ] H) (K' : Type*)
    [NormedAddCommGroup K'] [NormedSpace ℝ K'] (b : ℝ) where
  P : D →L[ℝ] K'
  incl : Function.Injective L
  b0 : 0 < b
  fast : ∀ x, ‖L x‖^2 ≤ b*(‖P x‖^2 + energy L x)

namespace Observation
variable {D H K : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [NormedSpace ℝ K]


variable {L : D →L[ℝ] H} {b r s : ℝ} {W : Submodule ℝ D} {n k : ℕ}
theorem mass_control (C : Observation L K b) (_hc : ∀ x, 0 ≤ energy L x)
    (hs : b*r ≤ 1/4) (x : D) :
    ‖L x‖^2 ≤ 8*b*‖C.P x‖^2 + 8*b*(energy L x - r*‖L x‖^2) := by
  nlinarith only [C.fast x, mul_le_mul_of_nonneg_right hs (sq_nonneg ‖L x‖),
    sq_nonneg ‖L x‖, mul_nonneg C.b0.le (_hc x)]

def errorBound (b r u v p : ℝ) : ℝ :=
  (1+r) * (8*b*p^2 + 8*b*(2*(u-r)+2*(v-r))) + (2*(u-r)+2*(v-r))

theorem compact_estimate (C : Observation L K b)
    (hc : ∀ x, 0 ≤ energy L x)
    (hr : 0 ≤ r) (hs : b*r ≤ 1/4)
    (hmin : ∀ x ∈ W, r * ‖L x‖^2 ≤ energy L x)
    {x y : D} (hx : x ∈ W) (hy : y ∈ W) (nx : ‖L x‖ = 1) (ny : ‖L y‖ = 1) :
    dist x y ^ 2 ≤ errorBound b r (energy L x) (energy L y) (dist (C.P x) (C.P y)) := by
  have hdiff : energy L (x-y) - r * ‖L (x-y)‖^2 ≤
      2*(energy L x - r)+2*(energy L y - r) := by
    have h := hmin (x+y) (W.add_mem hx hy)
    unfold energy at *
    rw [map_add,norm_add_sq_real,norm_add_sq_real,nx,ny] at h
    rw [map_sub,norm_sub_sq_real,norm_sub_sq_real,nx,ny]
    linarith
  have hu := mass_control C hc hs (x-y)
  rw [map_sub C.P] at hu
  let a := 2*(energy L x-r)+2*(energy L y-r)
  have upl : ‖L (x-y)‖^2 ≤ 8*b*‖C.P x-C.P y‖^2 + 8*b*a :=
    hu.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hdiff
      (mul_nonneg (by norm_num) C.b0.le)))
  have hq := mul_le_mul_of_nonneg_left upl (by linarith : 0 ≤ 1+r)
  rw [dist_eq_norm,dist_eq_norm]
  unfold errorBound
  unfold a at hq
  unfold energy at *
  linarith

omit [InnerProductSpace ℝ D] [NormedSpace ℝ K] in
private theorem joint_cauchy {f : ℕ → D} {y : ℕ → K} {v : K}
    (b r : ℝ) {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 r))
    (hy : Tendsto y atTop (𝓝 v))
    (he : ∀ i j, dist (f i) (f j)^2 ≤ errorBound b r (u i) (u j) (dist (y i) (y j))) :
    CauchySeq f := by
  have h₁ : Tendsto (Prod.fst : ℕ × ℕ → ℕ) atTop atTop := by
    apply tendsto_atTop.2
    intro n
    exact (eventually_ge_atTop (n,n)).mono fun _ h => h.1
  have h₂ : Tendsto (Prod.snd : ℕ × ℕ → ℕ) atTop atTop := by
    apply tendsto_atTop.2
    intro n
    exact (eventually_ge_atTop (n,n)).mono fun _ h => h.2
  have h₃ := (hy.comp h₁).dist (hy.comp h₂)
  rw [dist_self] at h₃
  have hb : Tendsto (fun ij : ℕ × ℕ =>
      errorBound b r (u ij.1) (u ij.2) (dist (y ij.1) (y ij.2))) atTop (𝓝 0) := by
    let F : ℝ × ℝ × ℝ → ℝ := fun z => errorBound b r z.1 z.2.1 z.2.2
    have hf : Continuous F := by unfold F errorBound; fun_prop
    have ht := hf.continuousAt.tendsto.comp
      ((hu.comp h₁).prodMk_nhds ((hu.comp h₂).prodMk_nhds h₃))
    simpa [Function.comp_def,F,errorBound] using ht
  rw [cauchySeq_iff_tendsto_dist_atTop_0]
  have hh := hb.sqrt
  rw [Real.sqrt_zero] at hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
    (fun _ => dist_nonneg)
  intro p
  exact Real.le_sqrt_of_sq_le (he p.1 p.2)


/-- The minimizing sequence is compact *in form norm* below the threshold.
The only compactness applied is to balls of the finite anchor space K. -/
theorem attain [CompleteSpace D] [FiniteDimensional ℝ K]
    (C : Observation L K b)
    (hc : ∀ x, 0 ≤ energy L x)
    (hw : IsClosed (W : Set D))
    (hn : (shell L W).Nonempty) (hs : b * sInf (shell L W) ≤ 1/4) :
    ∃ x ∈ W, ‖L x‖ = 1 ∧ energy L x = sInf (shell L W) := by
  haveI : ProperSpace K := FiniteDimensional.proper ℝ K
  let r := sInf (shell L W)
  have hl : ∀ a ∈ shell L W, (0:ℝ) ≤ a := by
    rintro _ ⟨y,_,_,rfl⟩
    exact hc y
  have hr : 0 ≤ r := le_csInf hn hl
  obtain ⟨u,hu,ht,hm⟩ := exists_seq_tendsto_sInf hn ⟨0,fun _ h => hl _ h⟩
  change ∀ n, ∃ x ∈ W, ‖L x‖ = 1 ∧ energy L x = u n at hm
  choose f hf hnorm hq using hm
  let rad := ‖C.P‖ * Real.sqrt (u 0 + 1)
  have hb : ∀ n, C.P (f n) ∈ Metric.closedBall (0:K) rad := by
    intro n
    rw [Metric.mem_closedBall,dist_zero_right]
    apply (C.P.le_opNorm _).trans
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply Real.le_sqrt_of_sq_le
    have hh := hq n
    unfold energy at hh
    rw [hnorm] at hh
    linarith [hu (Nat.zero_le n)]
  obtain ⟨v,_,φ,hφ,hconv⟩ := (isCompact_closedBall (0:K) rad).tendsto_subseq hb
  have hj : CauchySeq (f ∘ φ) := by
    refine joint_cauchy b r (ht.comp hφ.tendsto_atTop) hconv ?_
    intro i j
    have hi := compact_estimate C hc hr hs
      (fun _ h => shell_bound (show Function.Injective L from C.incl) hc h)
      (hf (φ i)) (hf (φ j)) (hnorm _) (hnorm _)
    rw [hq,hq] at hi
    exact hi
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete hj
  refine ⟨x,hw.mem_of_tendsto hx (Eventually.of_forall fun i => hf (φ i)),?_,?_⟩
  · have hh := (L.continuous.continuousAt.tendsto.comp hx).norm
    exact tendsto_nhds_unique hh (by simp [Function.comp_def, hnorm])
  · have hcont : Continuous (energy L) := by unfold energy; fun_prop
    have hh := hcont.continuousAt.tendsto.comp hx
    exact tendsto_nhds_unique hh (by simpa [Function.comp_def,hq] using
      (ht.comp hφ.tendsto_atTop))


theorem within (C : Observation L K b) (hs : s ≤ 1/(4*b)) {x : D}
    (he : energy L x ≤ s*‖L x‖^2) (hz : C.P x = 0) : x = 0 := by
  have hb := C.b0
  have ha := C.fast x
  rw [hz,norm_zero] at ha
  have ht := (le_div_iff₀ (by positivity : 0 < 4*b)).mp hs
  apply C.incl
  rw [map_zero,← norm_eq_zero]
  nlinarith only [ha,mul_le_mul_of_nonneg_left he hb.le,
    mul_le_mul_of_nonneg_right ht (sq_nonneg ‖L x‖),sq_nonneg ‖L x‖]

theorem no_extra [FiniteDimensional ℝ K] (C : Observation L K b)
    (hr : r ∈ bounds L.toLinearMap (energy L) k) (hs : r ≤ 1/(4*b)) :
    k ≤ Module.finrank ℝ K := by
  obtain ⟨_,U,hu,hU⟩ := hr
  have h : Function.Injective (C.P.toLinearMap.comp U) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    exact hu ((C.within hs (hU x) hx).trans (map_zero U).symm)
  simpa [Coeff] using LinearMap.finrank_le_finrank_of_injective h

variable (F : Modes L s n)
include F in
theorem advance [CompleteSpace D] [FiniteDimensional ℝ K]
    (C : Observation L K b)
    (hc : ∀ x, 0 ≤ energy L x)
    (hs : b*s ≤ 1/4) (hk : n < k)
    (htrial : s ∈ bounds L.toLinearMap (energy L) k) :
    Nonempty (Modes L s (n+1)) := by
  let W := rest L F.v
  have hL : Function.Injective L := C.incl
  obtain ⟨y,hy,hy0,hys⟩ := trial_meets_rest F.v hk htrial
  have hne : (shell L W).Nonempty := ⟨_,shell_normalize hL hy hy0⟩
  let r := sInf (shell L W)
  have hm : ∀ z ∈ W, r*‖L z‖^2 ≤ energy L z := fun _ hz => shell_bound hL hc hz
  have hrs : r ≤ s := by
    have hpos : 0 < ‖L y‖ := norm_pos_iff.mpr ((map_ne_zero_iff L hL).mpr hy0)
    exact le_of_mul_le_mul_right ((hm y hy).trans hys) (by positivity : 0 < ‖L y‖^2)
  have hsmall := (mul_le_mul_of_nonneg_left hrs C.b0.le).trans hs
  obtain ⟨x,hx,hn,he⟩ := attain C hc (rest_closed L F.v) hne hsmall
  change energy L x = r at he
  have hr : 0 ≤ r := he ▸ hc x
  have hv := F.at_minimum hL hx hn he hr hm
  have hweak : WeakMode L r x :=
    extend_mode F.orth (fun i => ⟨_,F.eigen i⟩) hx
      (restricted_mode hm hx (by simp [he,hn]))
  refine ⟨⟨Fin.snoc (α := fun _ => D) F.v x,F.orth_extend hx hn,?_,?_,?_⟩⟩
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.snoc_last,Fin.val_last,hv]
      exact hweak
    · rw [Fin.snoc_castSucc]
      exact F.eigen j
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.val_last,hv]
      exact hrs
    · exact F.cap j
  · intro z hz i
    have hz' : z ∈ W := by
      intro j
      simpa using hz j.castSucc
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.val_last,hv]
      exact hm z hz'
    · exact F.tail z hz' j

theorem exclusion [FiniteDimensional ℝ K]
    (C : Observation L K b)
    (hs : s ≤ 1/(4*b)) (hdim : Module.finrank ℝ K = n)
    {x : D} (hx : x ∈ rest L F.v) (hn : x ≠ 0) :
    (1/(4*b))*‖L x‖^2 < energy L x := by
  by_contra! he
  have hL : Function.Injective L := C.incl
  have ht := shell_normalize hL hx hn
  obtain ⟨u,hu,hnorm,hq⟩ := ht
  have hpos : 0 < ‖L x‖ := norm_pos_iff.mpr ((map_ne_zero_iff L hL).mpr hn)
  have hupp := (div_le_iff₀ (by positivity : 0 < ‖L x‖^2)).mpr he
  have hb := C.b0
  have htrial := F.trial_extend hu hnorm (hq.le.trans hupp) (by positivity)
    (fun i => (F.cap i).trans hs)
  have h := C.no_extra htrial le_rfl
  rw [hdim] at h
  omega



theorem build_modes [CompleteSpace D] [FiniteDimensional ℝ K]
    (C : Observation L K b)
    (hc : ∀ x, 0 ≤ energy L x)
    (hs : b*s ≤ 1/4) (htrial : s ∈ bounds L.toLinearMap (energy L) k)
    (n : ℕ) (hn : n ≤ k) : Nonempty (Modes L s n) := by
  induction n with
  | zero =>
    exact ⟨⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,
            fun i => Fin.elim0 i,fun _ _ i => Fin.elim0 i⟩⟩
  | succ n ih =>
    obtain ⟨F⟩ := ih (by omega)
    exact advance F C hc hs hn htrial

end Observation
end BridgeSpectrum

