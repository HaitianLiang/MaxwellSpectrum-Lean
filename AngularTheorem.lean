import AngularLimit

/-! The full form-domain statement, including identification of constants.
On the orthogonal complement of constants and the gap eigenspace the
Rayleigh quotient lies strictly above the stated cutoff. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal RealInnerProductSpace
namespace MaxwellNetwork.Roots
open BridgeSpectrum
variable {n : ℕ}
namespace Angular
variable {d : ℕ}
open scoped Manifold ContDiff
variable {Q : Type*} [MetricSpace Q] [ChartedSpace (Coord d) Q] {ℓ T : ℝ}
variable {D H : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {L : D →L[ℝ] H}
  {K : ℝ} {A : Cover Q d n ℓ}

namespace Averaging
open Cover
variable (V : Averaging A L T K)

theorem kernel (hn : 2 ≤ n) (ht : 0 < T) (hu : T ≤ 1) (hk : 1 ≤ K) (x : D) :
    energy L x = 0 ↔ ∃ a : ℝ, x = a • V.one := by
  have hw : WeakMode L 0 V.one := fun y =>
    restricted_mode (L:=L) (W:=⊤) (r:=0) (fun t _ => by simpa using V.pos t)
      Submodule.mem_top (by simp [V.ground]) y Submodule.mem_top
  constructor
  · intro hx
    obtain ⟨C,_,hd⟩ := V.observe ht hu hk
    let k : Fin n := ⟨0,by omega⟩
    have const (y : D) (he : energy L y = 0) (i) : C.P y i = C.P y k := by
      have h := hd y i k
      rw [he,mul_zero] at h
      nlinarith [sq_nonneg (C.P y i-C.P y k)]
    have hz : C.P V.one k ≠ 0 := by
      intro h
      have he : C.P V.one = 0 := funext fun i => (const V.one V.ground i).trans h
      have hb := C.fast V.one
      rw [he,V.ground,V.unit,norm_zero] at hb
      norm_num at hb
    let a := C.P x k / C.P V.one k
    refine ⟨a,sub_eq_zero.mp (C.within (s:=0) ?_ ?_ ?_)⟩
    · have hb := C.b0
      exact div_nonneg zero_le_one (mul_nonneg (by norm_num) hb.le)
    · rw [Observation.drift _ _ hw,hx,zero_mul]
    ext i
    rw [map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,const x hx i,const V.one V.ground i]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ hz).symm
  · rintro ⟨a,rfl⟩
    rw [mode_energy (scale_mode hw a),zero_mul]

def FullBand (V : Averaging A L T K) (q : ℝ) : Prop :=
  IsolatedCluster L n q ∧
  (∀ x, energy L x = 0 ↔ ∃ a : ℝ, x = a • V.one) ∧
  ∀ x : D, x ≠ 0 → ⟪L V.one,L x⟫ = 0 →
    (∀ y, WeakMode L (lowValue L 1) y → ⟪L y,L x⟫ = 0) →
    q*‖L x‖^2 < energy L x

theorem full (hn : 2 ≤ n) (ht : 0 < T) (hu : T ≤ 1) (hk : 1 ≤ K) {q : ℝ}
    (hc : IsolatedCluster L n q) : V.FullBand q := by
  refine ⟨hc,V.kernel hn ht hu hk,?_⟩
  obtain ⟨h0,_,_,he,_,F,hh,_⟩ := hc
  intro x hx hz hp
  refine hh x (fun i => ?_) hx
  by_cases h : i.val = 0
  · obtain ⟨a,ha⟩ := (V.kernel hn ht hu hk (F.v i)).mp
      (by rw [mode_energy (F.eigen i),h,h0,zero_mul])
    rw [ha,map_smul,real_inner_smul_left,hz,mul_zero]
  have hv := F.eigen i
  rw [he i (Nat.pos_of_ne_zero h)] at hv
  exact hp _ hv
end Averaging

section
variable {E G : ℝ → Type*} [∀ t, NormedAddCommGroup (E t)] [∀ t, InnerProductSpace ℝ (E t)]
  [∀ t, CompleteSpace (E t)] [∀ t, NormedAddCommGroup (G t)] [∀ t, InnerProductSpace ℝ (G t)]
  [CompactSpace Q] [IsManifold 𝓘(ℝ,Coord d) ∞ Q]

/-- Theorem 3.1. The input is required only for sufficiently small times. -/
theorem angular_reduction (A : Cover Q d n ℓ) (L : ∀ t, E t →L[ℝ] G t)
    (hn : 2 ≤ n) (hl : 0 < ℓ) {k : ℝ → ℝ} (hk : SubexpLoss k)
    (hA : ∀ᶠ t in 𝓝[>] (0:ℝ), Nonempty (Averaging A (L t) t (k t))) :
    (∃ k' : ℝ → ℝ, SubexpLoss k' ∧ ∀ᶠ t in 𝓝[>] (0:ℝ),
      IsolatedCluster (L t) n (1/k' t) ∧
      ∀ V : Averaging A (L t) t (k t), V.FullBand (1/k' t)) ∧
    Tendsto (fun t => t*log (lowValue (L t) 1)) (𝓝[>] 0) (𝓝 (-(ℓ^2/2))) := by
  obtain ⟨hs,hb,hr⟩ := spectral_reduction A L hn hl hk hA
  refine ⟨⟨_,hs,?_⟩,hr⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos),
    hk.1,hb] with t ht hu hkt hbt
  exact ⟨hbt,fun V => V.full hn ht (le_of_lt hu) hkt hbt⟩
end
end Angular
end MaxwellNetwork.Roots
