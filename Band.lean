import Projection

/-! Quantitative low-band theorem, including exhaustion of weak eigenvectors.
The hypothesis on the graph is an upper Rayleigh bound on its whole dimension.
-/
open Filter
open scoped Topology RealInnerProductSpace
noncomputable section
namespace BridgeSpectrum
variable {D H K : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]
  {L : D →L[ℝ] H} {n : ℕ} {s δ b r : ℝ} {g : K → ℝ}

namespace Modes
variable (F : Modes L s n)

theorem complement_mode {x : D} (h : WeakMode L r x) :
    WeakMode L r (x - combine F.v (F.coeff (L x))) := by
  have he (i : Fin n) (y : D) :
      ⟪F.coeff (L x) i • F.v i,y⟫ =
        (1+r)*⟪L (F.coeff (L x) i • F.v i),L y⟫ := by
    have hxi := h (F.v i)
    rw [real_inner_comm,real_inner_comm (L (F.v i)) (L x),F.eigen i x] at hxi
    rw [map_smul, real_inner_smul_left, real_inner_smul_left,F.eigen i]
    change ⟪L (F.v i),L x⟫ * _ = _ * (⟪L (F.v i),L x⟫ * _)
    linarith only [congrArg (fun a : ℝ => a * ⟪L (F.v i),L y⟫) hxi]
  intro y
  let a := F.coeff (L x)
  change ⟪x-∑ i, a i • F.v i,y⟫ = (1+r)*⟪L (x-∑ i, a i • F.v i),L y⟫
  rw [map_sub,map_sum,inner_sub_left,inner_sub_left,sum_inner,sum_inner,h y,
      mul_sub,Finset.mul_sum]
  exact congrArg (_ - ·) (Finset.sum_congr rfl fun i _ => he i y)

theorem in_rest (x : D) : x - combine F.v (F.coeff (L x)) ∈ rest L F.v := by
  intro i
  rw [map_sub,inner_sub_right,combine_coeff F.orth]
  exact sub_self _

theorem exhaustion {q : ℝ}
    (hhigh : ∀ x ∈ rest L F.v, x ≠ 0 → q * ‖L x‖^2 < energy L x)
    {x : D} (he : WeakMode L r x) (hr : r ≤ q) :
    F.proj (L x) = L x := by
  have hy := F.complement_mode he
  have hz : x - combine F.v (F.coeff (L x)) = 0 := by
    by_contra hn
    have ht := hhigh _ (F.in_rest x) hn
    rw [mode_energy hy] at ht
    exact (not_le_of_gt ht) (mul_le_mul_of_nonneg_right hr (sq_nonneg _))
  rw [F.proj_eq]
  exact congrArg L (sub_eq_zero.mp hz).symm

theorem occupied (i : Fin n) :
    0 < ‖L (F.v i)‖ ∧ WeakMode L (lowValue L i.val) (F.v i) := by
  refine ⟨?_,F.eigen i⟩
  nlinarith [F.normalized i,norm_nonneg (L (F.v i))]

end Modes

variable [CompleteSpace D] [CompleteSpace H] [FiniteDimensional ℝ K]

/-- A certificate obtained by the construction below. The weak equation tests
against the full domain. The last two properties control all orthogonal
directions and the ambient operator norm of the difference of projections. -/
structure Band (L : D →L[ℝ] H) (J : K →ₗᵢ[ℝ] H) (n : ℕ) (δ b R : ℝ) where
  family : Modes L (gain δ*R) n
  below : gain δ*R < 1/(4*b)
  whole : ∀ x ∈ rest L family.v, x ≠ 0 → (1/(4*b))*‖L x‖^2 < energy L x
  captures : ∀ {r : ℝ} {x : D}, WeakMode L r x → r ≤ 1/(4*b) → family.proj (L x) = L x
  estimate : ‖family.proj - sector J‖ ≤ 3*(δ + Real.sqrt (b*(gain δ*R)))

theorem low_band (C : Comparison L.toLinearMap (energy L) g δ b)
    (hc : ∀ x, 0 ≤ energy L x) (hd : δ ≤ 1/8)
    (hdim : Module.finrank ℝ K = n)
    (ht : r ∈ bounds (LinearMap.id (R := ℝ) (M := K)) g n)
    (hs : b*r ≤ 1/64) : Nonempty (Band L C.J n δ b r) := by
  have htrial := C.trial_up (by linarith) ht
  have hb := C.b0
  have h : b * (gain δ*r) ≤ 1/32 := by
    have hy := mul_le_mul_of_nonneg_right (gain_le_two C.d0 hd) ht.1
    have hx := mul_le_mul_of_nonneg_left hy hb.le
    linarith
  have hlow : gain δ * r < 1/(4*b) := by
    apply (lt_div_iff₀ (by positivity : 0 < 4*b)).mpr
    linarith
  have hnorm : δ + Real.sqrt (b*(gain δ*r)) ≤ 1/2 := by
    have hf : Real.sqrt (b*(gain δ*r)) ≤ 1/4 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
    linarith
  obtain ⟨F⟩ := build_modes C hc hd (by linarith : b*(gain δ*r) ≤ 1/4) htrial n le_rfl
  have hhigh : ∀ x ∈ rest L F.v, x ≠ 0 → (1/(4*b))*‖L x‖^2 < energy L x :=
    fun _ hx hx0 => F.exclusion C hd hlow.le hdim hx hx0
  exact ⟨⟨F,hlow,hhigh,fun he hq => F.exhaustion hhigh he hq,
    F.projection_bound C htrial.1 hdim hnorm⟩⟩

omit [CompleteSpace D] in
theorem band_limit {ι : Type*} {l : Filter ι}
    {A : ι → D →L[ℝ] H} {J : ι → K →ₗᵢ[ℝ] H} {d b R : ι → ℝ}
    (B : ∀ z, Band (A z) (J z) n (d z) (b z) (R z))
    (hd : Tendsto d l (𝓝 0))
    (hs : Tendsto (fun z => b z * R z) l (𝓝 0)) :
    Tendsto (fun z => ‖(B z).family.proj - sector (J z)‖) l (𝓝 0) := by
  have hg : Tendsto (fun z => gain (d z)) l (𝓝 1) := by
    have cc : ContinuousAt gain 0 := by
      unfold gain
      fun_prop (disch := norm_num)
    simpa [gain,Function.comp_def] using cc.tendsto.comp hd
  have hq : Tendsto (fun z => b z*(gain (d z)*R z)) l (𝓝 0) := by
    have hh := hg.mul hs
    rw [mul_zero] at hh
    exact hh.congr' (Eventually.of_forall fun z => by ring)
  have hh := (hd.add hq.sqrt).const_mul 3
  simp only [Real.sqrt_zero,add_zero,mul_zero] at hh
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
    (fun _ => norm_nonneg _) (fun z => (B z).estimate)

end BridgeSpectrum
