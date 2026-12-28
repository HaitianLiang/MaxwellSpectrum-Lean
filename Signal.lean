import Channel

/-! Normalization and concentration of the observable, with the limiting inner product. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal RealInnerProductSpace
namespace MaxwellNetwork.Roots
open BridgeSpectrum
variable {n : ℕ}

variable (hn : 3 ≤ n) {T r : ℝ} (ht : 0 < T) (hr : 0 < r) (hs : r ≤ 1/4)

def normalizedSignal (a : Vertices n) := √(1/(n:ℝ)) • a

theorem signal_covariance (a b : Vertices n) :
    ⟪normalizedSignal a, normalizedSignal b⟫ = (1/(n:ℝ)) * (∑ i, a i * b i) := by
  rw [normalizedSignal, normalizedSignal,real_inner_smul_left,real_inner_smul_right,
    ← mul_assoc,← sq,Real.sq_sqrt (by positivity),PiLp.inner_apply]
  simp [mul_comm]

theorem step_centered (a : Vertices n) (h : ∑ i, a i = 0) :
    ⟪unitMass hn ht, wellEmbedding hn ht hr hs (normalizedSignal a)⟫ = 0 := by
  rw [normalizedSignal,map_smul,real_inner_smul_right]
  change _ * ⟪_, ∑ i, a i • unitWell hn ht r i⟫ = _
  simp only [inner_sum,real_inner_smul_right,mass_overlap,← Finset.sum_mul,h,zero_mul,mul_zero]

def signalError (r T : ℝ) (a : Vertices n) :=
  ∑ i, |a i| * ((if ht : 0 < T then ‖channelL2 hn ht i - rawWell hn ht r i‖ else 0)
      + |√((maxwellMeasure hn T).real (well r i)) - √(1/(n:ℝ))|)

include hr hs in
theorem signal_limit (a : Vertices n) :
    Tendsto (fun T => signalError hn r T a) (𝓝[>] 0) (𝓝 0) := by
  have h (i : Fin n) := ((channel_l2_limit hn i hr hs).add
    (((well_limit hn hr hs i).sqrt.sub_const √(1/(n:ℝ))).abs)).const_mul |a i|
  simpa only [signalError,sub_self,abs_zero,add_zero,mul_zero,Finset.sum_const_zero]
    using tendsto_finset_sum Finset.univ (fun i _ => h i)

theorem signal_distance (a : Vertices n) :
    ‖response hn ht a - wellEmbedding hn ht hr hs (normalizedSignal a)‖ ≤
      signalError hn r T a := by
  rw [normalizedSignal,map_smul]
  change ‖(∑ i, a i • channelL2 hn ht i) -
    √(1/(n:ℝ)) • (∑ i, a i • unitWell hn ht r i)‖ ≤ _
  rw [Finset.smul_sum,← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro i _
  rw [dif_pos ht, smul_comm,← smul_sub,norm_smul, Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (rawWell hn ht r i) _).trans (add_le_add le_rfl ?_)
  have hv := unitWell_norm hn ht hr i
  have he : √((maxwellMeasure hn T).real (well r i)) • unitWell hn ht r i = rawWell hn ht r i := by
    haveI := maxwell_probability hn ht
    have hpos : 0 < (maxwellMeasure hn T).real (well r i) :=
      ENNReal.toReal_pos (well_mass_pos hn ht hr i).ne' (measure_ne_top _ _)
    rw [unitWell,norm_raw,smul_inv_smul₀ (sqrt_pos.mpr hpos).ne']
  conv_lhs => arg 1; lhs; rw [← he]
  rw [← sub_smul,norm_smul, hv,mul_one,Real.norm_eq_abs]

end MaxwellNetwork.Roots
