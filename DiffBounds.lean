import DiffDisintegrate
import UniformDet

/-! Uniform estimates in the angular endpoint despite correlations between the determinants. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


open Pair.Rotating Regularity

theorem spatial_pos {T : ℝ} (ht : 0 < T) {M : Sym} (hm : good M) (q : Point) :
    0 < Sew.spatial T M q.1 q.2 := by
  have hd := hm.2.2
  unfold Sew.spatial
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    (ENNReal.ofReal_pos.mpr (exp_pos _)).ne'

theorem profile_pos (hn : 3 ≤ n) {t : ℝ} (ht : 0 < t) (y d : Coord n) (q : Space n) :
    0 < profile hn t y d q := by
  have hm : Measurable (fun w => pinWeight hn t y d w q) :=
    weight_meas hn t y measurable_const measurable_id measurable_const
  refine pos_iff_ne_zero.mpr fun h => ?_
  obtain ⟨w,hw,hg⟩ := (((lintegral_eq_zero_iff hm).mp h).and (pinned_good hn ht y d)).exists
  exact ((prod_ne_zero_iff (s := univ)).mpr fun i _ =>
    (spatial_pos (by positivity : 0 < 2*t) (hg i) (q i)).ne') hw

def peak (T : ℝ) := ENNReal.ofReal (1/(π*T))

theorem spatial_bound {T : ℝ} (ht : 0 < T) {M : Sym} (hm : good M)
    (htr : M.a+M.d = 1) (q : Point) :
    Sew.spatial T M q.1 q.2 ≤ peak T * ENNReal.ofReal M.det⁻¹ := by
  have hd := hm.2.2
  have he : exp (-quadratic (dual M) q.1 q.2 / T) ≤ 1 := by
    apply exp_le_one_iff.mpr
    exact div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (le_trans (by positivity) (dual_lower hm htr q.1 q.2))) ht.le
  have hu : M.det ≤ √M.det := by
    have hb := Real.sqrt_le_one.mpr (det_le hm htr)
    nlinarith [Real.sq_sqrt hd.le,Real.sqrt_nonneg M.det]
  unfold Sew.spatial peak
  refine le_trans (mul_le_of_le_one_right' (ENNReal.ofReal_le_one.mpr he)) ?_
  rw [← ENNReal.ofReal_mul (by positivity),one_div,one_div,mul_inv_rev, mul_comm (√M.det)⁻¹]
  have h : (√M.det)⁻¹ ≤ M.det⁻¹ := by simpa only [one_div] using one_div_le_one_div_of_le hd hu
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h (by positivity))

theorem max_control (hn : 3 ≤ n) (v : Fin n → ℝ≥0∞) :
    ∏ i, v i ≤ ∑ i, (v i)^n := by
  haveI : Nonempty (Fin n) := ⟨originIndex hn⟩
  obtain ⟨i,hi,hm⟩ := exists_max_image univ v univ_nonempty
  have h := prod_le_prod' (s := univ) (f := v) (g := fun _ => v i) hm
  simp only [prod_const,card_univ,Fintype.card_fin] at h
  exact h.trans (single_le_sum (f := fun j => (v j)^n) (fun j _ => bot_le) hi)

theorem block_trace (hn : 3 ≤ n) (t : ℝ) (y d : Coord n) (w : Drivers n) (i : Fin n) :
    (pinnedBlocks hn t y d w i).a + (pinnedBlocks hn t y d w i).d = 1 :=
  unit_trace (leg_continuous (pinned (angularDriver hn i)) (speed n t) (2*π*y i) (2*π*d i) w)

end Roots
end MaxwellNetwork
