import ArcAdj

/-! One-block multiplicative comparison. Small determinants are allowed and will be handled by the posterior estimate. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree

open Pair.Rotating Regularity


def ArcWeight (x y z : ℝ≥0∞) (K : ℝ) := ENNReal.ofReal (exp (-K)) * x^2 ≤ y*z

theorem arc_block {t K : ℝ} (ht : 0 < t) {M P N : Sym} {q v w : Point}
    (hm : good M) (hp : good P) (hn' : good N)
    (h : √P.det*√N.det ≤ M.det*exp (K-(pulseAction t P v+pulseAction t N w-2*pulseAction t M q))) :
    ArcWeight (Sew.spatial (2*t) M q.1 q.2) (Sew.spatial (2*t) P v.1 v.2)
      (Sew.spatial (2*t) N w.1 w.2) K := by
  have a := hm.2.2
  have b := hp.2.2
  have c := hn'.2.2
  have he (A : Sym) (z : Point) :
      Sew.spatial (2*t) A z.1 z.2 =
        ENNReal.ofReal (exp (-pulseAction t A z)/(π*(2*t)*√A.det)) := by
    rw [Sew.spatial,neg_div,← ENNReal.ofReal_mul (by positivity),one_div,
      inv_mul_eq_div,pulseAction]
  rw [ArcWeight,he,he,he,← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [div_pow,mul_pow _ (√M.det),sq_sqrt a.le,← mul_div_assoc,div_mul_div_comm,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have he' : exp (-K)*exp (-pulseAction t M q)^2*
      exp (K-(pulseAction t P v+pulseAction t N w-2*pulseAction t M q)) =
      exp (-pulseAction t P v)*exp (-pulseAction t N w) := by
    rw [sq,← exp_add,← exp_add,← exp_add,← exp_add]; congr 1; ring
  rw [← he']
  convert mul_le_mul_of_nonneg_left h (show 0 ≤ exp (-K)*exp (-pulseAction t M q)^2*
    (π*(2*t))^2 by positivity) using 1 <;> ring

theorem arc_block_angle {φ ψ χ p : ℝ → ℝ} (hf : Continuous φ) (hg : Continuous ψ)
    (hh : Continuous χ) (hp : Continuous p) (h : ArcChange φ ψ χ p)
    (hm : good (covariance φ)) (hn' : good (covariance ψ)) (ho : good (covariance χ))
    {t K : ℝ} (ht : 0 < t) (q : Point) (hk : K ≤ 1)
    (he : 32*arcEnergy p*(1+pulseAction t (covariance φ) q) ≤ K*(covariance φ).det) :
    ArcWeight (Sew.spatial (2*t) (covariance φ) q.1 q.2) (Sew.spatial (2*t) (covariance ψ) q.1 q.2)
      (Sew.spatial (2*t) (covariance χ) q.1 q.2) K := by
  have h₀ := arc_energy_nn p
  have hl := pulseAction_nn ht hm (unit_trace hf) q
  have ha := hm.2.2
  have hb := hn'.2.2
  have hc := ho.2.2
  have hs : 16*arcEnergy p ≤ (covariance φ).det := by
    linarith only [he,h₀,mul_nonneg h₀ hl,mul_le_mul_of_nonneg_right hk ha.le]
  have hd := arc_det hf hg hh hp h
  have hu := arc_ratio ha hb hc hl (pulseAction_nn ht hn' (unit_trace hg) q)
    (pulseAction_nn ht ho (unit_trace hh) q) h₀ hs hd (arc_adj hf hg hh hp h hm hn' ho ht q)
  rw [le_div_iff₀ ha] at hu
  refine arc_block ht hm hn' ho (le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) ha.le))
  have hx := sq_nonneg (√(covariance ψ).det-√(covariance χ).det)
  rw [sub_sq,sq_sqrt hb.le,sq_sqrt hc.le] at hx
  linarith only [hx,hd.upper,h₀,he,hu,mul_nonneg h₀ hl]

theorem arc_block_space {M : Sym} (hm : good M) (hd : M.a+M.d=1)
    {t K : ℝ} (ht : 0 < t) (q v : Point) (s : ℝ) (hv : v.1^2+v.2^2 ≤ 1)
    (he : s^2 ≤ K*t*M.det) :
    ArcWeight (Sew.spatial (2*t) M q.1 q.2)
      (Sew.spatial (2*t) M (q+s • v).1 (q+s • v).2)
      (Sew.spatial (2*t) M (q+(-s) • v).1 (q+(-s) • v).2) K := by
  have ha := hm.2.2
  apply arc_block ht hm hm hm
  rw [← sq,sq_sqrt ha.le]
  refine le_mul_of_one_le_right ha.le (one_le_exp_iff.mpr (sub_nonneg.mpr ?_))
  have h := (det_dual_upper hm hd v.1 v.2).trans
    (mul_le_of_le_one_left (by positivity) hv)
  unfold pulseAction
  rw [show quadratic (dual M) (q+s • v).1 (q+s • v).2 / (2*t) + 
      quadratic (dual M) (q+(-s) • v).1 (q+(-s) • v).2 / (2*t) - 2 * (quadratic (dual M) q.1 q.2 / (2*t)) =
      s^2*quadratic (dual M) v.1 v.2/t by
    simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,quadratic]
    field_simp; ring,div_le_iff₀ ht]
  exact (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans (by
    rw [← div_eq_mul_inv,div_le_iff₀ ha];exact he)

end Roots
end MaxwellNetwork
