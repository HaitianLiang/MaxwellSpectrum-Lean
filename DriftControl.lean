import WindOptimal

/-! A simultaneous two-direction steering construction in every spatial plane. A single small, zero-sum angular motion suffices. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


def steerA (y b : Coord n) (d : Space n) (i : Fin n) :=
  ((d i).1*sin (2*π*(y i+b i))-(d i).2*cos (2*π*(y i+b i)))/sin (2*π*b i)
def steerB (y b : Coord n) (d : Space n) (i : Fin n) :=
  ((d i).2*cos (2*π*y i)-(d i).1*sin (2*π*y i))/sin (2*π*b i)

theorem steer_exact (y b : Coord n) (d : Space n) (hb : ∀ i, sin (2*π*b i) ≠ 0) :
    field (0,steerA y b d) y + field (0,steerB y b d) (y+b) = d := by
  have he (i : Fin n) : sin (2*π*(y i+b i))*cos (2*π*y i) -
      cos (2*π*(y i+b i))*sin (2*π*y i) = sin (2*π*b i) := by
    rw [← sin_sub,show 2*π*(y i+b i)-2*π*y i=2*π*b i by ring]
  funext i
  have hi := hb i
  apply Prod.ext <;> simp only [Pi.add_apply,Prod.fst_add,Prod.snd_add,field,steerA,steerB] <;>
    field_simp
  · linear_combination (d i).1 * he i
  · linear_combination (d i).2 * he i

theorem steer_bound {t c : ℝ} (ht : 0 < t) (hc : 0 < c)
    (y b : Coord n) (hb : ∀ i, 16*c ≤ |sin (2*π*b i)|) {d : Space n} (hd : ‖d‖ ≤ 2*(c*t)) :
    (∀ i, |steerA y b d i| ≤ t/4) ∧ (∀ i, |steerB y b d i| ≤ t/4) := by
  have h (i) : |(d i).1| ≤ 2*(c*t) ∧ |(d i).2| ≤ 2*(c*t) := by
    simpa only [Prod.norm_def,Real.norm_eq_abs,max_le_iff] using (norm_le_pi_norm d i).trans hd
  have hu (i) {p q u v : ℝ} (hp : |p| ≤ 2*(c*t)) (hq : |q| ≤ 2*(c*t))
      (hu : |u| ≤ 1) (hv : |v| ≤ 1) : |(p*u-q*v)/sin (2*π*b i)| ≤ t/4 := by
    rw [abs_div,div_le_iff₀ ((show 0 < 16*c by positivity).trans_le (hb i))]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul]
    nlinarith [mul_le_of_le_one_right (abs_nonneg p) hu,mul_le_of_le_one_right (abs_nonneg q) hv,
      mul_le_mul_of_nonneg_left (hb i) ht.le]
  exact ⟨fun i => hu i (h i).1 (h i).2 (abs_sin_le_one _) (abs_cos_le_one _),
    fun i => hu i (h i).2 (h i).1 (abs_cos_le_one _) (abs_sin_le_one _)⟩

def driftControl (b : Coord n) (c : ℝ) :=
  0 < c ∧ c ≤ 1/4 ∧ (∑ i, b i = 0) ∧ lengthSq b ≤ 1/64 ∧
  (∀ i, |b i| ≤ 1) ∧ (∀ i, 16*c ≤ |sin (2*π*b i)|)

theorem drift_neg {b : Coord n} {c : ℝ} (h : driftControl b c) : driftControl (-b) c := by
  obtain ⟨hc,hs,hz,hl,ha,hb⟩ := h
  exact ⟨hc,hs,by simp [sum_neg_distrib,hz], by simpa [lengthSq] using hl,
    by simpa using ha, by simpa using hb⟩

theorem drift_exists (hn : 3 ≤ n) : ∃ b : Coord n, ∃ c : ℝ, driftControl b c := by
  let j := originIndex hn
  let b := (1/8:ℝ) • ray j
  have ha (i) : |b i| < 1/2 := by
    simp only [b,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (show (0:ℝ)<1/8 by norm_num)]
    linarith [(ray_regular hn j i).1]
  have hl : lengthSq b ≤ 1/64 := by
    have hh : lengthSq b = (1/8:ℝ)^2 * lengthSq (ray j) := by
      simp only [lengthSq,b,Pi.smul_apply,smul_eq_mul,mul_pow,← mul_sum]
    rw [hh,ray_length]
    linarith [(reciprocal hn).1]
  let m (i : Fin n) := |sin (2*π*b i)|
  have hp (i) : 0 < m i := by
    have h' : b i ≠ 0 := mul_ne_zero (by norm_num : (1/8:ℝ) ≠ 0) (ray_regular hn j i).2
    have hu : 0 < sin |2*π*b i| := by
      apply sin_pos_of_pos_of_lt_pi
      · exact abs_pos.mpr (by positivity)
      rw [abs_mul,abs_of_pos (show 0<2*π by positivity)]
      nlinarith [mul_lt_mul_of_pos_left (ha i) pi_pos]
    unfold m
    rcases le_total 0 (2*π*b i) with he|he
    · rw [abs_of_nonneg he] at hu
      exact abs_pos.mpr hu.ne'
    rw [abs_of_nonpos he,sin_neg] at hu
    exact abs_pos.mpr (by linarith)
  obtain ⟨k,_,hk⟩ := exists_min_image Finset.univ m ⟨j,mem_univ _⟩
  refine ⟨b,m k/16,div_pos (hp _) (by norm_num),?_,?_,hl,
    fun i => (ha i).le.trans (by norm_num),fun i => ?_⟩
  · have h : m k ≤ 1 := abs_sin_le_one _
    linarith
  · simp [b,← mul_sum,ray_sum]
  · exact le_trans (by ring_nf; exact le_rfl) (hk i (mem_univ i))

end Roots
end MaxwellNetwork
