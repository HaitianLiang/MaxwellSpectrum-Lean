import WindRoad

/-! A smooth path joining two independent cloud samples. Its complete velocity lies in the angular horizontal space. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


def spin (s : ℝ) := (π/2)*s

def windPath (t : ℝ) (i j : Fin n) (p : WindPair n) (s : ℝ) :=
  offset t (windTurn (spin s) p).1 + route i j s

def windVelocity (t : ℝ) (i j : Fin n) (x : Coord n) :=
  (π/2) • offset t x + (halfRay j-halfRay i)

theorem windPath_initial (t : ℝ) (i j : Fin n) (p : WindPair n) :
    windPath t i j p 0 = offset t p.1 + halfRay i := by
  simp [windPath,route,spin,windTurn]

theorem windPath_final (t : ℝ) (i j : Fin n) (p : WindPair n) :
    windPath t i j p 1 = offset t p.2 + halfRay j := by
  simp [windPath,route,spin,windTurn]

theorem spin_good {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) : 0 ≤ cos (spin s) :=
  cos_nonneg_of_mem_Icc ⟨by unfold spin; nlinarith [hs.1,pi_pos],
    by unfold spin; nlinarith [hs.2,pi_pos]⟩

theorem windVelocity_sum (t : ℝ) (i j : Fin n) (x : Coord n) :
    ∑ k, windVelocity t i j x k = 0 := by
  simp [windVelocity,offset,sum_add_distrib,sum_sub_distrib,← mul_sum,center_sum,half_sum]

theorem windVelocity_budget {t : ℝ} (ht : 0 < t) (hu : t ≤ 1)
    (i j : Fin n) (x : Coord n) :
    ENNReal.ofReal (lengthSq (windVelocity t i j x)) ≤ windSpeed x := by
  have hx : 0 ≤ lengthSq x := sum_nonneg fun _ _ => sq_nonneg _
  have hc : lengthSq (halfRay j-halfRay i) ≤ 1 := by
    by_cases h : j = i
    · simp [h,lengthSq]
    rw [halfRay,halfRay,contact_delta,root_length h]
    norm_num
  have hh : lengthSq (windVelocity t i j x) ≤
      2*(π/2)^2 * lengthSq (offset t x) + 2 * lengthSq (halfRay j-halfRay i) := by
    unfold lengthSq
    rw [mul_sum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun k _ => ?_
    simp only [windVelocity,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    nlinarith [sq_nonneg ((π/2)*offset t x k - (halfRay j-halfRay i) k)]
  have hz : lengthSq (offset t x) ≤ lengthSq x :=
    (offset_bound ht _).trans (mul_le_of_le_one_left hx hu)
  exact ENNReal.ofReal_le_ofReal (hh.trans (by nlinarith [mul_le_mul_of_nonneg_left hz (sq_nonneg (π/2)),sq_nonneg (π/2)]))

theorem windPath_deriv (t : ℝ) (i j : Fin n) (p : WindPair n) (s : ℝ) :
    HasDerivAt (windPath t i j p) (windVelocity t i j (windTurn (spin s) p).2) s := by
  have hs : HasDerivAt spin (π/2) s := by
    simpa [spin] using (hasDerivAt_id' s).const_mul (π/2)
  have he (u : ℝ) : windPath t i j p u =
      cos (spin u) • offset t p.1 + sin (spin u) • offset t p.2 + route i j u :=
    congrArg (fun q : WindPair n => q.1 + route i j u) (windOffset_linear t (spin u) p)
  have hv := congrArg Prod.snd (windOffset_linear t (spin s) p)
  have hr : HasDerivAt (route i j) (halfRay j-halfRay i) s := by
    unfold route
    simpa using ((hasDerivAt_id' s).smul_const (halfRay j-halfRay i)).const_add (halfRay i)
  rw [funext he,windVelocity,show offset t (windTurn (spin s) p).2 =
    cos (spin s) • offset t p.2 - sin (spin s) • offset t p.1 from hv]
  convert ((hs.cos.smul_const (offset t p.1)).add (hs.sin.smul_const (offset t p.2))).add hr using 1
  module

theorem decompose_rays (x : Coord n) (hx : ∑ i, x i = 0) :
    ∑ i, x i • ray i = x := by
  ext j
  simp only [sum_apply,Pi.smul_apply,smul_eq_mul,ray,mul_sub,sum_sub_distrib,← sum_mul,hx,
    zero_mul,sub_zero]
  simp [axis,mul_ite]

end Roots
end MaxwellNetwork
