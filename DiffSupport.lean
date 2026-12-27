import DiffVersion

/-! Projected open balls and full support on the horizontal torus, including the Maxwell endpoints. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


open Metric

def tube (b : Cover n) (r : ℝ) : Set (Full n) := quotientPoint '' ball b r

theorem tube_meas (hn : 3 ≤ n) (b : Cover n) (r : ℝ) : MeasurableSet (tube b r) := by
  let R := fun k : Shift n => fun x : Full n =>
    ((liftState hn x).1 + shift k,(liftState hn x).2)
  have h (k) : Measurable (R k) :=
    ((liftState_meas hn).fst.add_const _).prodMk (liftState_meas hn).snd
  have he : tube b r = ⋃ k, (R k) ⁻¹' ball b r := by
    ext x
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨k,hk⟩ := same_lift (liftState_spec hn (quotientPoint z)).symm
      exact ⟨k,show R k (quotientPoint z) ∈ ball b r from (congrArg (· ∈ ball b r) hk).mp hz⟩
    rintro ⟨k,hk⟩
    refine ⟨R k x,hk,?_⟩
    exact (Prod.ext (shift_project (liftState hn x).1 k) rfl : quotientPoint (R k x) =
      quotientPoint (liftState hn x)).trans (liftState_spec hn x)
  rw [he]
  exact MeasurableSet.iUnion fun k => h k measurableSet_ball

theorem vector_open_pos {U : Set (Coord n)} (hu : IsOpen U) (hne : U.Nonempty) :
    0 < vectorLaw n U := by
  rw [vector_density,withDensity_apply _ hu.measurableSet,lintegral_pos_iff_support stdWeight_meas]
  have h : Function.support (stdWeight (n := n)) = Set.univ := by
    refine Set.eq_univ_of_forall fun x => ?_
    change stdWeight x ≠ 0
    unfold stdWeight
    refine prod_ne_zero_iff.mpr fun i _ => ?_
    exact (ENNReal.ofReal_pos.mpr (by positivity : 0 < (√(π*2))⁻¹ * exp (-(x i)^2/2))).ne'
  rw [h,Measure.restrict_apply_univ]
  exact hu.measure_pos volume hne

theorem angle_ball_pos {t : ℝ} (ht : 0 < t) (y : Coord n) (hy : ∑ i, y i = 0)
    {r : ℝ} (hr : 0 < r) : 0 < angleLaw n t (ball y r) := by
  rw [angleLaw,Measure.map_apply (offset_meas _) measurableSet_ball]
  have hc : Continuous (offset (n := n) t) := by unfold offset center; fun_prop
  apply vector_open_pos (isOpen_ball.preimage hc)
  have he : offset t (liftShift t y) = y := by
    have h := offset_add ht hy (0 : Coord n)
    have hz : offset t (0 : Coord n) = 0 := by ext i; simp [offset,center]
    simpa only [zero_add,hz] using h
  exact ⟨liftShift t y,show offset t (liftShift t y) ∈ ball y r from he.symm ▸ mem_ball_self hr⟩

theorem reference_pos {t : ℝ} (ht : 0 < t) (b : Cover n) (hb : ∑ i, b.1 i = 0)
    {r : ℝ} (hr : 0 < r) : 0 < reference n t (quotientPoint ⁻¹' tube b r) := by
  have h : ball b r ⊆ quotientPoint ⁻¹' tube b r :=
    fun z hz => ⟨z,hz,rfl⟩
  refine lt_of_lt_of_le ?_ (measure_mono h)
  rw [reference,← ball_prod_same b.1 b.2,Measure.prod_prod]
  exact ENNReal.mul_pos (angle_ball_pos ht _ hb hr).ne'
    (isOpen_ball.measure_pos volume ⟨b.2,mem_ball_self hr⟩).ne'

end Roots
end MaxwellNetwork
