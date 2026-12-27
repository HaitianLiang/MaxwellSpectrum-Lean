import DiffContact

/-! Strict positivity and finiteness of the overlap, well amplitude and edge coefficient. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


open Pair.Rotating

theorem halfProduct_meas {P Q : Space n → ℝ≥0∞} (hp : Measurable P) (hq : Measurable Q) :
    Measurable (fun x => halfProduct (P x) (Q x)) :=
  (hp.ennreal_toReal.mul hq.ennreal_toReal).sqrt.ennreal_ofReal

theorem gateSide_meas (i j : Fin n) : Measurable (gateSide i j) := legPair_meas _ _ _ _

theorem side_finite (hn : 3 ≤ n) {i j : Fin n} (hij : i ≠ j) :
    (∫⁻ x, gateSide i j x) < ⊤ := by
  obtain ⟨hg,hi,_⟩ := gate_regular hn hij
  rw [gateSide,legPair_integral hg hi]
  exact ENNReal.prod_lt_top fun _ _ => ENNReal.ofReal_lt_top

theorem side_real_pos (hn : 3 ≤ n) {i j : Fin n} (hij : i ≠ j) (x : Space n) :
    0 < (gateSide i j x).toReal := by
  obtain ⟨hg,hi,_⟩ := gate_regular hn hij
  exact ENNReal.toReal_pos (mul_ne_zero (legGaussian_pos hg 0 x).ne'
    (legGaussian_pos hi (ray i) x).ne') (ENNReal.mul_ne_top (legGaussian_finite _ _ x).ne
      (legGaussian_finite _ _ x).ne)

theorem gateMass_range (hn : 3 ≤ n) {i j : Fin n} (hij : i ≠ j) :
    0 < gateMass i j ∧ gateMass i j < ⊤ := by
  have hm := halfProduct_meas (gateSide_meas i j) (gateSide_meas j i)
  have hp (x : Space n) : 0 < halfProduct (gateSide i j x) (gateSide j i x) :=
    ENNReal.ofReal_pos.mpr (sqrt_pos.mpr (mul_pos (side_real_pos hn hij x) (side_real_pos hn hij.symm x)))
  constructor
  · have hs : Function.support (fun x => halfProduct (gateSide i j x) (gateSide j i x)) =
        Set.univ := Set.eq_univ_of_forall fun x => (hp x).ne'
    rw [gateMass,overlap,lintegral_pos_iff_support hm,hs]
    exact isOpen_univ.measure_pos volume Set.univ_nonempty
  refine lt_of_le_of_lt (lintegral_mono (fun x => halfProduct_le (gateSide i j x)
    (gateSide j i x))) ?_
  rw [lintegral_add_left (gateSide_meas i j)]
  exact ENNReal.add_lt_top.mpr ⟨side_finite hn hij,side_finite hn hij.symm⟩

theorem W_pos (hn : 3 ≤ n) (i : Fin n) : 0 < weightW i := by
  apply Finset.prod_pos
  intro k _
  have hp := (regular_block (ray_regular hn i) 0 k).2.2
  unfold amplitude
  positivity

theorem K_pos (hn : 3 ≤ n) {i j : Fin n} (hij : i ≠ j) : 0 < weightK i j := by
  have h := gateMass_range hn hij
  exact mul_pos (by positivity) (ENNReal.toReal_pos h.1.ne' h.2.ne)

theorem prefactor_pos (hn : 3 ≤ n) {i j : Fin n} (hij : i ≠ j) : 0 < prefactorN i j :=
  div_pos (mul_pos (by positivity) (K_pos hn hij)) (W_pos hn i)

end Roots
end MaxwellNetwork
