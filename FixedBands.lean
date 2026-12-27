import CappedBand

/-! Two explicit strips and four interior windows. Their cutoffs require no choices. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology
namespace BridgeSpectrum
namespace Vision
namespace Lift
namespace Trial
open Pair
open Sew Sew.Regularity
open scoped ENNReal

variable {K : Kernel Pose} (p : Parameters K) (hK : SmoothKernel K)
    (hvol : K.vol = (volume : Measure Pose).restrict fundamental)
    {τ : ℝ}

def bandZero (τ : ℝ) := capped p τ (-(π/4)) (π/4) (3*π/4) (5*π/6) (π/6) (π/4)
def bandHalf (τ : ℝ) := capped p τ (π/4) (3*π/4) (π/4) (π/3) (2*π/3) (3*π/4)

theorem mid_subset {a b : ℝ} (ha : 0 ≤ a) (hb : b < π) : Icc a b ⊆ Ico 0 π :=
  fun _ hx => ⟨ha.trans hx.1,hx.2.trans_lt hb⟩

theorem near_plus (hd : |p.angle-π/2| ≤ 1/4) (q : Point) {x : ℝ}
    (hx : π/6 ≤ x) (hy : x ≤ π/3) : pose q x ∈ sectorPlus p.angle := by
  refine mem_iUnion.mpr ⟨(0:ℤ),?_⟩
  change p.angle-π/2 < x- ((0:ℤ):ℝ)*π ∧ x- ((0:ℤ):ℝ)*π < π/2
  simp only [Int.cast_zero,zero_mul,sub_zero]
  constructor <;> linarith [pi_gt_three,(abs_le.mp hd).2]

theorem near_minus (hd : |p.angle-π/2| ≤ 1/4) (q : Point) {x : ℝ}
    (hx : 2*π/3 ≤ x) (hy : x ≤ 5*π/6) : pose q x ∉ sectorPlus p.angle := by
  intro hm
  obtain ⟨j,hj⟩ := mem_iUnion.mp hm
  change p.angle-π/2 < x - j*π ∧ x - j*π < π/2 at hj
  by_cases hp : j ≤ 0
  · have h' : (j:ℝ) ≤ 0 := by exact_mod_cast hp
    linarith [mul_nonpos_of_nonpos_of_nonneg h' pi_pos.le,hj.2,pi_pos]
  · have h' : 1 ≤ (j:ℝ) := by exact_mod_cast (show 1 ≤ j by omega)
    linarith [mul_le_mul_of_nonneg_right h' pi_pos.le,hj.1,(abs_le.mp hd).1,pi_gt_three]

theorem zero_range : -(π/4) < π/4 := by linarith [pi_pos]
theorem half_range : π/4 < 3*π/4 := by linarith [pi_pos]

def fixedStrips (ht : 0 ≤ τ) : Strips p where
  a := -(π/4)
  b := π/4
  c := π/4
  d := 3*π/4
  first := zero_range
  apart := le_rfl
  second := half_range
  period := by linarith [pi_pos]
  w := bandZero p τ
  v := bandHalf p τ
  positive q := ⟨(capped_spec p hK ht zero_range _ _ _ _ q).1,
    (capped_spec p hK ht half_range _ _ _ _ q).1⟩
  small q := ⟨(capped_spec p hK ht zero_range _ _ _ _ q).2.1,
    (capped_spec p hK ht half_range _ _ _ _ q).2.1⟩
  mass := (capped_int p hK hvol ht zero_range
    (mid_subset (by linarith [pi_pos] : 0 ≤ 3*π/4) (by linarith [pi_pos] : 5*π/6 < π))
    (π/6) (π/4)).add (capped_int p hK hvol ht half_range
    (mid_subset (by linarith [pi_pos] : 0 ≤ π/4) (by linarith [pi_pos] : π/3 < π))
    (2*π/3) (3*π/4))

theorem fixed_windows (hd : |p.angle-π/2| ≤ 1/4) (ht : 0 ≤ τ) :
    (fixedStrips p hK hvol ht).windows τ := by
  intro q
  change separated p q (bandZero p τ q) τ (-(π/4)) (π/4) false ∧
    separated p q (bandHalf p τ q) τ (π/4) (3*π/4) true
  by_cases hq : q ∈ inside
  · have h₁ := (capped_spec p hK ht zero_range (3*π/4) (5*π/6) (π/6) (π/4) q).2.2
    have h₂ := (capped_spec p hK ht half_range (π/4) (π/3) (2*π/3) (3*π/4) q).2.2
    constructor
    · refine Or.inr ⟨-(π/6),π/6,by linarith [pi_pos],?_,?_⟩
      · refine ⟨3*π/4,5*π/6,-1,by linarith [pi_pos],
          mid_subset (by linarith [pi_pos]) (by linarith [pi_pos]),?_,h₁.1⟩
        rintro x ⟨hx,hy⟩
        refine ⟨?_,inside_pose q hq x,?_⟩
        · simp only [mem_Icc,Int.cast_neg,Int.cast_one]; constructor <;> linarith
        · simp [near_minus p hd q (by linarith : 2*π/3 ≤ x) hy]
      · refine ⟨π/6,π/4,0,by linarith [pi_pos],
          mid_subset (by linarith [pi_pos]) (by linarith [pi_pos]),?_,h₁.2⟩
        rintro x ⟨hx,hy⟩
        refine ⟨by simpa using (show x ∈ Icc (π/6) (π/4) from ⟨hx,hy⟩),inside_pose q hq x,?_⟩
        simp [near_plus p hd q hx (by linarith [pi_pos])]
    · refine Or.inr ⟨π/3,2*π/3,by linarith [pi_pos],?_,?_⟩
      · refine ⟨π/4,π/3,0,by linarith [pi_pos],
          mid_subset (by linarith [pi_pos]) (by linarith [pi_pos]),?_,h₂.1⟩
        rintro x ⟨hx,hy⟩
        refine ⟨by simpa using (show x ∈ Icc (π/4) (π/3) from ⟨hx,hy⟩),inside_pose q hq x,?_⟩
        simp [near_plus p hd q (by linarith [pi_pos] : π/6 ≤ x) hy]
      · refine ⟨2*π/3,3*π/4,0,by linarith [pi_pos],
          mid_subset (by linarith [pi_pos]) (by linarith [pi_pos]),?_,h₂.2⟩
        rintro x ⟨hx,hy⟩
        refine ⟨by simpa using (show x ∈ Icc (2*π/3) (3*π/4) from ⟨hx,hy⟩),inside_pose q hq x,?_⟩
        simp [near_minus p hd q hx (by linarith [pi_pos])]
  · exact ⟨Or.inl (by simp [bandZero,capped,hq]),Or.inl (by simp [bandHalf,capped,hq])⟩

def cutoffMass (τ : ℝ) := ∫ q, bandZero p τ q + bandHalf p τ q

include hK hvol

theorem capacity_of_cutoff (hd : |p.angle-π/2| ≤ 1/4) {δ s : ℝ}
    (h : (1-δ)*p.data.gate ≤ cutoffMass p (allowance p δ s)) : Capacity p δ s := by
  have ht : 0 ≤ allowance p δ s := by unfold allowance; positivity
  exact ⟨fixedStrips p hK hvol ht,fixed_windows p hK hvol hd ht,h⟩

omit hK hvol in
theorem capped_mono {σ : ℝ} (h : τ ≤ σ) (a b l r m n : ℝ) (q : Point) :
    capped p τ a b l r m n q ≤ capped p σ a b l r m n q := by
  by_cases hq : q ∈ inside
  · simp only [capped,indicator_of_mem hq]
    exact min_le_min le_rfl (min_le_min (mul_le_mul_of_nonneg_right h (slabMass_nn p l r q))
      (mul_le_mul_of_nonneg_right h (slabMass_nn p m n q)))
  · simp [capped,hq]

theorem cutoff_mono {σ : ℝ} (ht : 0 ≤ τ) (h : τ ≤ σ) : cutoffMass p τ ≤ cutoffMass p σ := by
  exact integral_mono (fixedStrips p hK hvol ht).mass (fixedStrips p hK hvol (ht.trans h)).mass
    fun q => add_le_add (capped_mono p h _ _ _ _ _ _ q) (capped_mono p h _ _ _ _ _ _ q)

end Trial
end Lift
end Vision
end BridgeSpectrum
