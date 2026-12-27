import SectorIntegral
import WindingCost

/-! Dominated convergence over all integer lifts, with the positive branch as reference. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology
namespace BridgeSpectrum
namespace Vision
namespace Lift
open Pair.Rotating

def principal (r : ℝ) (b : Bool) := if b then Pair.prW else exp (-π*r)*Pair.prW

def survivor (r : ℝ) (b : Bool) (j : ℤ) :=
  if b then (if j = 0 then Pair.prW else 0) else (if j = -1 then exp (-π*r)*Pair.prW else 0)

theorem survivor_sum (r : ℝ) (b : Bool) : (∑' j, survivor r b j) = principal r b := by
  cases b <;> simp only [survivor,principal,Bool.false_eq_true,if_neg not_false,if_true,tsum_ite_eq]

variable {ι : Type*} {l : Filter ι} {T r : ι → ℝ} {ρ : ℝ}

theorem angle_limit (ht : Tendsto T l (𝓝[>] 0)) (hr : Tendsto r l (𝓝 ρ)) :
    Tendsto (fun i => π/2-T i*r i) l (𝓝 (π/2)) := by
  simpa using (((tendsto_nhdsWithin_iff.mp ht).1.mul hr).const_sub (π/2))

namespace Noise
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] (B : Noise μ)

def term (T d : ℝ) (b : Bool) (j : ℤ) :=
  exp (cost T d j) * B.average T d j (sector d b)

def scaled (T d : ℝ) (b : Bool) := ∑' j : ℤ, B.term T d b j

def envelope (R : ℝ) (j : ℤ) := exp (R + -|(j:ℝ)|)*B.ceiling j

theorem sum_envelope (R : ℝ) : Summable (B.envelope R) := by
  let M := ∫ ω, mass4 (B.path ω) ∂μ
  have hc := ((weighted_sum 0).mul_left (exp R*16384*(9+M))).add
    ((weighted_sum 2).mul_left (exp R*16384*32))
  apply hc.congr
  intro j
  simp only [envelope,B.ceiling_eq,exp_add,sq_abs,M]
  ring

theorem dominate (ht : Tendsto T l (𝓝[>] 0)) (hr : Tendsto r l (𝓝 ρ)) (b : Bool) :
    ∃ R : ℝ, ∀ᶠ i in l, ∀ j, ‖B.term (T i) (π/2-T i*r i) b j‖ ≤ B.envelope R j := by
  let R := |(-π)*ρ| + 2
  have hR : 0 ≤ R := by unfold R; positivity
  have hv : -π*ρ+1 < R := by unfold R; linarith [le_abs_self (-π*ρ)]
  refine ⟨R,?_⟩
  obtain ⟨ht',hpos⟩ := tendsto_nhdsWithin_iff.mp ht
  filter_upwards [hpos,ht'.eventually (gt_mem_nhds zero_lt_one),close_angle (angle_limit ht hr),
    ((hr.const_mul (-π)).add_const 1).eventually (gt_mem_nhds hv)] with i hi ht₁ ha hri
  intro j
  have hb := B.average_bound (le_of_lt hi) (le_of_lt ht₁) ha j (sector (π/2-T i*r i) b)
  have hw := cost_major hi (le_of_lt ht₁) ha hR (le_of_lt hri) j
  unfold term envelope
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (exp_pos _).le hb.1)]
  exact mul_le_mul (Real.exp_le_exp.mpr hw) hb.2 hb.1 (exp_pos _).le

theorem summable_terms (ht : Tendsto T l (𝓝[>] 0)) (hr : Tendsto r l (𝓝 ρ)) (b : Bool) :
    ∀ᶠ i in l, Summable (B.term (T i) (π/2-T i*r i) b) := by
  obtain ⟨R,hR⟩ := B.dominate ht hr b
  exact hR.mono fun _ hi => Summable.of_norm_bounded _ (B.sum_envelope R) hi

variable [l.IsCountablyGenerated]

theorem term_limit (ht : Tendsto T l (𝓝[>] 0)) (hr : Tendsto r l (𝓝 ρ)) (b : Bool) (j : ℤ) :
    Tendsto (fun i => B.term (T i) (π/2-T i*r i) b j) l (𝓝 (survivor ρ b j)) := by
  have hd := angle_limit ht hr
  obtain ⟨ht',hpos⟩ := tendsto_nhdsWithin_iff.mp ht
  by_cases hj : j = 0
  · subst j
    have h := B.zero_limit ht hd b
    cases b <;> simpa [term,cost_zero,survivor] using h
  by_cases hk : j = -1
  · subst j
    have he : Tendsto (fun i => exp (cost (T i) (π/2-T i*r i) (-1))) l (𝓝 (exp (-π*ρ))) := by
      apply ((Real.continuous_exp.tendsto _).comp (hr.const_mul (-π))).congr'
      filter_upwards [hpos] with i hi
      rw [cost_neg hi]; rfl
    have h := he.mul (B.negative_limit ht hd b)
    cases b <;> simpa [term,survivor] using h
  have hs : survivor ρ b j = 0 := by simp [survivor,hj,hk]
  rw [hs]
  have he := (cost_decay ht hd hj hk).mul_const (B.ceiling j)
  rw [zero_mul] at he
  have hbd : ∀ᶠ i in l, 0 ≤ B.term (T i) (π/2-T i*r i) b j ∧
      B.term (T i) (π/2-T i*r i) b j ≤ exp (cost (T i) (π/2-T i*r i) j)*B.ceiling j := by
    filter_upwards [hpos,ht'.eventually (gt_mem_nhds zero_lt_one),close_angle hd] with i hi hi' ha
    have hb := B.average_bound (le_of_lt hi) (le_of_lt hi') ha j (sector (π/2-T i*r i) b)
    exact ⟨mul_nonneg (exp_pos _).le hb.1,mul_le_mul_of_nonneg_left hb.2 (exp_pos _).le⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (hbd.mono fun _ h => h.1) (hbd.mono fun _ h => h.2)

theorem scaled_limit (ht : Tendsto T l (𝓝[>] 0)) (hr : Tendsto r l (𝓝 ρ)) (b : Bool) :
    Tendsto (fun i => B.scaled (T i) (π/2-T i*r i) b) l (𝓝 (principal ρ b)) := by
  obtain ⟨R,hR⟩ := B.dominate ht hr b
  rw [← survivor_sum]
  exact tendsto_tsum_of_dominated_convergence (B.sum_envelope R) (B.term_limit ht hr b) hR

end Noise

end Lift
end Vision
end BridgeSpectrum

