import SignalPair

/-! Nonvanishing limiting spatial profiles for both long windings and the compressed short leg. -/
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

open Pair.Rotating

def longArc (i j : Bool) (σ : ℝ) := arc (axisBase (!i)) (polar j-σ)
def longShape (i j : Bool) (σ : ℝ) (y : Point) :=
  bell (longArc i j σ) (adapt i y.1 0).1 (adapt i y.1 0).2
def ridge (x : ℝ) := 1/(π*√prD) * exp (-(1/2/prD*x^2))

theorem long_good (i j : Bool) {σ : ℝ} (hs : |σ| ≤ π/3) :
    good (longArc i j σ) := by
  unfold longArc
  rw [← shifted_arc]
  refine covariance_good (by fun_prop) ?_
  simp only [mul_zero,add_zero,add_sub_cancel_left]
  obtain ⟨h₁,h₂⟩ := abs_le.mp hs
  cases j
  · apply ne_of_lt
    simpa using (sin_neg_of_neg_of_neg_pi_lt (show (polar false-σ)*(1/2) < 0 by
      simp only [polar,Bool.false_eq_true,if_false]; linarith [pi_pos])
      (by simp only [polar,Bool.false_eq_true,if_false]; linarith [pi_pos]))
  · exact (sin_pos_of_pos_of_lt_pi (by simp [polar]; linarith [pi_pos])
      (by simp [polar]; linarith [pi_pos])).ne'

theorem long_zero (i j : Bool) (y : Point) : longShape i j 0 y = ridge y.1 := by
  have hd : (longArc i j 0).det = prD := by
    cases j
    · simpa [longArc,polar] using (cut_det (axisBase (!i))).2
    · simpa [longArc,polar] using (cut_det (axisBase (!i))).1
  have hc : cos (2*axisBase (!i)+(polar j-0)) = 0 := by
    cases i <;> cases j <;> simp [axisBase,polar,cos_add,show (2:ℝ)*(π/2)=π by ring]
  have ha : (longArc i j 0).a = 1/2 := by rw [longArc,arc]; simp only [hc,mul_zero,add_zero]
  have hb : (longArc i j 0).d = 1/2 := by
    simp only [sub_zero] at hc
    simp only [longArc,arc,sub_zero,hc,mul_zero]
  unfold longShape bell ridge quadratic dual
  rw [hd,ha,hb]
  cases i <;> simp [adapt]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (B : PinnedGaussian μ)
    (i : Bool) {T r v : ℕ → ℝ} {ρ σ : ℝ}

theorem long_limit (j : Bool) (ht : Tendsto T atTop (𝓝[>] 0))
    (hr : Tendsto r atTop (𝓝 ρ)) (hv : Tendsto (fun n => T n*v n) atTop (𝓝 σ))
    (hs : |σ| ≤ π/3) (y : Point) (ω : Ω) :
    Tendsto (fun n => longBell B i j (T n) (r n) (v n) y ω) atTop
      (𝓝 (longShape i j σ y)) := by
  have hk := (tendsto_nhdsWithin_iff.mp ht).1
  have h₀ := hk.div_const 2
  rw [zero_div] at h₀
  have ha : Tendsto (fun n => longBase i (T n) (r n)) atTop (𝓝 (axisBase (!i))) := by
    cases i
    · exact angle_limit ht hr
    · exact tendsto_const_nhds
  have hd := hv.const_sub (polar j)
  have hc := hk.sqrt.mul_const y.2
  rw [sqrt_zero,zero_mul] at hc
  have hz : Tendsto (fun n => adapt i y.1 (√(T n)*y.2)) atTop (𝓝 (adapt i y.1 0)) := by
    cases i
    · exact tendsto_const_nhds.prodMk_nhds hc
    · exact hc.prodMk_nhds tendsto_const_nhds
  obtain ⟨h₁,h₂,h₃⟩ := arc_convergence h₀ ha hd (B.cont ω)
  exact bell_limit (m := fun n => matrix (T n/2) (longBase i (T n) (r n)) (longInc j (T n) (v n))
      (B.path ω)) (M := longArc i j σ) h₁ h₂ h₃ (long_good i j hs).2.2
      ((continuous_fst.tendsto _).comp hz) ((continuous_snd.tendsto _).comp hz)

def shortShape (z : ShapeArgs) (y : Point) (ω : Ω) :=
  bell (adaptedM i z (B.path ω)) y.1 (z.2.2.1*y.2)

theorem short_limit {z : ShapeArgs}
    (hz : Tendsto (fun n => shortArgs (T n) (r n) (v n)) atTop (𝓝 z))
    (y : Point) (ω : Ω) (hm : good (adaptedM i z (B.path ω))) :
    Tendsto (fun n => shortBell B i (T n) (r n) (v n) y ω) atTop (𝓝 (shortShape B i z y ω)) := by
  obtain ⟨h₁,h₂,h₃⟩ := adapted_cont i (B.cont ω)
  have hh : Continuous (fun x : ShapeArgs => x.2.2.1*y.2) := by fun_prop
  exact bell_limit (m := fun n => adaptedM i (shortArgs (T n) (r n) (v n)) (B.path ω))
    (M := adaptedM i z (B.path ω)) ((h₁.tendsto z).comp hz) ((h₂.tendsto z).comp hz)
    ((h₃.tendsto z).comp hz) hm.2.2 tendsto_const_nhds ((hh.tendsto _).comp hz)

end Trial
end Lift
end Vision
end BridgeSpectrum
