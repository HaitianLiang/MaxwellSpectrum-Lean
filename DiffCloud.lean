import DiffBlock

/-! Conditional independence of the spatial increments and simultaneous positive definiteness of all blocks. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


open Pair.Rotating Regularity SpatialIto

abbrev Space (n : ℕ) := Fin n → Point
abbrev Seeds (n : ℕ) := Drivers n × Drivers n
abbrev Cover (n : ℕ) := Coord n × Space n

def sourceLaw (n : ℕ) : Measure (Seeds n) := (batch n).prod (batch n)
instance source_prob (n : ℕ) : IsProbabilityMeasure (sourceLaw n) := by
  unfold sourceLaw
  infer_instance

def cloud (hn : 3 ≤ n) (t : ℝ) (y : Coord n) (z : Seeds n) : Space n :=
  fun i => displacement hn t (y i) z.1 i (z.2 i)

theorem spin_joint : Measurable (Function.uncurry spin) := by
  unfold Function.uncurry spin
  fun_prop

theorem cloud_joint {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {f : Fin n → Ω → Track} {g : Ξ → Track} {H : Track × Track → Point}
    (F : ℝ → Point → Point) (hF : Measurable (Function.uncurry F))
    (hf : ∀ i, Measurable (f i)) (hg : Measurable g) (hH : Measurable H) :
    Measurable (fun z : Coord n × (Ω × (Fin n → Ξ)) => fun i => F (2*π*z.1 i)
      (H (f i z.2.1,g (z.2.2 i)))) := by
  refine measurable_pi_lambda _ fun i => ?_
  have h₁ := (hf i).comp (show Measurable
    (fun z : Coord n × (Ω × (Fin n → Ξ)) => z.2.1) from measurable_snd.fst)
  have h₂ := hg.comp ((measurable_pi_apply i).comp (show Measurable
    (fun z : Coord n × (Ω × (Fin n → Ξ)) => z.2.2) from measurable_snd.snd))
  have ha : Measurable (fun z : Coord n × (Ω × (Fin n → Ξ)) => 2*π*z.1 i) :=
    measurable_const.mul ((measurable_pi_apply i).comp measurable_fst)
  exact hF.comp (ha.prodMk (hH.comp (h₁.prodMk h₂)))

theorem cloud_meas (hn : 3 ≤ n) (t : ℝ) :
    Measurable (Function.uncurry (cloud hn t)) :=
  cloud_joint spin spin_joint (fun i => track_meas (angularDriver hn i)) (track_meas standard)
    (integralPair_meas t (speed n t))

def gaussianCloud (t : ℝ) (y : Coord n) (w : Drivers n) : Measure (Space n) :=
  Measure.pi (fun i => planar (2*t) (covariance (phase t (y i) w i)))

theorem cloud_law (hn : 3 ≤ n) {t : ℝ} (ht : 0 < t) :
    ∀ᵐ w ∂batch n, ∀ y : Coord n,
      (batch n).map (fun x => cloud hn t y (w,x)) = gaussianCloud t y w := by
  filter_upwards [ae_all_iff.mpr (block_law hn ht)] with w hw
  intro y
  have he : (fun i => probability.map (displacement hn t (y i) w i)) =
      (fun i => planar (2*t) (covariance (phase t (y i) w i))) := funext fun i => hw i _
  exact (product_law _ (fun i => displacement_meas hn t (y i) w i)).trans
    (congrArg Measure.pi he)

theorem phase_good (hn : 3 ≤ n) {t : ℝ} (ht : 0 < t) (i : Fin n) :
    ∀ᵐ w ∂batch n, ∀ a, good (covariance (phase t a w i)) := by
  let A := angularDriver hn i
  have hp := speed_pos hn ht
  filter_upwards [ae_all_iff.mpr (fun j : ℤ => halfW_avoid A (j*π/√(speed n t)))] with w hw
  intro a
  rw [← show (fun s => 2*π*a + theta (speed n t) 0 (A.W w) s) = phase t a w i from
    funext (phase_path hn t a w i)]
  apply covariance_good (continuous_const.add
    (continuous_const.add (continuous_const.mul (A.cont w))))
  intro hz
  obtain ⟨j,hj⟩ := Real.sin_eq_zero_iff.mp hz
  rw [A.start] at hj
  apply hw j
  rw [eq_div_iff (sqrt_pos.mpr hp).ne']
  linarith only [hj]

end Roots
end MaxwellNetwork
