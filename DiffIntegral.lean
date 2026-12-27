import DiffTrack

/-! Spatial Itô endpoint with two different time scales for angular rotation and spatial amplitude. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


open SpatialIto Pair.Rotating Regularity

def horizontalInput (t τ : ℝ) (g : ℝ → ℝ) (hc : Continuous g) (hb : ∀ s, |g s| ≤ 1) :
    Input Track where
  F w s := √t * g (theta τ 0 (common.W w) s)
  joint := measurable_const.mul (hc.measurable.comp
    (measurable_const.add (measurable_const.mul common.joint)))
  cont w := continuous_const.mul (hc.comp (continuous_const.add (continuous_const.mul (common.cont w))))
  C := √t
  bound w s := by
    rw [abs_mul,abs_of_nonneg (sqrt_nonneg _)]
    exact mul_le_of_le_one_right (sqrt_nonneg _) (hb _)

def eastInput (t τ : ℝ) := horizontalInput t τ cos continuous_cos abs_cos_le_one
def northInput (t τ : ℝ) := horizontalInput t τ sin continuous_sin abs_sin_le_one

def integralPair (t τ : ℝ) (z : Track × Track) : Point :=
  (ito common (eastInput t τ) z,ito common (northInput t τ) z)

theorem integralPair_meas (t τ : ℝ) : Measurable (integralPair t τ) :=
  (ito_meas common _).prodMk (ito_meas common _)

theorem separate_variance {t : ℝ} (ht : 0 < t) (τ : ℝ) (w : Track) (u v : ℝ) :
    (∫ s in unitTime, (u*(eastInput t τ).F w s + v*(northInput t τ).F w s)^2) =
      t*quadratic (covariance (theta τ 0 (common.W w))) u v := by
  have hc : Continuous (theta τ 0 (common.W w)) :=
    continuous_const.add (continuous_const.mul (common.cont w))
  rw [integrate_quad hc,← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun s => ?_
  let φ := theta τ 0 (common.W w)
  change (u*(√t*cos (φ s)) + v*(√t*sin (φ s)))^2 = t * (u*cos (φ s)+v*sin (φ s))^2
  rw [show u*(√t*cos (φ s)) + v*(√t*sin (φ s)) =
    √t * (u*cos (φ s)+v*sin (φ s)) by ring,mul_pow,Real.sq_sqrt ht.le]

theorem integralPair_law {t τ : ℝ} (ht : 0 < t) (hτ : 0 < τ) :
    ∀ᵐ w ∂tracks, tracks.map (fun x => integralPair t τ (w,x)) =
      planar (2*t) (covariance (theta τ 0 (common.W w))) := by
  filter_upwards [nonsingular common hτ 0,
    conditional_normal common (eastInput t τ) (northInput t τ)] with w hg hn
  haveI := planar_prob (by positivity : 0 < 2*t) hg
  apply proj_ext
  intro u v
  obtain ⟨b,hb,hx⟩ := hn u v
  obtain ⟨c,hc,hy⟩ := factor_gauss ht hg u v
  have he : c = b := NNReal.eq (hc.trans ((separate_variance ht τ w u v).symm.trans hb.symm))
  have hn' : Measurable (fun x => integralPair t τ (w,x)) :=
    (integralPair_meas t τ).comp (measurable_const.prodMk measurable_id)
  rw [hy,he,Measure.map_map (by unfold proj; fun_prop) hn']
  exact hx

end Roots
end MaxwellNetwork
