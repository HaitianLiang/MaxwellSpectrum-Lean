import WindPlateau

/-! Sharp logarithmic angular gap for every dimension n ≥ 3. The only data are the dimension and the specified conditional diffusion. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


theorem wind_limit_bound (hn : 3 ≤ n) {ρ : ℝ} (hp : 0 < ρ) (hr : ρ < 1/2) :
    ∃ C : ℝ, ∀ᶠ T : ℝ in 𝓝[>] 0,
      ∀ l ∈ windRates hn T, l ≤ (maxwellMeasure hn T).real (angularEvent (seam n ρ)) * C := by
  let i := originIndex hn
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  obtain ⟨r,hr₀,hr₁,hr₂⟩ := choose_box hn hp
  obtain ⟨C,hC,hv⟩ := windPlateau_energy hn (margin_pos hp hr) i
  refine ⟨2*C*(2*n)^2,?_⟩
  have h : 1/(2*(n:ℝ)) < 1/(n:ℝ) := one_div_lt_one_div_of_lt hn' (by linarith)
  filter_upwards [self_mem_nhdsWithin,(well_limit hn hr₀ hr₁ i).eventually (lt_mem_nhds h)]
    with T ht hm
  intro l hl
  have ht' : 0 < T := ht
  haveI := maxwell_probability hn ht'
  have he := (mul_le_mul_left' (windPlateau_osc hn ht' hp hr hr₂ (initial_pair hn))
    (ENNReal.ofReal l)).trans ((hl.2 _ (windPlateau_smooth ρ i)).trans (mul_le_mul_left' (hv T) 2))
  have hx := ENNReal.toReal_mono (ENNReal.mul_lt_top (by norm_num : (2:ℝ≥0∞) < ⊤)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))).ne he
  simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal hl.1,ENNReal.toReal_ofReal hC,
    ENNReal.toReal_pow,ENNReal.toReal_ofNat] at hx
  have hy := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity : 0 ≤ 1/(2*(n:ℝ)))
    (le_of_lt hm) 2) hl.1).trans hx
  rw [div_pow,one_pow,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)] at hy
  exact hy.trans (le_of_eq (by unfold Measure.real; ring))

theorem wind_bdd (hn : 3 ≤ n) :
    ∀ᶠ T : ℝ in 𝓝[>] 0, BddAbove (windRates hn T) := by
  obtain ⟨_,h⟩ := wind_limit_bound hn (by norm_num : (0:ℝ) < 1/4) (by norm_num)
  filter_upwards [h] with T hT
  exact ⟨_,fun _ hl => hT _ hl⟩

theorem angularGap_lower (hn : 3 ≤ n) {u : ℝ} (hu : 1/4 < u) :
    ∀ᶠ T : ℝ in 𝓝[>] 0, exp (-u/T) ≤ angularGap hn T := by
  filter_upwards [wind_bdd hn,wind_cheap hn hu] with T hb he
  exact le_csSup hb he

theorem angularGap_positive (hn : 3 ≤ n) :
    ∀ᶠ T : ℝ in 𝓝[>] 0, 0 < angularGap hn T := by
  filter_upwards [angularGap_lower hn (by norm_num : (1:ℝ)/4 < 1)] with T h
  exact (exp_pos _).trans_le h

theorem angularGap_upper (hn : 3 ≤ n) {u : ℝ} (hu : u < 1/4) :
    Tendsto (fun T => exp (u/T) * angularGap hn T) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨ρ,hp,hr,hs⟩ := choose_width hu
  obtain ⟨C,hC⟩ := wind_limit_bound hn hp hr
  have h := (seam_rate hn hp hr hs).mul_const C
  rw [zero_mul] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [angularGap_positive hn] with T ht
    exact mul_nonneg (exp_pos _).le ht.le
  filter_upwards [hC] with T ht
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (csSup_le ⟨_,wind_zero hn T⟩ ht) (exp_pos _).le

theorem angularGap_log (hn : 3 ≤ n) :
    Tendsto (fun T => T * log (angularGap hn T)) (𝓝[>] 0) (𝓝 (-(1/4))) :=
  barrier_log_law (fun _ => angularGap_lower hn) (fun _ => angularGap_upper hn)

end Roots
end MaxwellNetwork
