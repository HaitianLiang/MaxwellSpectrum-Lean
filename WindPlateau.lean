import WindRates

/-! A matching separator for the angular quotient. The ray derivatives are the actual components of the previously constructed smooth plateau. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


def windPlateau (ρ : ℝ) (i : Fin n) (a : Torus n) := plateau ρ i (a,0)

theorem windPlateau_smooth (ρ : ℝ) (i : Fin n) : WindSmooth (windPlateau ρ i) := by
  change ContDiff ℝ 1 (fun y : Coord n => ∏ j ∈ Finset.univ.erase i,
    smoothTransition ((phaseScore i y - phaseScore j y) / margin ρ))
  refine contDiff_prod fun j _ => ?_
  exact (smoothTransition.contDiff.comp
    (((phase_smooth i).sub (phase_smooth j)).div_const _)).of_le (by simp)

theorem wind_component (hn : 3 ≤ n) {f : Torus n → ℝ} (hf : WindSmooth f)
    (x : State n) (k : Fin n) :
    component hn (fun z => f z.1) x (some (.inl k)) = windGradient hn f x.val.1 k := by
  let y := representative (originIndex hn) x.val.1
  have h : ContDiff ℝ 1 (f ∘ project) := hf
  have hv : HasDerivAt (fun s : ℝ => y + s • ray k) (ray k) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const (ray k)).const_add y
  have he := ((h.differentiable le_rfl _).hasFDerivAt.comp_hasDerivAt 0 hv).deriv
  simp only [Function.comp_def,zero_smul,add_zero] at he
  exact he

theorem windPlateau_energy (hn : 3 ≤ n) {ρ : ℝ} (hm : 0 < margin ρ) (i : Fin n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, windEnergy hn T (windPlateau ρ i) ≤
      ENNReal.ofReal C * maxwellMeasure hn T (angularEvent (seam n ρ)) := by
  choose B _ hb using (fun k => phase_entry_bound hn ρ i (some (.inl k)))
  let C := ∑ k, (B k)^2
  let S := angularEvent (seam n ρ)
  refine ⟨C,sum_nonneg fun _ _ => sq_nonneg _,fun T => ?_⟩
  have he (k : Fin n) (x : State n) :
      windGradient hn (windPlateau ρ i) x.val.1 k = component hn (plateau ρ i) x (some (.inl k)) :=
    (wind_component hn (windPlateau_smooth ρ i) x k).symm
  rw [windEnergy,windObservable,← setLIntegral_const,← lintegral_indicator (event_meas (seam_meas n ρ))]
  refine lintegral_mono fun x => ?_
  by_cases hx : x ∈ S
  · rw [Set.indicator_of_mem hx]
    refine ENNReal.ofReal_le_ofReal (sum_le_sum fun k _ => ?_)
    rw [he,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb k x) 2
  rw [Set.indicator_of_not_mem hx]
  simp only [windFee,lengthSq,he,plateau_flat hn hm i _ x hx]
  simp

theorem windPlateau_osc (hn : 3 ≤ n) {T ρ r : ℝ} (ht : 0 < T) (hp : 0 < ρ) (hr : ρ < 1/2)
    (hs : n*r^2 < ρ^2/2) {i j : Fin n} (hij : i ≠ j) :
    (maxwellMeasure hn T (well r i))^2 ≤ windOsc hn T (windPlateau ρ i) := by
  let μ := maxwellMeasure hn T
  let f := windPlateau ρ i
  have h (k : Fin n) (x : State n) (hx : x ∈ well r k) :
      f x.val.1 = if k=i then 1 else 0 :=
    plateau_value (margin_pos hp hr) i k (x.val.1,0) (well_bright hp hr hs k hx)
  have hi (x : State n) (hx : x ∈ well r i) :
      μ (well r j) ≤ ∫⁻ y, windDiff f x.val.1 y.val.1 ∂μ := by
    calc
      _ = ∫⁻ _ in well r j, (1:ℝ≥0∞) ∂μ := by simp
      _ ≤ ∫⁻ y in well r j, windDiff f x.val.1 y.val.1 ∂μ := by
        refine setLIntegral_mono' (well_meas hn r j) fun y hy => ?_
        simp [windDiff,h i x hx,h j y hy,hij.symm]
      _ ≤ _ := setLIntegral_le_lintegral _ _
  calc
    _ = ∫⁻ _ in well r i, μ (well r j) ∂μ := by
      rw [setLIntegral_const,sq]
      unfold μ
      rw [well_mass_eq hn ht r j i]
    _ ≤ ∫⁻ x in well r i, ∫⁻ y, windDiff f x.val.1 y.val.1 ∂μ ∂μ :=
      setLIntegral_mono' (well_meas hn r i) hi
    _ ≤ _ := setLIntegral_le_lintegral _ _

end Roots
end MaxwellNetwork
