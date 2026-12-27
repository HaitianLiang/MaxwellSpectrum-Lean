import ArcSector

/-! Exact rewriting of the full probability law with a translation-invariant reference integral in each winding sector. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree

open Pair.Rotating Regularity


theorem arc_integral_add {g h : Cover n → ℝ≥0∞} (hg : Measurable g) (t : ℝ) (i : Coord n) :
    arcIntegral t i (fun x => g x+h x) = arcIntegral t i g + arcIntegral t i h := by
  have hm (x : Coord n) : Measurable (fun q => g (x+i,q)) :=
    hg.comp (measurable_const.prodMk measurable_id)
  have hx : Measurable (fun x => ∫⁻ q, g (x+i,q)) :=
    (hg.comp ((measurable_fst.add_const i).prodMk measurable_snd)).lintegral_prod_right'
  unfold arcIntegral
  simp_rw [lintegral_add_left (hm _)]
  exact lintegral_add_left hx _

def arcLift (hn : 3 ≤ n) (t : ℝ) (e : Coord n) (g : Full n → ℝ≥0∞) (x : Cover n) :=
  arcDensity hn t e x*g (quotientPoint x)

theorem arc_lift_meas (hn : 3 ≤ n) (t : ℝ) (e : Coord n) {g : Full n → ℝ≥0∞} (hg : Measurable g) :
    Measurable (arcLift hn t e g) := (arc_density_meas hn _ _).mul
      (hg.comp ((project_meas.comp measurable_fst).prodMk measurable_snd))

theorem arc_unfold (hn : 3 ≤ n) (t : ℝ) (e : Coord n) {g : Full n → ℝ≥0∞} (hg : Measurable g) :
    pulseCloud t (halfway e) (pulseMarg hn t e g) =
    arcIntegral t (halfway e) (arcLift hn t e g) := by
  have hx : Measurable (fun x => ∫⁻ q, arcLift hn t e g (x+halfway e,q)) :=
    ((arc_lift_meas hn _ _ hg).comp ((measurable_fst.add_const (halfway e)).prodMk
      measurable_snd)).lintegral_prod_right'
  rw [pulseCloud,arcIntegral,arcFlat,lintegral_withDensity_eq_lintegral_mul _ (radial_meas _).inv hx]
  refine lintegral_congr fun x => ?_
  simp only [Pi.mul_apply,arcLift,arcDensity,add_sub_cancel_right,mul_assoc]
  rw [lintegral_const_mul' _ _ (ENNReal.pow_lt_top (show radial t x < ⊤ from ENNReal.ofReal_lt_top)).ne,
    ← mul_assoc,sq,← mul_assoc,ENNReal.inv_mul_cancel (radial_pos _ _).ne'
    ENNReal.ofReal_ne_top,one_mul]
  rfl

theorem arc_compare (hn : 3 ≤ n) {T : ℝ} (ht : 0 < T)
    {f g h k : Full n → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (hh : Measurable h) (hk : Measurable k) (s : ℝ) (u : Dir n)
    (H : ∀ (e : Coord n) (x : Cover n), arcLift hn (T/2) e f x ≤
      arcLift hn (T/2) e g (runField x s u) + arcLift hn (T/2) e h (runField x (-s) u)
        + arcLift hn (T/2) e k x) :
    (∫⁻ z, f z.val ∂maxwellMeasure hn T) ≤
      ∫⁻ z, g z.val+h z.val+k z.val ∂maxwellMeasure hn T := by
  have hc (X : ℝ≥0∞) : (windMass hn T)⁻¹*(windMass hn T*X) = X := by
    rw [← mul_assoc,wind_cancel hn ht,one_mul]
  rw [← hc (∫⁻ z, f z.val ∂maxwellMeasure hn T),← hc (∫⁻ z, g z.val+h z.val+k z.val ∂maxwellMeasure hn T),
    pulse_mix hn ht hf,pulse_mix hn ht ((hg.add hh).add hk)]
  refine mul_le_mul_left' (ENNReal.tsum_le_tsum fun j => mul_le_mul_left' ?_ _) _
  let e := pulseEnd hn j
  let i := halfway e
  let G := arcLift hn (T/2) e g
  let J := arcLift hn (T/2) e h
  let L := arcLift hn (T/2) e k
  have mg : Measurable G := arc_lift_meas hn _ _ hg
  have mj : Measurable J := arc_lift_meas hn _ _ hh
  have mr (r : ℝ) : Measurable (fun x => runField x r u) :=
    (arc_run_cont u).measurable.comp (measurable_id.prodMk measurable_const)
  have mG : Measurable (fun x => G (runField x s u)) := mg.comp (mr s)
  have mJ : Measurable (fun x => J (runField x (-s) u)) := mj.comp (mr (-s))
  have he : arcLift hn (T/2) e (fun x => g x+h x+k x) = fun x => G x+J x+L x := by
    funext x;unfold G J L arcLift;rw [mul_add,mul_add]
  rw [arc_unfold hn _ _ hf,arc_unfold hn _ _ ((hg.add hh).add hk),he,
    arc_integral_add (mg.add mj),arc_integral_add mg,← arc_invariant (half_pos ht) mg i s u,
    ← arc_invariant (half_pos ht) mj i (-s) u,← arc_integral_add mG,
    ← arc_integral_add (mG.add mJ)]
  exact lintegral_mono fun x => lintegral_mono fun q => H e (x+i,q)

end Roots
end MaxwellNetwork
