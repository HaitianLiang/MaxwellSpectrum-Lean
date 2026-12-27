import ArcProfile

/-! Flat reference integral on the zero-sum lift. Only translations within that hyperplane are used. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree

open Pair.Rotating Regularity


def arcFlat (n : ℕ) (t : ℝ) := (angleLaw n t).withDensity (fun x => (radial t x)⁻¹)

theorem arc_translate {t : ℝ} (ht : 0 < t) {r : Coord n} (hr : ∑ i, r i = 0)
    {f : Coord n → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ d, f (d+r) ∂arcFlat n t) = ∫⁻ d, f d ∂arcFlat n t := by
  let g (x : Coord n) := (radial t (x-r))⁻¹*((radial t x)⁻¹*f x)
  have hg : Measurable g := (((radial_meas _).comp (measurable_id.sub_const r)).inv).mul
    ((radial_meas _).inv.mul hf)
  have he (x) : radial t (x+r)*g (x+r) = (radial t x)⁻¹*f (x+r) := by
    unfold g
    rw [add_sub_cancel_right,mul_left_comm,← mul_assoc (radial t (x+r)),
      ENNReal.mul_inv_cancel (radial_pos _ _).ne' ENNReal.ofReal_ne_top,one_mul]
  have he' (x) : radial t (x-r)*g x = (radial t x)⁻¹*f x := by
    unfold g
    rw [← mul_assoc,ENNReal.mul_inv_cancel (radial_pos _ _).ne' ENNReal.ofReal_ne_top,one_mul]
  rw [arcFlat,lintegral_withDensity_eq_lintegral_mul _ (radial_meas _).inv
    (show Measurable (fun x => f (x+r)) from hf.comp (measurable_id.add_const r)),lintegral_withDensity_eq_lintegral_mul _ (radial_meas _).inv hf]
  simpa only [he,he',Pi.mul_apply,Function.comp_apply,id_eq] using angle_translate ht hr hg

def arcFlow (hn : 3 ≤ n) (s : ℝ) (u : Dir n) (x : Full n) :=
  quotientPoint (runField (liftState hn x) s u)

theorem arc_flow_lift (hn : 3 ≤ n) (s : ℝ) (u : Dir n) (x : Cover n) :
    arcFlow hn s u (quotientPoint x) = quotientPoint (runField x s u) :=
  run_respects (liftState_spec hn (quotientPoint x)) _ _

theorem arc_run_add (x : Cover n) (s r : ℝ) (u : Dir n) :
    runField (runField x s u) r u = runField x (s+r) u := by
  cases u <;> simp [runField,add_smul,add_assoc]

theorem arc_flow_add (hn : 3 ≤ n) (s r : ℝ) (u : Dir n) (x : Full n) :
    arcFlow hn r u (arcFlow hn s u x) = arcFlow hn (s+r) u x := by
  change arcFlow hn r u (quotientPoint (runField (liftState hn x) s u)) = _
  rw [arc_flow_lift,arc_run_add];rfl

theorem arc_flow_zero (hn : 3 ≤ n) (u : Dir n) (x : Full n) :
    arcFlow hn 0 u x = x := by
  rw [arcFlow,show runField (liftState hn x) 0 u = liftState hn x from
    by cases u <;> simp [runField],liftState_spec]

theorem arc_run_cont (u : Dir n) : Continuous (fun p : Cover n × ℝ => runField p.1 p.2 u) := by
  have hc (j : Fin n) : Continuous (field (0,axis j)) := by
    apply continuous_pi;intro i;unfold field;fun_prop
  cases u <;> simp only [runField] <;> fun_prop

theorem arc_flow_meas (hn : 3 ≤ n) (s : ℝ) (u : Dir n) :
    Measurable (arcFlow hn s u) :=
  (show Measurable (quotientPoint (n := n)) from
    (project_meas.comp measurable_fst).prodMk measurable_snd).comp
    ((arc_run_cont u).measurable.comp ((liftState_meas hn).prodMk measurable_const))

def arcIntegral (t : ℝ) (i : Coord n) (g : Cover n → ℝ≥0∞) :=
  ∫⁻ x, ∫⁻ q, g (x+i,q) ∂volume ∂arcFlat n t

theorem arc_invariant {t : ℝ} (ht : 0 < t) {g : Cover n → ℝ≥0∞} (hg : Measurable g)
    (i : Coord n) (s : ℝ) (u : Dir n) :
    arcIntegral t i (fun x => g (runField x s u)) = arcIntegral t i g := by
  unfold arcIntegral
  cases u with
  | inl j =>
    have hm : Measurable (fun x => ∫⁻ q, g (x+i,q)) :=
      (hg.comp ((measurable_fst.add_const i).prodMk measurable_snd)).lintegral_prod_right'
    have he : ∑ k, (s • ray j) k = 0 := by simp [← mul_sum,ray_sum]
    simp only [runField,add_right_comm _ i]
    exact arc_translate ht he hm
  | inr j =>
    exact lintegral_congr fun x => lintegral_add_right_eq_self (fun q => g (x+i,q))
      (s • field (0,axis j) (x+i))

end Roots
end MaxwellNetwork
