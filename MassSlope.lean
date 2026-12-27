import MassChannel

/-! Horizontal line energy along a passage between any two different labels, including the quotient representative change. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


def raySlope (hn : 3 ≤ n) (f : Full n → ℝ) (i : Fin n) (z : Full n) :=
  liftedEntry f (liftState hn z) (some (.inl i))

theorem raySlope_lift (hn : 3 ≤ n) {f : Full n → ℝ} (hf : testClass f)
    (i : Fin n) (z : Cover n) :
    raySlope hn f i (quotientPoint z) = liftedEntry f z (some (.inl i)) := by
  have h (x : Cover n) :
      deriv (fun s => f (quotientPoint (runField x s (.inl i)))) 0 =
        liftedEntry f x (some (.inl i)) := by
    have hh : HasDerivAt (fun s : ℝ => x + s • tangent x (.inl i)) (tangent x (.inl i)) 0 := by
      simpa using (((hasDerivAt_id' (0:ℝ)).smul_const (tangent x (.inl i))).const_add x)
    have hd := ((hf.1.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 hh).deriv
    simp only [run_line,liftedEntry]
    simpa only [Function.comp_def,zero_smul,add_zero] using hd
  unfold raySlope
  rw [← h,← h]
  simp_rw [run_respects (liftState_spec hn (quotientPoint z))]

def slopeFee (hn : 3 ≤ n) (f : Full n → ℝ) (i : Fin n) (z : Full n) :=
  ENNReal.ofReal ((raySlope hn f i z)^2)

theorem slope_meas (hn : 3 ≤ n) {f : Full n → ℝ} (hf : testClass f) (i : Fin n) :
    Measurable (slopeFee hn f i) :=
  (((entry_cont hf (some (.inl i))).measurable.comp (liftState_meas hn)).pow_const
    (2:ℕ)).ennreal_ofReal

theorem slope_fee (hn : 3 ≤ n) {T : ℝ} (ht : 0 < T) {f : Full n → ℝ} (hf : testClass f)
    (i : Fin n) :
    (∫⁻ x, slopeFee hn f i x.val ∂maxwellMeasure hn T) ≤ ENNReal.ofReal (physicalEnergy hn T f) := by
  have h := (entry_mem hn ht hf (some (.inl i))).integrable_sq
  have he (x : State n) : slopeFee hn f i x.val = ENNReal.ofReal (component hn f x (some (.inl i)) ^ 2) := by
    rw [lifted_eq hn hf]; rfl
  simp_rw [he]
  rw [← ofReal_integral_eq_lintegral_ofReal h (ae_of_all _ fun x => sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  unfold physicalEnergy
  exact single_le_sum (f := fun u => ∫ x, component hn f x (some u) ^ 2 ∂maxwellMeasure hn T)
    (fun u _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ (Sum.inl i : Dir n))

def passage (i j : Fin n) (x : Coord n) (q : Space n) (s : ℝ) : Cover n :=
  (x + route i j s,q)

theorem passage_deriv {f : Full n → ℝ} (hf : testClass f) (i j : Fin n)
    (x : Coord n) (q : Space n) (s : ℝ) :
    HasDerivAt (fun t => f (quotientPoint (passage i j x q t)))
      ((liftedEntry f (passage i j x q s) (some (.inl j)) -
        liftedEntry f (passage i j x q s) (some (.inl i))) / 2) s := by
  let b : Cover n := (x+halfRay i,q)
  let v : Cover n := (halfRay j-halfRay i,0)
  have he : passage i j x q = (fun t => b + t • v) := by
    ext t <;> simp [passage,route,b,v,add_assoc]
  have h : HasDerivAt (passage i j x q) v s := by
    rw [he]
    simpa using (((hasDerivAt_id' s).smul_const v).const_add b)
  have hd := (hf.1.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s h
  have hv : v = (1/2:ℝ) • (tangent (passage i j x q s) (.inl j) -
      tangent (passage i j x q s) (.inl i)) := by
    ext <;> simp [v,tangent,halfRay,smul_sub]
  rw [hv,map_smul,map_sub,smul_eq_mul,one_div,inv_mul_eq_div] at hd
  exact hd

end Roots
end MaxwellNetwork
