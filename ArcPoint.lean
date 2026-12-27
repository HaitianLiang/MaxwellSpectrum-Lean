import ArcEstimate

/-! The two horizontal tests recover each transverse spatial derivative with a uniform cost. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree

open Pair.Rotating Regularity


def arcAction (hn : 3 ≤ n) (L : ℝ) (f : Full n → ℝ) (i : Fin n) (z : Full n) :=
  arcForm hn L (.inl i) (arcF f) (arcH hn L i (.inr i) f) z +
  arcForm hn L (.inr i) (arcF f) (arcH hn (-L) i (.inl i) f) z

def arcSquare (hn : 3 ≤ n) (f : Full n → ℝ) (i : Fin n) (z : Full n) :=
  arcD hn (.inl i) f z ^ 2 + arcD hn (.inr i) f z ^ 2

theorem arc_point (hn : 3 ≤ n) {f : Full n → ℝ} (hf : testClass f) {L : ℝ} (hl : 1 ≤ L)
    (x : Cover n) (i : Fin n) :
    let z := quotientPoint x
    arcAction hn L f i z + arcOmega n*L*(2*arcW z^2*f z*
      (arcA x i*arcD hn (.inr i) f z+arcB x i*arcY f x i)) ≤
    arcOmega n*L*(16*f z^2+16*L*arcSquare hn f i z) := by
  dsimp only
  rw [arcAction,arcForm,arcForm,arc_F_diff hn hf _ _ (arc_w_v hn x i),
    arc_F_diff hn hf _ _ (arc_w_x hn x i),
    arc_H_diff hn hf _ _ _ _ _ (arc_w_v hn x i) (arc_cross_v hn x i),
    arc_H_diff hn hf _ _ _ _ _ (arc_w_x hn x i) (arc_cross_x hn x i),
    arcF,arcH,arcH,arc_cross_lift]
  obtain ⟨ha,hb⟩ := arc_size_frame hn x i
  exact arc_estimate (f := f (quotientPoint x)) (x := arcD hn (.inr i) f (quotientPoint x))
    (v := arcD hn (.inl i) f (quotientPoint x)) (arcOmega_ge hn) hl (pulseSize_ge hn x.2)
    (arc_w_square hn (quotientPoint x)) ha hb (arc_bracket hn hf x i)

theorem arc_euler_point (hn : 3 ≤ n) {f : Full n → ℝ} (hf : testClass f) (x : Cover n) :
    pulseVelocity (pulseDiv f) 1 x ≤
      2*arcW (quotientPoint x)^2*f (quotientPoint x)*fderiv ℝ (f ∘ quotientPoint) x (0,x.2) := by
  let p := spatialSq x.2
  let R := pulseSize x.2
  let F := f (quotientPoint x)
  let D := fderiv ℝ (f ∘ quotientPoint) x (0,x.2)
  have hr : 0 < R := zero_lt_one.trans_le (pulseSize_ge hn x.2)
  have hp : 0 ≤ p := (sq_nonneg _).trans (spatial_sq_bound hn _)
  have hx : pulseRay 1 x = x := by simp [pulseRay]
  have hd : HasDerivAt (fun a => pulseRay a x) (0,x.2) 1 := by
    simpa only [one_smul] using
      (hasDerivAt_const (1:ℝ) x.1).prodMk ((hasDerivAt_id' (1:ℝ)).smul_const x.2)
  have hf' : HasDerivAt (fun a => f (quotientPoint (pulseRay a x))) D 1 :=
    (hf.1.differentiable (by simp) x).hasFDerivAt.comp_hasDerivAt_of_eq 1 hd hx.symm
  have he : HasDerivAt (fun a : ℝ => 1+a^2*p) (2*p) 1 := by
    simpa using ((((hasDerivAt_id' (1:ℝ)).pow 2).mul_const p).const_add 1)
  have h : 1+(1:ℝ)^2*p ≠ 0 := by simpa only [one_pow,one_mul] using (show 1+p ≠ 0 by positivity)
  have hy := ((hf'.pow 2).div he h).deriv
  simp only [hx,one_pow,one_mul,Nat.cast_ofNat,show 2-1=(1:ℕ) by rfl,pow_one] at hy
  have ht : pulseVelocity (pulseDiv f) 1 x = (2*F*D*R-F^2*(2*p))/R^2 := by
    have hh := ((pulse_div_test hn hf).1.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 1 hd
    refine hh.deriv.symm.trans ?_
    simp only [Function.comp_def,pulseDiv,quotientPoint,pulseRay,pulseSize,pulse_size_scale]
    exact hy
  rw [ht,arcW,inv_pow,sq_sqrt (show 0 ≤ pulseSize (quotientPoint x).2 from hr.le)]
  change _ ≤ 2*R⁻¹*F*D
  rw [div_le_iff₀ (by positivity),show 2*R⁻¹*F*D*R^2=2*F*D*R by field_simp;ring]
  exact sub_le_self _ (by positivity)

theorem arc_sum_point (hn : 3 ≤ n) {f : Full n → ℝ} (hf : testClass f) {L : ℝ} (hl : 1 ≤ L)
    (z : Full n) :
    (∑ i, arcAction hn L f i z) + arcOmega n*L*pulseVelocity (pulseDiv f) 1 (liftState hn z) ≤
    arcOmega n*L*(n*(16*f z^2)+16*L*(∑ i, arcSquare hn f i z)) := by
  let x := liftState hn z
  have he : quotientPoint x = z := liftState_spec hn _
  have h := sum_le_sum (s := Finset.univ) (fun i _ => arc_point hn hf hl x i)
  rw [sum_add_distrib,← mul_sum,← mul_sum,arc_resolve_deriv hn hf,← mul_sum,
    sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum,he] at h
  have ha := arc_euler_point hn hf x
  rw [he] at ha
  have hk : 0 < arcOmega n := by linarith [arcOmega_ge hn]
  have hl' : 0 < L := by linarith
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ arcOmega n*L))).trans h

end Roots
end MaxwellNetwork
