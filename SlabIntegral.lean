import SlabBound

/-! Integrated lower bound in terms of scalar conductance and the existing local variance error. -/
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

open Radial
variable {K : Kernel Pose} {p : Parameters K} (S : Strips p)
    (f : smooth) (u v : ℝ) (hK : SmoothKernel K) {τ δ : ℝ}

def Strips.windows (τ : ℝ) : Prop := ∀ q,
    separated p q (S.w q) τ S.a S.b false ∧ separated p q (S.v q) τ S.c S.d true

include hK

theorem Strips.both_windows (ht : 0 ≤ τ) (hδ : 0 < δ) (h : S.windows τ)
    {q : Point} (hi : IntegrableOn (fun x => slabCost p f u v (pose q x)) (Ico 0 π)) :
    δ*(u-v)^2*(S.w q+S.v q) ≤ δ*(1+δ)*lineEnergy p f q +
      (8*(1+δ)*τ)*alongCost p f u v q := by
  have h₁ := strip_slab p f u v hK hi ht hδ S.first (S.positive q).1 (S.small q).1 (h q).1
  have h₂ := strip_slab p f u v hK hi ht hδ S.second (S.positive q).2 (S.small q).2 (h q).2
  let E := fun x => vEnergy p f (pose q x)
  have hc : Continuous E := (vertical_cont p f hK).comp (pose_cont q)
  have hper : Function.Periodic E π := by
    intro x
    have hh : p.density (pose q (x+π)) = p.density (pose q x) := (p.weight hK).period (pose q x)
    simp only [E,vEnergy,vertical_period,hh]
  have hpos (x : ℝ) : 0 ≤ E x := mul_nonneg (p.density_pos _).le (sq_nonneg _)
  have hadd (x y z : ℝ) : (∫ t in x..y, E t) + (∫ t in y..z, E t) = ∫ t in x..z, E t :=
    intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)
  have he : lineEnergy p f q = ∫ x in S.a..S.a+π, E x := by
    rw [hper.intervalIntegral_add_eq S.a 0,zero_add,intervalIntegral.integral_of_le pi_pos.le,
      ← integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ico]
    rfl
  have hZ : (∫ x in S.a..S.b, E x) + (∫ x in S.c..S.d, E x) ≤ lineEnergy p f q := by
    rw [he,← hadd S.a S.d (S.a+π),← hadd S.a S.c S.d,← hadd S.a S.b S.c]
    exact le_trans (add_le_add (le_add_of_nonneg_right
      (intervalIntegral.integral_nonneg S.apart (fun x _ => hpos x))) le_rfl)
        (le_add_of_nonneg_right (intervalIntegral.integral_nonneg S.period (fun x _ => hpos x)))
  linear_combination h₁ + h₂ + δ*(1+δ)*hZ

def allowance (p : Parameters K) (δ s : ℝ) := δ^2/(2*exp (s/p.T))

theorem Strips.lower (hvol : K.vol = (volume : Measure Pose).restrict fundamental)
    (hδ : 0 < δ) (hu : δ ≤ 1/2) {s : ℝ} (h : S.windows (allowance p δ s))
    (hC : (1-δ)*p.data.gate ≤ S.conductance)
    (hc : squareOn outsideᶜ ((frame hvol hK p).eval f -
        coarse p.law (sector_measurable p.angle) u v) ≤ exp (s/p.T)/4 * dirichlet p f) :
    p.data.gate*(u-v)^2 ≤ (1+7*δ)*dirichlet p f := by
  let τ := allowance p δ s
  have ht : 0 ≤ τ := by unfold τ allowance; positivity
  obtain ⟨hl,he⟩ := plane_energy p f hK
  obtain ⟨hi,hi',ha⟩ := slab_plane p f u v hK
  have hL : (∫ q, lineEnergy p f q) ≤ dirichlet p f := by
    have hE : (∫ z, vEnergy p f z ∂base) = ∫ z, (differentiate 1 f.val z)^2 ∂p.law :=
      (p.integrate hvol _).symm
    rw [he,hE,dirichlet,Fin.sum_univ_two]
    exact le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _)
  have hh := integral_mono_ae (S.mass.const_mul (δ*(u-v)^2))
    ((hl.const_mul (δ*(1+δ))).add (hi.const_mul (8*(1+δ)*τ)))
    (ha.mono fun _ hx => S.both_windows f u v hK ht hδ h hx)
  rw [integral_add' (hl.const_mul _) (hi.const_mul _),integral_const_mul,integral_const_mul,
    integral_const_mul,hi',cost_square p f u v hvol hK] at hh
  have hG := mul_le_mul_of_nonneg_left hc (show 0 ≤ 8*(1+δ)*τ by positivity)
  have hnum : (8*(1+δ)*τ)*(exp (s/p.T)/4 * dirichlet p f) =
      (1+δ)*δ^2*dirichlet p f := by
    unfold τ allowance
    field_simp; ring
  rw [hnum] at hG
  have hE : 0 ≤ dirichlet p f := Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  have hmain : (1-δ)*(p.data.gate*(u-v)^2) ≤ (1+δ)^2*dirichlet p f := by
    apply le_of_mul_le_mul_left _ hδ
    unfold Strips.conductance at hC
    linear_combination hh + (δ*(u-v)^2)*hC + δ*(1+δ)*hL + hG
  have hnum' : (1+δ)^2 ≤ (1-δ)*(1+7*δ) := by
    nlinarith only [mul_nonneg hδ.le (sub_nonneg.mpr hu)]
  apply le_of_mul_le_mul_left _ (show 0 < 1-δ by linarith)
  rw [← mul_assoc (1-δ) (1+7*δ)]
  exact hmain.trans (mul_le_mul_of_nonneg_right hnum' hE)

end Trial
end Lift
end Vision
end BridgeSpectrum
