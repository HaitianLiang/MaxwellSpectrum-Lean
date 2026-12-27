import Bracket

/-! Explicit horizontalization of a planar radial divergence. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology
namespace BridgeSpectrum
namespace Vision
namespace Lift
open Pair.Rotating

namespace Radial

def transverse (g : Pose → ℝ) (x : Pose) := across x * g x
def first (g : Pose → ℝ) (x : Pose) := along x * g x - differentiate 1 (transverse g) x
def second (g : Pose → ℝ) := differentiate 0 (transverse g)

variable {g : Pose → ℝ} (hg : ContDiff ℝ 2 g)
include hg

theorem regular_components : ContDiff ℝ 1 (first g) ∧ ContDiff ℝ 1 (second g) := by
  have hd (i : Fin 2) : ContDiff ℝ 1 (differentiate i (transverse g)) :=
    ((c_across.mul hg).fderiv_right (by norm_num)).clm_apply ((c_direction i).of_le (by norm_num))
  exact ⟨((c_along.mul hg).of_le (by norm_num)).sub (hd 1),hd 0⟩

theorem first_eq (x : Pose) :
    first g x = 2*along x*g x - across x*differentiate 1 g x := by
  unfold first transverse
  rw [differentiate_mul (c_across.of_le (by norm_num)) (hg.of_le (by norm_num)),
    (basic_derivatives x).2.2.2]
  ring

theorem second_eq (x : Pose) :
    second g x = across x*differentiate 0 g x := by
  unfold second transverse
  rw [differentiate_mul (c_across.of_le (by norm_num)) (hg.of_le (by norm_num)),
    (basic_derivatives x).2.2.1,mul_zero,add_zero]

theorem second_period (hp : ∀ x, g (translate x) = g x) (x : Pose) :
    second g (translate x) = second g x := by
  have he : fderiv ℝ g (translate x) = fderiv ℝ g x := by
    have ht : translate = fun z => z + ((0,0,π) : Pose) := by
      ext <;> simp [translate]
    have hid : g ∘ translate = g := funext hp
    have hb : DifferentiableAt ℝ translate x := by rw [ht]; fun_prop
    have hz := fderiv_comp x (hg.differentiable (by norm_num) (translate x)) hb
    rw [hid] at hz
    have ht' : fderiv ℝ translate x = ContinuousLinearMap.id ℝ Pose := by
      rw [ht,fderiv_add_const]; exact fderiv_id
    rw [ht',ContinuousLinearMap.comp_id] at hz
    exact hz.symm
  have ht : across (translate x) = -across x := by
    simp only [across,translate,sin_add_pi,cos_add_pi]; ring
  rw [second_eq hg,second_eq hg,ht,differentiate,differentiate,he,(turn x).1,map_neg,neg_mul_neg]

theorem divergence_eq (x : Pose) :
    differentiate 0 (first g) x + differentiate 1 (second g) x =
      2*g x + fderiv ℝ g x (ray x) := by
  have hB : ContDiff ℝ 2 (transverse g) := c_across.mul hg
  have hV : ContDiff ℝ 1 (differentiate 1 (transverse g)) :=
    (hB.fderiv_right (by norm_num)).clm_apply ((c_direction 1).of_le (by norm_num))
  have hd : differentiate 0 (first g) x =
      differentiate 0 (fun z => along z*g z) x - differentiate 0 (differentiate 1 (transverse g)) x := by
    change fderiv ℝ (fun z => along z*g z - differentiate 1 (transverse g) z) x (direction 0 x) = _
    rw [fderiv_sub ((c_along.mul hg).differentiable (by norm_num) x) (hV.differentiable le_rfl x)]
    rfl
  have hy : fderiv ℝ (transverse g) x (Y x) = across x*fderiv ℝ g x (Y x)+g x := by
    unfold transverse
    rw [fderiv_mul (c_across.differentiable (by norm_num) x) (hg.differentiable (by norm_num) x)]
    change across x*fderiv ℝ g x (Y x)+g x*fderiv ℝ across x (Y x) = _
    rw [(basic_derivatives x).2.1,mul_one]
  rw [hd,second,sub_add_eq_add_sub,add_sub_assoc,bracket hB x,hy,
    differentiate_mul (c_along.of_le (by norm_num)) (hg.of_le (by norm_num)),
    (basic_derivatives x).1,← radial_frame x,map_add,map_smul,map_smul]
  simp only [smul_eq_mul,differentiate]
  ring

end Radial

end Lift
end Vision
end BridgeSpectrum

