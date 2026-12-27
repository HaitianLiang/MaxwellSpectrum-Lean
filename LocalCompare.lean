import CylinderCost

/-! Four horizontal segments yield local equicontinuity of the scaled log density. -/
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

def forward (x y : Pose) (δ : ℝ) :=
  ((y.1-x.1)*sin (x.2.2+δ)-(y.2.1-x.2.1)*cos (x.2.2+δ))/sin δ

def lateral (x y : Pose) (δ : ℝ) :=
  ((y.2.1-x.2.1)*cos x.2.2-(y.1-x.1)*sin x.2.2)/sin δ

def route (H : ℝ) (x y : Pose) (δ : ℝ) :=
  let x₁ := travel x 0 (forward x y δ)
  let x₂ := travel x₁ 1 δ
  let x₃ := travel x₂ 0 (lateral x y δ)
  fare H x (forward x y δ) + fare H x₁ δ + fare H x₂ (lateral x y δ) +
    fare H x₃ (y.2.2-(x.2.2+δ))

theorem endpoint (x y : Pose) {δ : ℝ} (hd : sin δ ≠ 0) :
    travel (travel (travel (travel x 0 (forward x y δ)) 1 δ) 0 (lateral x y δ)) 1
      (y.2.2-(x.2.2+δ)) = y := by
  have h : sin (x.2.2+δ)*cos x.2.2-cos (x.2.2+δ)*sin x.2.2 = sin δ := by
    rw [← sin_sub,add_sub_cancel_left]
  ext <;> simp [travel,direction,forward,lateral]
  · field_simp
    linear_combination (y.1-x.1)*h
  · field_simp
    linear_combination (y.2.1-x.2.1)*h

variable {K : Kernel Pose} {p : Parameters K} {H : ℝ}

theorem route_cost (hs : Scores p H) (hH : 0 ≤ H) (x y : Pose) {δ : ℝ} (hd : sin δ ≠ 0) :
    |action p y - action p x| ≤ route H x y δ := by
  let a := forward x y δ
  let b := lateral x y δ
  let c := y.2.2-(x.2.2+δ)
  let x₁ := travel x 0 a
  let x₂ := travel x₁ 1 δ
  let x₃ := travel x₂ 0 b
  have h₁ := travel_cost hs hH x 0 a
  have h₂ := travel_cost hs hH x₁ 1 δ
  have h₃ := travel_cost hs hH x₂ 0 b
  have h₄ := travel_cost hs hH x₃ 1 c
  rw [show travel x₃ 1 c = y from endpoint x y hd] at h₄
  rw [abs_le] at h₁ h₂ h₃ h₄ ⊢
  change -(fare H x a + fare H x₁ δ + fare H x₂ b + fare H x₃ c) ≤ action p y - action p x ∧ action p y - action p x ≤
    fare H x a + fare H x₁ δ + fare H x₂ b + fare H x₃ c
  constructor <;> linarith only [h₁,h₂,h₃,h₄]

theorem route_cont (H : ℝ) (x : Pose) (δ : ℝ) : Continuous (fun y => route H x y δ) := by
  have h₁ : Continuous (fun y => forward x y δ) := by unfold forward; fun_prop
  have h₂ : Continuous (fun y => lateral x y δ) := by unfold lateral; fun_prop
  have h₃ : Continuous (fun t => travel x 0 t) := by unfold travel; fun_prop
  have ht (i : Fin 2) : Continuous (direction i) := direction_continuous i
  have hm {f : Pose → Pose} {g : Pose → ℝ} (hf : Continuous f) (hg : Continuous g) (i : Fin 2) :
      Continuous (fun y => travel (f y) i (g y)) :=
    hf.add (hg.smul ((ht i).comp hf))
  have hc := h₃.comp h₁
  have hb := hm hc (continuous_const (y := δ)) 1
  have ha := hm hb h₂ 0
  have hF {f : Pose → Pose} {g : Pose → ℝ} (hf : Continuous f) (hg : Continuous g) :
      Continuous (fun y => fare H (f y) (g y)) := by
    have hs := c_size.continuous.comp hf
    unfold fare
    exact hg.abs.mul (continuous_const.mul ((continuous_const.mul hs).add
      (continuous_const.mul (hg.pow 2))).sqrt)
  exact (((hF continuous_const h₁).add (hF hc continuous_const)).add (hF hb h₂)).add
    (hF ha (continuous_snd.snd.sub continuous_const))

theorem route_loop (H : ℝ) (x : Pose) (δ : ℝ) :
    route H x x δ = 2*fare H x δ := by
  have he : x.2.2-(x.2.2+δ) = -δ := by ring
  simp only [route,he,forward,lateral,sub_self,zero_mul,sub_zero,zero_div]
  simp [travel,direction,fare,size]
  ring

theorem uniform_compare (H : ℝ) (hH : 0 ≤ H) (x : Pose) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ y in 𝓝 x, ∀ {K : Kernel Pose} (p : Parameters K), Scores p H →
      |action p y-action p x| < ε := by
  have hc : Continuous (fun δ => 2*fare H x δ) := by unfold fare; fun_prop
  have hi : ∀ᶠ δ in 𝓝[>] (0:ℝ), 2*fare H x δ < ε :=
    ((hc.tendsto _).eventually (gt_mem_nhds (by simpa [fare] using he :
      2*fare H x 0 < ε))).filter_mono nhdsWithin_le_nhds
  have ht₁ : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ := self_mem_nhdsWithin
  have ht₂ : ∀ᶠ δ in 𝓝[>] (0:ℝ), δ < π := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds pi_pos)
  obtain ⟨δ,hδ,h₁,h₂⟩ := (hi.and (ht₁.and ht₂)).exists
  have hd : sin δ ≠ 0 := (sin_pos_of_pos_of_lt_pi h₁ h₂).ne'
  rw [← route_loop] at hδ
  filter_upwards [((route_cont H x δ).tendsto x).eventually (gt_mem_nhds hδ)] with y hy
  intro K p hs
  exact (route_cost hs hH x y hd).trans_lt hy

end Trial
end Lift
end Vision
end BridgeSpectrum
