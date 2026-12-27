import Poincare
import Phase

/-! The critical angular window for the projective tangent model.
This file separates the scalar limits from the analytic inputs. -/
noncomputable section
open Filter Real
open scoped Topology
namespace BridgeSpectrum
namespace Pair

def prD : ℝ := 1/4 - 1/π^2
def prK : ℝ := 2/(π*√prD)/√(1+1/(2*prD))
def prW : ℝ := 1/(2*π*√prD)
def prC : ℝ := 16*√(2*(π^2-4)/(π*(3*π^2-4)))

theorem prW_pos : 0 < prW := by
  have h : 4 < π^2 := by nlinarith [Real.pi_gt_three]
  have hd : 0 < prD := by
    unfold prD
    exact sub_pos.mpr ((div_lt_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith))
  unfold prW; positivity

def magnify (T : ℝ) := T^((3:ℝ)/2) * Real.exp (π^2/(8*T))

theorem window (p : Data) {r : ℝ} (hd : p.d = π/2-p.T*r) (he : p.e = π/2+p.T*r) :
    magnify p.T * p.sharp =
      √(2/π)*p.K*(Real.exp (-(π*r/2)-p.T*r^2/2)/p.Wp +
                     Real.exp (π*r/2-p.T*r^2/2)/p.Wm) := by
  have ht := p.t0
  have hd' : π^2/(8*p.T) + -(p.d^2)/(2*p.T) = π*r/2-p.T*r^2/2 := by
    rw [hd]; field_simp; ring
  have he' : π^2/(8*p.T) + -(p.e^2)/(2*p.T) = -(π*r/2)-p.T*r^2/2 := by
    rw [he]; field_simp; ring
  unfold magnify Data.sharp
  rw [← hd',← he',Real.exp_add,Real.exp_add]
  have hp := p.wp
  have hm := p.wm
  field_simp
  ring

theorem projective_profile (r : ℝ) :
    √(2/π)*(prK+prK)*(Real.exp (-(π*r/2))/prW + Real.exp (π*r/2)/prW) =
      prC * Real.cosh (π*r/2) := by
  have h : √(2/π) * (prK+prK) * (1/prW+1/prW) = prC :=
    SharpPhase.projective_constant
  rw [← h,Real.cosh_eq]
  ring

variable {ι : Type*} {l : Filter ι} {p : ι → Data} {r : ι → ℝ} {ρ : ℝ}

theorem profile_limit
    (ht : Tendsto (fun z => (p z).T) l (𝓝[>] (0:ℝ)))
    (hr : Tendsto r l (𝓝 ρ))
    (hde : ∀ᶠ z in l, (p z).d = π/2-(p z).T*r z ∧ (p z).e = π/2+(p z).T*r z)
    (hK : Tendsto (fun z => (p z).K) l (𝓝 (prK+prK)))
    (hp : Tendsto (fun z => (p z).Wp) l (𝓝 prW))
    (hm : Tendsto (fun z => (p z).Wm) l (𝓝 prW)) :
    Tendsto (fun z => magnify (p z).T * (p z).sharp) l (𝓝 (prC * Real.cosh (π*ρ/2))) := by
  have ht' := tendsto_nhdsWithin_iff.mp ht |>.1
  have hx := (hr.const_mul π).div_const 2
  have hy := (ht'.mul (hr.pow 2)).div_const 2
  rw [zero_mul,zero_div] at hy
  have h1 := (hx.neg.sub hy).rexp.div hp prW_pos.ne'
  have h2 := (hx.sub hy).rexp.div hm prW_pos.ne'
  rw [sub_zero] at h1 h2
  have h := (hK.const_mul (√(2/π))).mul (h1.add h2)
  rw [projective_profile] at h
  exact h.congr' (hde.mono fun z hz => (window (p z) hz.1 hz.2).symm)


theorem window_separation {s : ℝ} (hs : s < π^2/8)
    (ht : Tendsto (fun z => (p z).T) l (𝓝[>] (0:ℝ)))
    (hr : Tendsto r l (𝓝 ρ))
    (hde : ∀ᶠ z in l, (p z).d = π/2-(p z).T*r z ∧ (p z).e = π/2+(p z).T*r z)
    (hK : Tendsto (fun z => (p z).K) l (𝓝 (prK+prK)))
    (hp : Tendsto (fun z => (p z).Wp) l (𝓝 prW))
    (hm : Tendsto (fun z => (p z).Wm) l (𝓝 prW)) :
    Tendsto (fun z => Real.exp (s/(p z).T)*(p z).sharp) l (𝓝 0) := by
  obtain ⟨A,ha,ha'⟩ := exists_between hs
  obtain ⟨C,hc⟩ := exists_gt ((prK+prK)/prW)
  have ht' := tendsto_nhdsWithin_iff.mp ht |>.1
  have hx := ht'.mul hr
  rw [zero_mul] at hx
  have hd := ((hx.const_sub (π/2)).pow 2).div_const 2
  have he := ((hx.const_add (π/2)).pow 2).div_const 2
  rw [sub_zero,show (π/2)^2/2 = π^2/8 by ring] at hd
  rw [add_zero,show (π/2)^2/2 = π^2/8 by ring] at he
  apply scale_separation (C := C) ha ht
  filter_upwards [hd.eventually (le_mem_nhds ha'),he.eventually (le_mem_nhds ha'),hde,
    (hK.div hp prW_pos.ne').eventually (ge_mem_nhds hc),
    (hK.div hm prW_pos.ne').eventually (ge_mem_nhds hc)] with z h₁ h₂ hz h₃ h₄
  rw [hz.1,hz.2]
  exact ⟨h₁,h₂,h₃,h₄⟩

variable {D H : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Conditional output in the projective window. Analytic hypotheses are
visible in the type. In particular none of them asserts a spectral limit. -/
theorem projective_limit {s : ℝ} {L : ι → D →L[ℝ] H} {δ : ι → ℝ}
    (hs : s < π^2/8)
    (ht : Tendsto (fun z => (p z).T) l (𝓝[>] (0:ℝ)))
    (hr : Tendsto r l (𝓝 ρ))
    (hde : ∀ᶠ z in l, (p z).d = π/2-(p z).T*r z ∧ (p z).e = π/2+(p z).T*r z)
    (hK : Tendsto (fun z => (p z).K) l (𝓝 (prK+prK)))
    (hwp : Tendsto (fun z => (p z).Wp) l (𝓝 prW))
    (hwm : Tendsto (fun z => (p z).Wm) l (𝓝 prW))
    (hp : Tendsto (fun z => (p z).m/(p z).plus) l (𝓝 1))
    (hm : Tendsto (fun z => (p z).n/(p z).minus) l (𝓝 1))
    (hd : Tendsto δ l (𝓝 0))
    (Q : ∀ᶠ z in l, Nonempty (Local (L z) (p z).m (p z).n
      (p z).gate (δ z) (Real.exp (s/(p z).T)))) :
    Tendsto (fun z => magnify (p z).T * lowValue (L z) 1)
      l (𝓝 (prC*Real.cosh (π*ρ/2))) := by
  have hb := window_separation hs ht hr hde hK hwp hwm
  have hh := (profile_limit ht hr hde hK hwp hwm).mul (from_local hp hm Q hd hb)
  rw [mul_one] at hh
  apply hh.congr'
  exact Eventually.of_forall fun z => by
    have := (p z).sharp_pos
    field_simp
    ring

end Pair
end BridgeSpectrum
