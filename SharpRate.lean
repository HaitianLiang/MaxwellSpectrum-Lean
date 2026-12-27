import TwoState
/-! Conversion of two relative mass estimates to the sharp rate.
No assumption about the ratio of the two masses is made. -/
noncomputable section
open Filter
open scoped Topology
namespace BridgeSpectrum
namespace Pair

structure Data where
  T : ℝ
  Z : ℝ
  d : ℝ
  e : ℝ
  Wp : ℝ
  Wm : ℝ
  K : ℝ
  m : ℝ
  n : ℝ
  t0 : 0 < T
  z0 : 0 < Z
  wp : 0 < Wp
  wm : 0 < Wm
  k0 : 0 < K
  m0 : 0 < m
  n0 : 0 < n

namespace Data
variable (p : Data)

def plus := p.Z * Real.sqrt (Real.pi*p.T/2) * p.Wp * Real.exp (-(p.d^2)/(2*p.T))
def minus := p.Z * Real.sqrt (Real.pi*p.T/2) * p.Wm * Real.exp (-(p.e^2)/(2*p.T))
def gate := p.Z/p.T * Real.exp (-(p.d^2+p.e^2)/(2*p.T)) * p.K
def sharp := Real.sqrt (2/Real.pi) * p.K / p.T ^ ((3:ℝ)/2) *
  (Real.exp (-(p.e^2)/(2*p.T))/p.Wp + Real.exp (-(p.d^2)/(2*p.T))/p.Wm)
def graphRate := rate p.m p.n p.gate

theorem plus_pos : 0 < p.plus := by
  have := p.z0; have := p.t0; have := p.wp
  unfold plus; positivity

theorem minus_pos : 0 < p.minus := by
  have := p.z0; have := p.t0; have := p.wm
  unfold minus; positivity

theorem gate_pos : 0 < p.gate := by
  have := p.z0; have := p.t0; have := p.k0
  unfold gate; positivity

theorem rate_positive : 0 < p.graphRate := rate_pos p.m0 p.n0 p.gate_pos

theorem exact_rate : rate p.plus p.minus p.gate = p.sharp := by
  have ht := p.t0
  have hz := p.z0
  have hp := p.wp
  have hm := p.wm
  have hπ := Real.pi_pos
  have ht' : p.T ^ ((3:ℝ)/2) = p.T * Real.sqrt p.T := by
    rw [show (3:ℝ)/2 = 1+1/2 by norm_num,Real.rpow_add ht, Real.rpow_one,Real.sqrt_eq_rpow]
  have he : -(p.d^2+p.e^2)/(2*p.T) = -(p.d^2)/(2*p.T) + -(p.e^2)/(2*p.T) := by ring
  unfold rate plus minus gate sharp
  rw [he, Real.exp_add, ht',Real.sqrt_div (by positivity : 0 ≤ Real.pi*p.T),
      Real.sqrt_mul hπ.le, Real.sqrt_div (by norm_num : (0:ℝ) ≤ 2)]
  field_simp
  ring

theorem sharp_pos : 0 < p.sharp := by
  rw [← p.exact_rate]
  exact rate_pos p.plus_pos p.minus_pos p.gate_pos

theorem sandwich :
    min (p.plus/p.m) (p.minus/p.n) ≤ p.graphRate/p.sharp ∧
    p.graphRate/p.sharp ≤ max (p.plus/p.m) (p.minus/p.n) := by
  have hp := p.plus_pos
  have hm := p.minus_pos
  let a := p.gate/p.plus
  let b := p.gate/p.minus
  have ha : 0 < a := div_pos p.gate_pos hp
  have hb : 0 < b := div_pos p.gate_pos hm
  have h1 : p.sharp = a+b := by
    rw [← p.exact_rate,rate,mul_add]
    simp [a,b,div_eq_mul_inv]
  have h2 : p.graphRate = p.plus/p.m*a + p.minus/p.n*b := by
    have := p.m0; have := p.n0
    unfold graphRate rate a b
    field_simp
    ring
  rw [h1,h2,le_div_iff₀ (add_pos ha hb),div_le_iff₀ (add_pos ha hb),mul_add,mul_add]
  exact ⟨add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) ha.le)
            (mul_le_mul_of_nonneg_right (min_le_right _ _) hb.le),
         add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) ha.le)
            (mul_le_mul_of_nonneg_right (le_max_right _ _) hb.le)⟩
end Data

variable {ι : Type*} {l : Filter ι} {p : ι → Data}

theorem graph_asymptotic
    (hp : Tendsto (fun z => (p z).m/(p z).plus) l (𝓝 1))
    (hm : Tendsto (fun z => (p z).n/(p z).minus) l (𝓝 1)) :
    Tendsto (fun z => (p z).graphRate/(p z).sharp) l (𝓝 1) := by
  have h1 : Tendsto (fun z => (p z).plus/(p z).m) l (𝓝 1) := by
    simpa only [inv_div,inv_one] using hp.inv₀ one_ne_zero
  have h2 : Tendsto (fun z => (p z).minus/(p z).n) l (𝓝 1) := by
    simpa only [inv_div,inv_one] using hm.inv₀ one_ne_zero
  have hl := h1.min h2
  have hu := h1.max h2
  rw [min_self] at hl
  rw [max_self] at hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu
    (fun z => (p z).sandwich.1) (fun z => (p z).sandwich.2)


variable {D H : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The analytic inputs are the two mass asymptotics, the form estimates and
the scale separation. The conclusion is relative, even at a change of wells. -/
theorem sharp_limit {A : ι → D →L[ℝ] H} {δ b : ι → ℝ}
    (hp : Tendsto (fun z => (p z).m/(p z).plus) l (𝓝 1))
    (hm : Tendsto (fun z => (p z).n/(p z).minus) l (𝓝 1))
    (C : ∀ᶠ z in l, Nonempty (Comparison (A z).toLinearMap (energy (A z))
      (edge (p z).m (p z).n (p z).gate) (δ z) (b z)))
    (hd : Tendsto δ l (𝓝 0))
    (hb : Tendsto (fun z => b z * (p z).sharp) l (𝓝 0)) :
    Tendsto (fun z => lowValue (A z) 1 / (p z).sharp) l (𝓝 1) := by
  have hg := graph_asymptotic hp hm
  have hs : Tendsto (fun z => b z * (p z).graphRate) l (𝓝 0) := by
    have h := hb.mul hg
    rw [mul_one] at h
    exact h.congr' (Eventually.of_forall fun z => by
      have := (p z).sharp_pos
      field_simp
      ring)
  have hh := (pair_limit (m := fun z => (p z).m) (n := fun z => (p z).n)
    (c := fun z => (p z).gate) (Eventually.of_forall fun z =>
      ⟨(p z).m0,(p z).n0,(p z).gate_pos⟩) C hd hs).mul hg
  rw [mul_one] at hh
  apply hh.congr'
  exact Eventually.of_forall fun z => by
    change lowValue (A z) 1 / (p z).graphRate * ((p z).graphRate/(p z).sharp) = _
    rw [div_mul_div_cancel₀ (p z).rate_positive.ne']

end Pair
end BridgeSpectrum
