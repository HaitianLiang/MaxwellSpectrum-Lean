import SharpRate

/-! Build the two-sector comparison maps from one approximate indicator, two
scalar averages, the anchor error and a scalar gate lower bound. -/
noncomputable section
open Filter
open scoped Topology RealInnerProductSpace
namespace BridgeSpectrum
namespace Pair

variable {D H : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {L : D →L[ℝ] H} {m n c δ b : ℝ}

def coords (m n u v : ℝ) : Vertices 2 := !₂[Real.sqrt m*u,Real.sqrt n*v]

def anchor (m n : ℝ) (a b : D →ₗ[ℝ] ℝ) : D →ₗ[ℝ] Vertices 2 where
  toFun x := coords m n (a x) (b x)
  map_add' := by
    intro x y
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [coords,mul_add]
  map_smul' := by
    intro r x
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [coords] <;> ring

def interpolate (m n : ℝ) (one step : D) : Vertices 2 →ₗ[ℝ] D where
  toFun x := (x 0 / Real.sqrt m) • one + (x 1 / Real.sqrt n - x 0 / Real.sqrt m) • step
  map_add' := by
    intro x y
    simp only [PiLp.add_apply,add_div,add_sub_add_comm,add_smul]
    abel
  map_smul' := by
    intro r x
    simp only [PiLp.smul_apply,smul_eq_mul,RingHom.id_apply,mul_div_assoc,
      ← mul_sub, mul_smul,smul_add]

theorem interpolate_energy {one step : D} (h : WeakMode L 0 one) (x : Vertices 2) :
    energy L (interpolate m n one step x) =
      (x 1/Real.sqrt n - x 0/Real.sqrt m)^2 * energy L step := by
  let u := x 0/Real.sqrt m
  let v := x 1/Real.sqrt n - x 0/Real.sqrt m
  change energy L (u • one + v • step) = v^2 * _
  have he := h one
  have hf := h step
  simp only [add_zero,one_mul,real_inner_self_eq_norm_sq] at he hf
  simp only [energy, map_add, map_smul, norm_add_sq_real, norm_smul,Real.norm_eq_abs,
    mul_pow,sq_abs,real_inner_smul_left,real_inner_smul_right,he,hf]
  ring

theorem interpolate_error {J : Vertices 2 →ₗᵢ[ℝ] H} {one step : D}
    (hm : 0 < m) (hn : 0 < n) (h : L one = J (coords m n 1 1)) (x : Vertices 2) :
    L (interpolate m n one step x) - J x =
    (x 1/Real.sqrt n-x 0/Real.sqrt m) • (L step - J (coords m n 0 1)) := by
  let u := x 0/Real.sqrt m
  let v := x 1/Real.sqrt n - x 0/Real.sqrt m
  have hz : u • coords m n 1 1 + v • coords m n 0 1 = x := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [coords,u,v] <;> field_simp
    ring
  have hj := congrArg J hz
  rw [map_add,map_smul,map_smul] at hj
  change L (u • one + v • step) - J x = v • _
  rw [map_add,map_smul,map_smul,h,← hj,smul_sub]
  abel

/-- M is the unnormalised sector variance. -/
def variance (m n : ℝ) := m*n/(m+n)

theorem scaled_difference (hm : 0 < m) (hn : 0 < n) (x : Vertices 2) :
    (x 1/Real.sqrt n-x 0/Real.sqrt m)^2 * variance m n ≤ ‖x‖^2 := by
  have h := edge_bound hm hn (by norm_num : (0:ℝ) ≤ 1) x
  rw [edge,contrast_inner,rate,one_mul,one_mul,← neg_sub,neg_sq] at h
  have hv : 0 < variance m n := by unfold variance; positivity
  have hi : (1/m+1/n)*variance m n = 1 := by unfold variance; field_simp; ring
  apply (mul_le_mul_of_nonneg_right h hv.le).trans
  rw [mul_right_comm,hi,one_mul]


/-- Analytic input on a continuous form. The trial is a single domain
element. The two estimates use scalar sector averages, not graph operators. -/
structure Local (L : D →L[ℝ] H) (m n c δ b : ℝ) where
  J : Vertices 2 →ₗᵢ[ℝ] H
  injective : Function.Injective L
  a : D →ₗ[ℝ] ℝ
  z : D →ₗ[ℝ] ℝ
  one : D
  step : D
  constant : L one = J (coords m n 1 1)
  null : WeakMode L 0 one
  d0 : 0 ≤ δ
  b0 : 0 < b
  localize : ∀ f, ‖L f - J (coords m n (a f) (z f))‖ ≤
    δ * ‖L f‖ + Real.sqrt (b * energy L f)
  lower : ∀ f, c * (a f - z f)^2 ≤ (1+δ)*energy L f
  test : ‖L step - J (coords m n 0 1)‖^2 ≤ δ^2 * variance m n
  upper : energy L step ≤ (1+δ)*c

def Local.comparison (Q : Local L m n c δ b) (hm : 0 < m) (hn : 0 < n) :
    Comparison L.toLinearMap (energy L) (edge m n c) δ b where
  P := anchor m n Q.a Q.z
  I := interpolate m n Q.one Q.step
  J := Q.J
  incl := Q.injective
  d0 := Q.d0
  b0 := Q.b0
  approx := Q.localize
  down := by
    intro f
    change edge m n c !₂[Real.sqrt m*Q.a f, Real.sqrt n*Q.z f] ≤ _
    rw [edge_values hm hn]
    exact Q.lower f
  recover := by
    intro x
    change ‖L (interpolate m n Q.one Q.step x) - Q.J x‖ ≤ _
    rw [interpolate_error hm hn Q.constant,norm_smul,Real.norm_eq_abs]
    apply (sq_le_sq₀ (by positivity) (mul_nonneg Q.d0 (norm_nonneg _))).mp
    rw [mul_pow,sq_abs,mul_pow]
    apply (mul_le_mul_of_nonneg_left Q.test (sq_nonneg _)).trans
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (scaled_difference hm hn x) (sq_nonneg _)
  up := by
    intro x
    rw [interpolate_energy Q.null,edge,contrast_inner]
    apply (mul_le_mul_of_nonneg_left Q.upper (sq_nonneg _)).trans
    exact le_of_eq (by ring)

theorem from_local {ι : Type*} {l : Filter ι} {p : ι → Data}
    {A : ι → D →L[ℝ] H} {δ b : ι → ℝ}
    (hp : Tendsto (fun z => (p z).m/(p z).plus) l (𝓝 1))
    (hm : Tendsto (fun z => (p z).n/(p z).minus) l (𝓝 1))
    (Q : ∀ᶠ z in l, Nonempty (Local (A z) (p z).m (p z).n (p z).gate (δ z) (b z)))
    (hd : Tendsto δ l (𝓝 0))
    (hb : Tendsto (fun z => b z * (p z).sharp) l (𝓝 0)) :
    Tendsto (fun z => lowValue (A z) 1 / (p z).sharp) l (𝓝 1) := by
  apply sharp_limit hp hm _ hd hb
  filter_upwards [Q] with z hz
  exact hz.map (fun q => q.comparison (p z).m0 (p z).n0)

end Pair
end BridgeSpectrum
