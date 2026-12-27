import Rotating

/-! Zero spatial displacement in the projective model. Starting with the
two-by-two determinant expression for each gate, check the moving limit
across the singularity from both sides. -/
noncomputable section
open Real Filter
open scoped Topology
namespace BridgeSpectrum
namespace Pair
namespace Rotating

/-- Weighted mean of the two inverse cut matrices. They have determinant prD. -/
def precision (θ p : ℝ) : Sym :=
  let M := arc θ (π/2)
  let N := arc θ (-(π/2))
  ⟨(p*M.d+(1-p)*N.d)/prD, -(p*M.b+(1-p)*N.b)/prD, (p*M.a+(1-p)*N.a)/prD⟩

theorem precision_mid (θ : ℝ) :
    precision θ (1/2) = ⟨1/(2*prD),0,1/(2*prD)⟩ := by
  obtain ⟨ha,hb,hd⟩ := cut_pair θ
  rw [← neg_div] at ha hd
  simp only [precision]
  have := prD_pos
  congr 1
  · field_simp; linarith
  · rw [show (1:ℝ)/2 * (arc θ (π/2)).b + (1-1/2)*(arc θ (-(π/2))).b = 0 by linarith]
    simp
  · field_simp; linarith

def detFactor (S R : Sym) : ℝ :=
  1 + (S.a*R.a + 2*S.b*R.b + S.d*R.d) + S.det * R.det

theorem detFactor_matrix (S R : Sym) :
    detFactor S R =
    (1+S.a*R.a+S.b*R.b)*(1+S.b*R.b+S.d*R.d) -
      (S.a*R.b+S.b*R.d)*(S.b*R.a+S.d*R.b) := by
  unfold detFactor Sym.det
  ring

def correction (θ α l p : ℝ) := detFactor (arc α l) (precision θ p)

theorem critical (θ α : ℝ) :
    correction θ α 0 (1/2) = 1+1/(2*prD) := by
  obtain ⟨h,h'⟩ := singular α
  rw [correction,precision_mid,detFactor,h,zero_mul,add_zero]
  change 1 + ((arc α 0).a * (1/(2*prD)) + 2*(arc α 0).b*0 +
      (arc α 0).d * (1/(2*prD))) = _
  rw [mul_zero,add_zero,← add_mul,h',one_mul]

def gatePlus (d : ℝ) :=
  2*sin d / (π*√prD) / √(correction 0 d (π/2-d) (d/π))
def gateMinus (d : ℝ) :=
  2*sin d / (π*√prD) / √(correction d 0 (d-π/2) (1-d/π))

def K (d : ℝ) := gatePlus d + gateMinus d

theorem gates_limit :
    Tendsto K (𝓝 (π/2)) (𝓝 (prK+prK)) := by
  have hr : (π/2)/π = 1/2 := by field_simp; ring
  have hp : 0 < 1 + 1/(2*prD) := by have := prD_pos; positivity
  have h1 : Continuous (fun d => correction 0 d (π/2-d) (d/π)) := by
    simp only [correction,detFactor,precision,Sym.det,arc]
    fun_prop
  have h2 : Continuous (fun d => correction d 0 (d-π/2) (1-d/π)) := by
    simp only [correction,detFactor,precision,Sym.det,arc]
    fun_prop
  have h3 := h1.tendsto (π/2)
  have h4 := h2.tendsto (π/2)
  simp only [sub_self,hr,show (1:ℝ)-1/2 = 1/2 by norm_num,critical] at h3 h4
  have hx : Tendsto (fun d => 2*sin d/(π*√prD)) (𝓝 (π/2)) (𝓝 (2/(π*√prD))) := by
    simpa only [Real.sin_pi_div_two,mul_one] using
      (((Real.continuous_sin.tendsto (π/2)).const_mul 2).div_const (π*√prD))
  exact (hx.div h3.sqrt (Real.sqrt_pos.mpr hp).ne').add
    (hx.div h4.sqrt (Real.sqrt_pos.mpr hp).ne')

/-- Closed formulas for the scalar Gaussian data at h=0. -/
def coefficients (p : Data) : Prop :=
  p.Wp = well p.d ∧ p.Wm = well (-p.e) ∧ p.K = K p.d

variable {ι : Type*} {l : Filter ι} {p : ι → Data} {r : ι → ℝ} {ρ : ℝ}

theorem limits
    (ht : Tendsto (fun z => (p z).T) l (𝓝[>] (0:ℝ)))
    (hr : Tendsto r l (𝓝 ρ))
    (hde : ∀ᶠ z in l, (p z).d = π/2-(p z).T*r z ∧ (p z).e = π/2+(p z).T*r z)
    (hc : ∀ᶠ z in l, coefficients (p z)) :
    Tendsto (fun z => (p z).Wp) l (𝓝 prW) ∧
    Tendsto (fun z => (p z).Wm) l (𝓝 prW) ∧
    Tendsto (fun z => (p z).K) l (𝓝 (prK+prK)) := by
  have h := (tendsto_nhdsWithin_iff.mp ht).1.mul hr
  rw [zero_mul] at h
  have hd : Tendsto (fun z => (p z).d) l (𝓝 (π/2)) := by
    have hh := h.const_sub (π/2)
    rw [sub_zero] at hh
    exact hh.congr' (hde.mono fun _ hh => hh.1.symm)
  have he : Tendsto (fun z => (p z).e) l (𝓝 (π/2)) := by
    have hh := h.const_add (π/2)
    rw [add_zero] at hh
    exact hh.congr' (hde.mono fun _ hh => hh.2.symm)
  exact ⟨(well_limit hd (Or.inl rfl)).congr' (hc.mono fun _ hh => hh.1.symm),
    (well_limit he.neg (Or.inr rfl)).congr' (hc.mono fun _ hh => hh.2.1.symm),
    (gates_limit.comp hd).congr' (hc.mono fun _ hh => hh.2.2.symm)⟩

end Rotating
end Pair
end BridgeSpectrum
