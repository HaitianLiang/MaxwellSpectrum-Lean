import FlatAngular
/-! Two-copy estimates including the exact translation cost on the covering. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal RealInnerProductSpace
namespace MaxwellNetwork.Roots
open BridgeSpectrum
variable {n : ℕ}
namespace Angular
variable {d : ℕ}
open scoped Manifold ContDiff
variable {Q : Type*} [MetricSpace Q] [ChartedSpace (Coord d) Q] {ℓ T : ℝ}
namespace Cover
variable (A : Cover Q d n ℓ)

theorem scaled (f : A.tests) (u : ℝ) (x v : Coord d) :
    (fderiv ℝ (fun z => f.val (u • z)) x v)^2 ≤
      (u^2 * lengthSq v) * A.fee f (u • x) := by
  have hv : ∑ j : Fin d, v j • (Pi.single j (1:ℝ) : Coord d) = v := by
    ext i
    simp [Finset.sum_apply,Pi.single_apply]
  have hx := (f.property.1.differentiable (by simp) (u • x)).hasFDerivAt.comp
    x ((hasFDerivAt_id (𝕜:=ℝ) x).const_smul u)
  have eq : fderiv ℝ (fun z => f.val (u • z)) x v =
      u * ∑ j, v j * fderiv ℝ f.val (u • x) (Pi.single j 1) := by
    rw [show fderiv ℝ (fun z => f.val (u • z)) x = _ from hx.fderiv]
    change fderiv ℝ f.val (u • x) (u • v) = _
    rw [map_smul,smul_eq_mul]
    conv_lhs => rw [← hv]
    simp only [map_sum,map_smul,smul_eq_mul]
  rw [eq,mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left (sum_mul_sq_le_sq_mul_sq _ _ _) (sq_nonneg _)

theorem two_copy (f : A.tests) (i j : Fin n) :
    (∫⁻ p, ENNReal.ofReal ((f.val (A.sample T i p.1)-f.val (A.sample T j p.2))^2) ∂twin d) =
    ENNReal.ofReal (A.square T f i - 2*A.means T f i*A.means T f j + A.square T f j) := by
  let X := fun x => f.val (A.sample T i x)
  let Y := fun x => f.val (A.sample T j x)
  have hm : Measurable (fun p : WindPair d => ENNReal.ofReal ((X p.1-Y p.2)^2)) := by
    have hx : Continuous X := f.property.1.continuous.comp (A.sample_cont _)
    have hy : Continuous Y := f.property.1.continuous.comp (A.sample_cont _)
    fun_prop
  have h (x) : (∫⁻ y, ENNReal.ofReal ((X x-Y y)^2) ∂vectorLaw d) =
      ENNReal.ofReal ((X x)^2 - 2*X x*A.means T f j + A.square T f j) := by
    have hh : Integrable (fun y => (X x-Y y)^2) (vectorLaw d) :=
      ((memLp_const (X x)).sub (A.mem f j)).integrable_sq
    rw [← ofReal_integral_eq_lintegral_ofReal hh
      (ae_of_all _ fun _ => sq_nonneg _),wind_variance_aux (A.mem (T:=T) f j)]
    rfl
  have hp (x) : 0 ≤ (X x)^2 - 2*X x*A.means T f j + A.square T f j := by
    change 0 ≤ (X x)^2 - 2*X x*(∫ y, Y y ∂vectorLaw d) + ∫ y, (Y y)^2 ∂vectorLaw d
    rw [← wind_variance_aux (show MemLp Y 2 (vectorLaw d) from A.mem f j)]
    exact integral_nonneg fun _ => sq_nonneg _
  have hx : MemLp X 2 (vectorLaw d) := A.mem f i
  have hi := ((hx.integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)).const_mul 2).mul_const (A.means T f j)
  have hj : Integrable (fun x => X x ^ 2 - 2 * X x * A.means T f j) (vectorLaw d) := hx.integrable_sq.sub hi
  have hk : Integrable (fun x => X x ^ 2 - 2 * X x * A.means T f j + A.square T f j) (vectorLaw d) := hj.add (integrable_const _)
  rw [twin,lintegral_prod _ hm.aemeasurable]
  simp_rw [h]
  rw [← ofReal_integral_eq_lintegral_ofReal hk (ae_of_all _ hp),
    integral_add hj (integrable_const _),integral_sub hx.integrable_sq hi,
    integral_mul_const,integral_const_mul,integral_const,show (vectorLaw d).real Set.univ = 1 by simp,one_smul]
  rfl

def factor (d : ℕ) (ℓ : ℝ) := 3 * ((1+2*(ℓ^2/2)) * (speedIntegral d).toReal)

theorem factor0 : 0 ≤ factor d ℓ := by unfold factor; positivity

theorem pair (ht : 0 < T) (hu : T ≤ 1) (f : A.tests) (i j : Fin n)
    (y : Coord d) (hy : A.proj y = A.proj (A.h j)) (hle : lengthSq (y-A.h i) ≤ ℓ^2) :
    A.square T f i - 2*A.means T f i*A.means T f j + A.square T f j ≤
      factor d ℓ * (exp ((lengthSq (y-A.h i)/2)/T) * (A.grad T f i + A.grad T f j)) := by
  let u := Real.sqrt (T/4)
  have hp : 0 < u := by unfold u; positivity
  have hsq : u^2 = T/4 := Real.sq_sqrt (by positivity)
  let a := u⁻¹ • A.h i
  let b := u⁻¹ • y
  have he : lengthSq (b-a)/8 = (lengthSq (y-A.h i)/2)/T := by
    have hl : lengthSq (b-a) = (u^2)⁻¹ * lengthSq (y-A.h i) := by
      unfold a b lengthSq
      rw [← smul_sub,mul_sum]
      simp [Pi.smul_apply,mul_pow]
    rw [hl,hsq]
    field_simp
    ring
  let G := fun x => ENNReal.ofReal (A.fee f (u • x))
  let F := fun z => f.val (u • z)
  have hg : Measurable G := ((A.fee_cont f).comp (show Continuous (fun x => u • x : Coord d → Coord d)
    by fun_prop)).measurable.ennreal_ofReal
  have hf : ContDiff ℝ 1 F := (f.property.1.of_le (by simp)).comp
    (contDiff_const.smul contDiff_id)
  have h := crossing ht hu (show 0 ≤ ℓ^2/2 by positivity)
    (he.le.trans (div_le_div_of_nonneg_right (by linarith) ht.le)) hf hg (by
      intro z v
      unfold G
      rw [← ENNReal.ofReal_mul (mul_nonneg (by positivity)
        (show 0 ≤ lengthSq v from sum_nonneg fun _ _ => sq_nonneg _)),← hsq]
      exact ENNReal.ofReal_le_ofReal (A.scaled f _ _ _))
  have e1 (x : Coord d) : u • (x+a) = A.sample T i x := by
    unfold a; rw [smul_add,smul_inv_smul₀ hp.ne']; rfl
  have e2 (x : Coord d) : A.proj (u • (x+b)) = A.proj (A.sample T j x) := by
    unfold b; rw [smul_add,smul_inv_smul₀ hp.ne']; exact A.deck _ _ hy _
  have eg (k : Fin n) : (∫⁻ x, ENNReal.ofReal (A.fee f (A.sample T k x)) ∂vectorLaw d) =
      ENNReal.ofReal (A.grad T f k) :=
    (ofReal_integral_eq_lintegral_ofReal (A.grad_mem f k)
      (ae_of_all _ fun _ => A.fee_nonneg _ _)).symm
  unfold G F at h
  simp_rw [e1,fun x => f.property.2 _ _ (e2 x),fun x => A.fee_deck f _ _ (e2 x),eg,he,
    A.two_copy] at h
  have hs : ENNReal.ofReal (speedIntegral d).toReal = speedIntegral d :=
    ENNReal.ofReal_toReal (finite_speed d).ne
  have h0 := factor0 (d:=d) (ℓ:=ℓ)
  have h1 := A.grad0 (T:=T) f i
  have h2 := A.grad0 (T:=T) f j
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg h0 (mul_nonneg (exp_pos _).le (add_nonneg h1 h2)))).mp
  unfold factor
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),hs,
    ENNReal.ofReal_add (A.grad0 _ _) (A.grad0 _ _), ENNReal.ofReal_ofNat,mul_assoc (3:ℝ≥0∞),mul_assoc (ENNReal.ofReal _)]
  exact h

theorem mass_le (ht : 0 < T) (hu : T ≤ 1) (f : A.tests) :
    A.mass T f ≤ n*‖A.means T f‖^2 + factor d ℓ * A.cost T f := by
  unfold mass cost
  rw [mul_sum,show (n:ℝ)*‖A.means T f‖^2 = ∑ _ : Fin n, ‖A.means T f‖^2 by simp,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have h := A.pair ht hu f i i (A.h i) rfl (by simp [lengthSq,sq_nonneg])
  simp only [sub_self,lengthSq,Pi.zero_apply,zero_pow (by decide : 2 ≠ 0),sum_const_zero,
    zero_div,exp_zero,one_mul] at h
  have hw := pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (A.means T f) i) 2
  rw [Real.norm_eq_abs,sq_abs] at hw
  linarith

theorem difference (ht : 0 < T) (hu : T ≤ 1) (f : A.tests) (i j : Fin n) :
    (A.means T f i - A.means T f j)^2 ≤
      2*factor d ℓ * exp ((ℓ^2/2)/T) * A.cost T f := by
  obtain ⟨y,hy,h⟩ := A.nearest i j
  have h0 : 0 ≤ factor d ℓ := factor0
  have h1 := A.grad0 (T:=T) f i
  have h2 := A.grad0 (T:=T) f j
  apply le_trans _ ((A.pair ht hu f i j y hy h).trans ?_)
  · nlinarith [A.jensen (T:=T) f i,A.jensen (T:=T) f j]
  rw [show 2*factor d ℓ * exp ((ℓ^2/2)/T) * A.cost T f =
    factor d ℓ * (exp ((ℓ^2/2)/T) * (A.cost T f + A.cost T f)) by ring]
  have h' (k) : A.grad T f k ≤ A.cost T f :=
    single_le_sum (f:=A.grad T f) (fun _ _ => A.grad0 f _) (mem_univ k)
  exact mul_le_mul_of_nonneg_left (mul_le_mul (exp_le_exp.mpr
    (div_le_div_of_nonneg_right (by linarith) ht.le)) (add_le_add (h' i) (h' j))
      (add_nonneg h1 h2) (exp_pos _).le) h0

end Cover
end Angular
end MaxwellNetwork.Roots
