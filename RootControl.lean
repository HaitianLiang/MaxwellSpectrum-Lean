import RootActions

/-! The horizontal control problem on the cover with square-integrable angular and spatial controls. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

abbrev clock : Measure ℝ := volume.restrict (Icc (0:ℝ) 1)
abbrev Time := ↥(Icc (0:ℝ) 1)
def finish : Time := ⟨1,zero_le_one,le_rfl⟩

def cost (v : ℝ → ℝ) := ∫ r, (v r)^2 ∂clock

theorem cost_nonneg (v : ℝ → ℝ) : 0 ≤ cost v := integral_nonneg fun _ => sq_nonneg _

theorem cost_zero {v : ℝ → ℝ} (hv : MemLp v 2 clock) (he : cost v = 0) :
    ∀ᵐ r ∂clock, v r = 0 := by
  have hz := (integral_eq_zero_iff_of_nonneg_ae (f := fun r => v r ^ 2)
    (Eventually.of_forall fun _ => sq_nonneg _) hv.integrable_sq).mp he
  exact hz.mono fun r hr => sq_eq_zero_iff.mp hr

theorem clock_constant (c : ℝ) : (∫ _r, c ∂clock) = c := by
  rw [clock,setIntegral_const,Real.volume_real_Icc_of_le zero_le_one,sub_zero,one_smul]

theorem excess {v : ℝ → ℝ} (hv : MemLp v 2 clock) (c : ℝ) (hc : (∫ r, v r ∂clock) = c) :
    cost v = c^2 + cost (fun r => v r - c) := by
  have hi : Integrable (fun r => 2*v r*c) clock :=
    ((hv.integrable (by norm_num)).const_mul _).mul_const _
  have hj : Integrable (fun r => v r ^ 2 - 2*v r*c) clock := hv.integrable_sq.sub hi
  unfold cost
  simp only [sub_sq]
  rw [integral_add hj (integrable_const _),integral_sub hv.integrable_sq hi,integral_mul_const,
    integral_const_mul,hc,clock_constant]
  ring

structure Control (n : ℕ) where
  v : Fin n → ℝ → ℝ
  x : Fin n → ℝ → ℝ
  v2 : ∀ i, MemLp (v i) 2 clock
  x2 : ∀ i, MemLp (x i) 2 clock
  tangent : ∀ᵐ r ∂clock, ∑ i, v i r = 0

def angle (p : Control n) (s : ℝ) (k : Fin n) := ∫ r in Icc 0 s, p.v k r
def space (p : Control n) (s : ℝ) (k : Fin n) : ℝ × ℝ :=
  (∫ r in Icc 0 s, p.x k r * cos (2*π*angle p r k),
   ∫ r in Icc 0 s, p.x k r * sin (2*π*angle p r k))

abbrev Curve (n : ℕ) := Time → Coord n × (Fin n → ℝ × ℝ)

def path (p : Control n) : Curve n := fun s => (angle p s.val,space p s.val)

def admissible (p : Control n) : Prop :=
  space p 1 = 0 ∧ ∃ z : Label n, (∑ k, z k) = 1 ∧ angle p 1 = increment z

def action (p : Control n) := (∑ k, (cost (p.v k) + cost (p.x k)))/2

def loss (p : Control n) (a : Coord n) (k : Fin n) :=
  cost (fun r => p.v k r - a k) + cost (p.x k)

theorem loss_nonneg (p : Control n) (a : Coord n) (k : Fin n) :
    0 ≤ loss p a k := add_nonneg (cost_nonneg _) (cost_nonneg _)

theorem decomposition (p : Control n) {a : Coord n} (ha : angle p 1 = a) :
    2*action p = lengthSq a + ∑ k, loss p a k := by
  rw [action,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),lengthSq,← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  rw [loss,excess (p.v2 k) (a k) (congrFun ha k),add_assoc]

theorem zero_control (p : Control n) {a : Coord n} (h : ∑ k, loss p a k = 0) (k : Fin n) :
    ∀ᵐ r ∂clock, p.v k r = a k ∧ p.x k r = 0 := by
  have hk := (sum_eq_zero_iff_of_nonneg (fun i _ => loss_nonneg p a i)).mp h k (mem_univ k)
  have he := (add_eq_zero_iff_of_nonneg (cost_nonneg _) (cost_nonneg _)).mp hk
  have hm : MemLp (fun r => p.v k r - a k) 2 clock := (p.v2 k).sub (memLp_const _)
  filter_upwards [cost_zero hm he.1,cost_zero (p.x2 k) he.2] with r hr hs
  exact ⟨sub_eq_zero.mp hr,hs⟩

def straight (a : Coord n) : Curve n := fun s => (s.val • a,0)

theorem straight_path (p : Control n) {a : Coord n}
    (hc : ∀ k, ∀ᵐ r ∂clock, p.v k r = a k ∧ p.x k r = 0) :
    path p = straight a := by
  funext s
  have h (k) : ∀ᵐ r ∂(volume.restrict (Icc 0 s.val)), p.v k r = a k ∧ p.x k r = 0 :=
    (hc k).filter_mono (ae_mono (Measure.restrict_mono_set _ (Icc_subset_Icc_right s.property.2)))
  refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
  · change angle p s.val k = s.val * a k
    rw [angle,integral_congr_ae (g := fun _ => a k) ((h k).mono fun r hr => hr.1),
      setIntegral_const,Real.volume_real_Icc_of_le s.property.1,smul_eq_mul,sub_zero]
  · have hz (g : ℝ → ℝ) : (∫ r in Icc 0 s.val, p.x k r * g r) = 0 := by
      rw [integral_congr_ae (g := fun _ => (0:ℝ)) ((h k).mono fun r hr => by simp [hr.2])]
      simp
    exact Prod.ext (hz fun r => cos (2*π*angle p r k)) (hz fun r => sin (2*π*angle p r k))

end Roots
end MaxwellNetwork
