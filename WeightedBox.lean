import AngularFold

/-! Local horizontal Poincaré estimates normalized by the density at the center, uniform over time. -/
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

open Metric Radial

def chartRoom := {z : Pose | -π < z.2.2 ∧ z.2.2 < 2*π}

theorem room_open : IsOpen chartRoom :=
  (isOpen_lt continuous_const continuous_snd.snd).inter
    (isOpen_lt continuous_snd.snd continuous_const)

theorem room_subset : chartRoom ⊆ window := fun _ hx => ⟨hx.1.le,hx.2⟩

def centerCost {K : Kernel Pose} (p : Parameters K) (ε : ℝ) (f : smooth) := exp (ε/p.T)*dirichlet p f

def isBox (H ε : ℝ) (x : Pose) (r : ℝ) : Prop :=
  0 < r ∧ r < 1/2 ∧ closedBall x r ⊆ patches H ε x ∧
  ∃ C : ℝ, 0 < C ∧
    ∀ {K : Kernel Pose}, K.vol = (volume : Measure Pose).restrict fundamental →
      SmoothKernel K → ∀ p : Parameters K, Scores p H → ∀ f : smooth,
      p.density x * (∫ y in closedBall x r, (f.val y-boxMean (closedBall x r) f)^2) ≤
        C * centerCost p ε f

theorem box_exists {H ε : ℝ} (hH : 0 ≤ H) (he : 0 < ε) {x : Pose} (hx : x ∈ chartRoom) :
    ∃ r : ℝ, isBox H ε x r := by
  obtain ⟨R,hR,hS⟩ := nhds_basis_closedBall.mem_iff.mp (inter_mem
    ((patch_open H ε x).mem_nhds (patch_self hH he x))
    (inter_mem (room_open.mem_nhds hx) (ball_mem_nhds x (by norm_num : (0:ℝ)<1/2))))
  have hu : ∀ y ∈ closedBall x R, y ∈ patches H ε x := fun _ hy => (hS hy).1
  have hv : closedBall x R ⊆ window := fun _ hy => room_subset (hS hy).2.1
  obtain ⟨r,C,hr,ht,hC,hb⟩ := interior_poincare x hR
  have hd : R < 1/2 := by
    let z : Pose := (x.1+R,x.2)
    have hz : dist z x = R := by
      simp [z,dist_eq_norm,Prod.norm_def,Real.norm_eq_abs,abs_of_pos hR,hR.le]
    rw [← hz]
    exact mem_ball.mp (hS (mem_closedBall.mpr hz.le)).2.2
  refine ⟨r,hr,ht.trans hd,fun _ hy => hu _ (closedBall_subset_closedBall ht.le hy),
    C*3,by positivity,?_⟩
  intro K hvol hK p hs f
  let Q := closedBall x R
  let c := exp (ε/p.T)
  have hc : 0 ≤ c := (exp_pos _).le
  have hQ : IsCompact Q := isCompact_closedBall _ _
  have hi : (∫ y in Q, p.density x * flat f y) ≤ ∫ y in Q, c * (p.density y * flat f y) := by
    have hw := (p.weight hK).C1.continuous
    refine setIntegral_mono_on
      ((continuous_const.mul (flat_cont f)).continuousOn.integrableOn_compact hQ)
      ((continuous_const.mul (hw.mul (flat_cont f))).continuousOn.integrableOn_compact hQ)
      hQ.measurableSet ?_
    intro y hy
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (patch_compare (patch_self hH he x) (hu _ hy) p hs)
      (flat_nn f _)
  rw [integral_const_mul,integral_const_mul] at hi
  have h := hi.trans (mul_le_mul_of_nonneg_left (folded_energy p hK hvol hQ hv f) hc)
  refine (mul_le_mul_of_nonneg_left (hb f) (p.density_pos _).le).trans ?_
  calc
    _ = C * (p.density x * ∫ y in Q, flat f y) := by unfold Q; ring
    _ ≤ C * (c*(3*dirichlet p f)) := mul_le_mul_of_nonneg_left h hC.le
    _ = _ := by unfold centerCost c; ring

open Classical in
def localRadius (H ε : ℝ) (x : Pose) : ℝ :=
  if h : ∃ r : ℝ, isBox H ε x r then h.choose else 1

def neighborhood (H ε : ℝ) (x : Pose) := closedBall x (localRadius H ε x)

theorem radius_spec {H ε : ℝ} (hH : 0 ≤ H) (he : 0 < ε) {x : Pose} (hx : x ∈ chartRoom) :
    isBox H ε x (localRadius H ε x) := by
  have h := box_exists hH he hx
  rw [localRadius,dif_pos h]
  exact h.choose_spec

end Trial
end Lift
end Vision
end BridgeSpectrum
