import RootControl

/-! Sharp action minimization over all square integrable lifted controls with the required endpoints. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

theorem angle_cont (p : Control n) (k : Fin n) :
    ContinuousOn (fun s => angle p s k) (Icc (0:ℝ) 1) :=
  intervalIntegral.continuousOn_primitive_Icc ((p.v2 k).integrable (by norm_num))

theorem spatial_int (p : Control n) (k : Fin n) (g : ℝ → ℝ)
    (hg : Continuous g) (hb : ∀ x, |g x| ≤ 1) :
    Integrable (fun r => p.x k r * g (2*π*angle p r k)) clock := by
  have hc : ContinuousOn (fun r => g (2*π*angle p r k)) (Icc (0:ℝ) 1) :=
    hg.comp_continuousOn (continuousOn_const.mul (angle_cont p k))
  have h := ((p.x2 k).integrable (by norm_num)).bdd_mul
    (hc.aestronglyMeasurable measurableSet_Icc) ⟨1,fun r => hb _⟩
  simpa only [mul_comm] using h

theorem path_cont (p : Control n) : Continuous (path p) := by
  apply Continuous.prodMk
  · exact continuous_pi fun k => (angle_cont p k).restrict
  apply continuous_pi
  intro k
  exact ((intervalIntegral.continuousOn_primitive_Icc
    (spatial_int p k cos continuous_cos abs_cos_le_one)).restrict).prodMk
      ((intervalIntegral.continuousOn_primitive_Icc
        (spatial_int p k sin continuous_sin abs_sin_le_one)).restrict)

theorem path_plane (p : Control n) (s : Time) : ∑ k, angle p s.val k = 0 := by
  have h := Measure.restrict_mono_set (volume : Measure ℝ) (Icc_subset_Icc_right (a := (0:ℝ)) s.property.2)
  have hi (k) : Integrable (p.v k) (volume.restrict (Icc 0 s.val)) :=
    ((p.v2 k).integrable (by norm_num)).mono_measure h
  unfold angle
  rw [← integral_finset_sum _ (fun k _ => hi k),
    integral_congr_ae (g := fun _ => (0:ℝ)) (p.tangent.filter_mono (ae_mono h))]
  simp

def candidate (i : Fin n) : Control n where
  v k _ := ray i k
  x _ _ := 0
  v2 _ := memLp_const _
  x2 _ := memLp_const _
  tangent := Eventually.of_forall fun _ => ray_sum i

theorem candidate_path (i : Fin n) : path (candidate i) = straight (ray i) :=
  straight_path _ fun _ => Eventually.of_forall fun _ => ⟨rfl,rfl⟩

theorem candidate_end (i : Fin n) : admissible (candidate i) := by
  have he := congrFun (candidate_path i) finish
  change (angle (candidate i) 1,space (candidate i) 1) = ((1:ℝ) • ray i,0) at he
  rw [one_smul] at he
  exact ⟨congrArg Prod.snd he,label i,label_sum _,(congrArg Prod.fst he).trans (increment_label i).symm⟩

theorem candidate_action (i : Fin n) : action (candidate i) = (1-1/(n:ℝ))/2 := by
  rw [← ray_length i]
  simp only [action,cost,candidate,clock_constant,zero_pow (by decide : 2 ≠ 0),add_zero,lengthSq]

theorem minimum_control (p : Control n) (hp : admissible p) :
    (1-1/(n:ℝ))/2 ≤ action p ∧
    (action p = (1-1/(n:ℝ))/2 → ∃ i : Fin n, path p = straight (ray i)) := by
  obtain ⟨z,hz,he⟩ := hp.2
  have hd := decomposition p he
  have hn : 0 ≤ ∑ k, loss p (increment z) k := sum_nonneg fun k _ => loss_nonneg p _ k
  rcases lift_bound hz with ⟨i,rfl⟩|h
  · rw [increment_label,ray_length] at hd
    rw [increment_label] at hn
    exact ⟨by linarith,fun h => ⟨i,straight_path p (zero_control p (by linarith))⟩⟩
  exact ⟨by linarith,fun heq => by exfalso; linarith⟩

end Roots
end MaxwellNetwork
