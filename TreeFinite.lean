import TreeCov

/-! Every finite observation of each polygonal stage has an explicit Gaussian law. -/
noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal
namespace BridgeSpectrum
namespace Vision
namespace Lift
namespace Sew
namespace WienerTree

theorem stage_zero (n : ℕ) (w : Tree) : stage n w 0 = 0 := by
  simp [stage,(tent_ends _ _).1]

theorem stage_join (n : ℕ) (z : ℝ × Tree × Tree) (s : ℝ) :
    stage (n+1) (joinTree z) s = hat s*z.1 +
      (√(1/2)*stage n z.2.1 (L s) + √(1/2)*stage n z.2.2 (R s)) := by
  have h₁ : child false (joinTree z) = z.2.1 := rfl
  have h₂ : child true (joinTree z) = z.2.2 := rfl
  rw [stage,Finset.sum_range_succ',add_comm]
  by_cases hs : s ≤ 1/2
  · simp only [R,L,if_pos hs,(tent_ends _ _).1,Finset.sum_const_zero,mul_zero,add_zero,stage,tent,h₁,joinTree,
      Finset.mul_sum]
  · simp only [R,L,if_neg hs,(tent_ends _ _).1,Finset.sum_const_zero,mul_zero,zero_add,stage,tent,h₂,joinTree,
      Finset.mul_sum]

variable {k : ℕ}

theorem stage_linear (n : ℕ) (u c : Fin k → ℝ) (z : ℝ × Tree × Tree) :
    linearObs u c (stage (n+1) (joinTree z)) = coord (hat ∘ u) c * z.1 +
      (linearObs (L ∘ u) (halfC c) (stage n z.2.1) +
      linearObs (R ∘ u) (halfC c) (stage n z.2.2)) := by
  simp only [linearObs,coord,Finset.sum_mul,← Finset.sum_add_distrib,Function.comp_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [stage_join,halfC]
  ring

theorem obs_meas {X : Type*} [MeasurableSpace X] {f : X → ℝ → ℝ}
    (hf : Measurable (Function.uncurry f)) (u c : Fin k → ℝ) :
    Measurable (fun ω => linearObs u c (f ω)) :=
  Finset.measurable_sum _ (fun i _ => measurable_const.mul
    (hf.comp (measurable_id.prodMk (measurable_const (a := u i)))))

theorem stage_law (n : ℕ) (u c : Fin k → ℝ) :
    ∃ v : ℝ≥0, (v:ℝ) = form n u c ∧
    source.map (fun w => linearObs u c (stage n w)) = gaussianReal 0 v := by
  induction n generalizing u c with
  | zero =>
    refine ⟨0,by simp [form,cov],?_⟩
    simp [stage,linearObs,gaussianReal_zero_var,Measure.map_const]
  | succ n ih =>
    obtain ⟨v,hv,h₁⟩ := ih (L ∘ u) (halfC c)
    obtain ⟨w,hw,h₂⟩ := ih (R ∘ u) (halfC c)
    have hm := obs_meas (stage_joint n) (L ∘ u) (halfC c)
    have hn := obs_meas (stage_joint n) (R ∘ u) (halfC c)
    have hh := sum_normal hm hn h₁ h₂
    let d := coord (hat ∘ u) c
    have hz := gaussianReal_map_const_mul (μ := 0) (v := 1/4) d
    rw [mul_zero] at hz
    have h := sum_normal (m := midLaw) (f := fun x => d*x) (by fun_prop)
      ((hm.comp measurable_fst).add (hn.comp measurable_snd)) hz hh
    rw [← join_law,Measure.map_map (obs_meas (stage_joint _) _ _) join_meas]
    refine ⟨_,?_,Eq.trans (congrArg (Measure.map · (space source)) (funext (stage_linear n u c))) h⟩
    · simp only [NNReal.coe_add,NNReal.coe_mul,NNReal.coe_div,NNReal.coe_one,
        NNReal.coe_ofNat,hv,hw]
      exact (form_step n u c).symm


end WienerTree
end Sew
end Lift
end Vision
end BridgeSpectrum
