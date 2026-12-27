import DrawEscape

/-! Both spatial factors survive on every compactified subsequence of escaping speeds. -/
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

open Pair.Rotating
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (B : PinnedGaussian μ) (i : Bool)
    {T r v : ℕ → ℝ} {ρ σ : ℝ} {u : ShapeArgs}

theorem escape_profile (hp : ∀ n, 0 < T n) (ht : Tendsto T atTop (𝓝[>] 0))
    (hr : Tendsto r atTop (𝓝 ρ)) (hv : ∀ n, |T n*v n| ≤ π/3)
    (hd : Tendsto (fun n => |v n|) atTop atTop)
    (hs : |σ| ≤ π/3) (ha : Tendsto (fun n => T n*v n) atTop (𝓝 σ))
    (hu : Tendsto (fun n => shortArgs (T n) (r n) (v n)) atTop (𝓝 u))
    (y : Point) (z : Ω × Ω) (hm : good (adaptedM i u (B.path z.2))) :
    Tendsto (fun n => rate (v n/8)*ensemble B i (T n) (r n) (v n) y z) atTop atTop := by
  let P (j : Bool) := longShape i j σ y * shortShape B i u y z.2
  let f (j : Bool) (n : ℕ) := longBell B i j (T n) (r n) (v n) y z.1 *
      shortBell B i (T n) (r n) (v n) y z.2
  have hh (j : Bool) : Tendsto (f j) atTop (𝓝 (P j)) :=
    (long_limit B i j ht hr ha hs y z.1).mul (short_limit B i hu y z.2 hm)
  have he (j : Bool) : 0 < P j :=
    mul_pos (bell_pos (long_good i j hs).2.2 _ _) (bell_pos hm.2.2 _ _)
  have h := (draw_escape i hp ht hr hv hd).atTop_mul_pos (lt_min (he true) (he false))
    ((hh true).min (hh false))
  refine tendsto_atTop_mono' atTop (Eventually.of_forall ?_) h
  intro n
  dsimp only
  rw [mul_assoc,add_mul]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) (draw_pos _ _ (hp n) _ _).le)
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (draw_pos _ _ (hp n) _ _).le))
        (rate_pos _).le

end Trial
end Lift
end Vision
end BridgeSpectrum
