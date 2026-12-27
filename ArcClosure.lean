import ArcConclusion

/-! Closability of the actual horizontal gradient follows by duality from the finite-difference inequality. No density regularity theorem is needed. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree

open Pair.Rotating Regularity


open scoped RealInnerProductSpace

variable {T : ℝ}


theorem arc_integrated {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {a b c d : Ω → ℝ} (ha : Integrable a μ) (hb : Integrable b μ) (hc : Integrable c μ) (hd : Integrable d μ)
    (h : 0 ≤ ∫ z, a z - 2*b z + c z + d z ∂μ) :
    2*(∫ z, b z ∂μ) ≤ (∫ z, a z ∂μ)+(∫ z, d z ∂μ)+(∫ z, c z ∂μ) := by
  have hm : Integrable (fun z => a z - 2*b z) μ := ha.sub (hb.const_mul 2)
  have hn : Integrable (fun z => a z - 2*b z + c z) μ := hm.add hc
  rw [integral_add hn hd,integral_add hm hc,
    integral_sub ha (hb.const_mul 2),integral_const_mul] at h
  linarith only [h]

theorem arc_planar_bound (hn : 3 ≤ n) (ht : 0 < T) (hu : T/2 ≤ 1) (hs : speed n (T/2) ≤ 1)
    (u : Dir n) {F : Full n → ℝ} (hF : testClass F) :
    ∃ B : ℝ, ∀ f : Full n → ℝ, testClass f →
      2*(∫ z, F z.val*arcD hn u f z.val ∂maxwellMeasure hn T) ≤
        B + ∫ z, (f z.val)^2 ∂maxwellMeasure hn T := by
  let μ := maxwellMeasure hn T
  let L := arcPenalty n (T/2)
  let A (z : State n) := (arcD hn u F z.val)^2
  let D (z : State n) := 2*L*(pulseSize z.val.2*F z.val^2)
  have hi : Integrable A μ := by
    have ha := arc_test_int hn ht (pulse_sq_test (arc_D_test hn hF u))
    exact ha
  have hd : Integrable D μ := (arc_test_int hn ht (arc_size_test (pulse_sq_test hF))).const_mul (2*L)
  refine ⟨(∫ z, A z ∂μ)+(∫ z, D z ∂μ),?_⟩
  intro f hf
  have hj := arc_test_int hn ht (arc_times_test (arc_D_test hn hf u) hF.1)
  have hc := arc_test_int hn ht (pulse_sq_test hf)
  refine arc_integrated hi hj hc hd ?_
  have hq := arc_weak hn ht hu hs hF hf u
  unfold arcForm at hq
  simp only [mul_assoc 2 (F _) _] at hq
  exact hq

theorem arc_dual_bound (hn : 3 ≤ n) (ht : 0 < T) (hu : T/2 ≤ 1) (hs : speed n (T/2) ≤ 1)
    {w : Jet hn T} (hw : w ∈ coreSet hn T) (u : Dir n) :
    ∃ B : ℝ, ∀ v ∈ coreSet hn T, 2*⟪w (some u),v (some u)⟫ ≤ B + ‖v none‖^2 := by
  obtain ⟨g,hg,hw⟩ := hw
  let F := arcD hn u g
  have hF : testClass F := arc_D_test hn hg u

  obtain ⟨B,hB⟩ := arc_planar_bound hn ht hu hs u hF
  refine ⟨B,?_⟩
  rintro v ⟨f,hf,hv⟩
  let μ := maxwellMeasure hn T
  let J (z : State n) := F z.val*arcD hn u f z.val
  have he : ⟪w (some u),v (some u)⟫ = ∫ z, J z ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hw (some u),hv (some u)] with z hz hz'
    rw [hz,hz']
    change ⟪F z.val,arcD hn u f z.val⟫ = F z.val*arcD hn u f z.val
    simp [mul_comm]
  have hm : ‖v none‖^2 = ∫ z, f z.val^2 ∂μ := by
    rw [Pair.l2_square]
    exact integral_congr_ae ((hv none).mono fun z hz => congrArg (fun x : ℝ => x^2) hz)
  rw [he,hm]
  exact hB f hf

theorem arc_zero_derivative (hn : 3 ≤ n) (ht : 0 < T) (hu : T/2 ≤ 1) (hs : speed n (T/2) ≤ 1)
    {v : Jet hn T} (hv : v ∈ vertical hn T) (u : Dir n) :
    v (some u) = 0 := by
  have hc (j : Slot n) : Continuous (fun x : Jet hn T => x j) :=
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Slot n => Physical hn T) j).continuous
  have hv' : v none = 0 := hv.2
  have h (w : Jet hn T) (hw : w ∈ coreSet hn T) : ⟪w (some u),v (some u)⟫ = 0 := by
    obtain ⟨B,hB⟩ := arc_dual_bound hn ht hu hs hw u
    have he (c : ℝ) : 2*(c*⟪w (some u),v (some u)⟫) ≤ B := by
      have hx : c • v ∈ closure (coreSet hn T) := by
        rw [← jet_closure]; exact (jetGraph hn T).smul_mem c hv.1
      have hy := closure_minimal (show coreSet hn T ⊆
        {x : Jet hn T | 2*⟪w (some u),x (some u)⟫ ≤ B+‖x none‖^2} from fun x h => hB x h)
        (isClosed_le (continuous_const.mul (continuous_const.inner (hc (some u))))
          (continuous_const.add ((hc none).norm.pow 2))) hx
      simpa only [Set.mem_setOf_eq,PiLp.smul_apply,hv',smul_zero,norm_zero,zero_pow (by decide : 2 ≠ 0),
        add_zero,real_inner_smul_right] using hy
    by_contra hne
    have h' := he ((B+1)/⟪w (some u),v (some u)⟫/2)
    rw [div_mul_eq_mul_div,div_mul_cancel₀ _ hne] at h'
    linarith
  have hx : v ∈ closure (coreSet hn T) := by rw [← jet_closure]; exact hv.1
  have hz : ⟪v (some u),v (some u)⟫ = 0 :=
    closure_minimal (show coreSet hn T ⊆
      {w : Jet hn T | ⟪w (some u),v (some u)⟫ = 0} from fun w hw => h w hw)
      (isClosed_eq ((hc (some u)).inner continuous_const) continuous_const) hx
  exact inner_self_eq_zero.mp hz

end Roots
end MaxwellNetwork
