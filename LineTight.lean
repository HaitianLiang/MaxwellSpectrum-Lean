import FiberFatou

/-! Compact and escaping line sequences imply the uniform enlarged reciprocal bound. -/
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

def nearSignal (K : Kernel Pose) (i : Bool) (H : Point → ℝ≥0∞) : Prop :=
  ∀ (p : ℕ → Parameters K) {ρ : ℝ}, Tendsto (fun n => (p n).T) atTop (𝓝[>] 0) →
    Tendsto (fun n => (p n).tilt) atTop (𝓝 ρ) → ∀ (y : Point) (v : ℕ → ℝ) {b : ℝ},
    Tendsto v atTop (𝓝 b) →
    H y ≤ liminf (fun n => ENNReal.ofReal (rate (v n) * signalAt (p n) i y (v n))) atTop

def farSignal (K : Kernel Pose) (i : Bool) : Prop :=
  ∀ (p : ℕ → Parameters K) {ρ : ℝ}, Tendsto (fun n => (p n).T) atTop (𝓝[>] 0) →
    Tendsto (fun n => (p n).tilt) atTop (𝓝 ρ) → ∀ (y : Point) (v : ℕ → ℝ),
    (∀ n, |(p n).T*v n| ≤ π/3) → Tendsto (fun n => |v n|) atTop atTop →
    ∀ M : ℝ, ∃ n, M ≤ rate (v n/8) * signalAt (p n) i y (v n)

theorem signal_positive {K : Kernel Pose} (p : Parameters K) (i : Bool) (y : Point) (v : ℝ) :
    0 < signalAt p i y v := mul_pos (intensity_pos p) (p.density_pos _)

theorem line_tight {K : Kernel Pose} {i : Bool} {H : Point → ℝ≥0∞}
    (ha : nearSignal K i H) (hb : farSignal K i)
    {p : ℕ → Parameters K} {ρ : ℝ} (ht : Tendsto (fun n => (p n).T) atTop (𝓝[>] 0))
    (hr : Tendsto (fun n => (p n).tilt) atTop (𝓝 ρ)) : fiberCondition p i H := by
  classical
  intro y γ hg hγ
  obtain ⟨g,_,hh,hl⟩ := ENNReal.lt_iff_exists_real_btwn.mp hγ
  have hlt : γ < g := lt_of_not_ge (fun h => not_lt_of_ge (ENNReal.ofReal_le_ofReal h) hh)
  let η := (g-γ)/(8*γ)
  have he : 0 < η := div_pos (sub_pos.mpr hlt) (by positivity)
  have hid : (1+8*η)*γ = g := by unfold η; field_simp; ring
  refine ⟨η,he,?_⟩
  by_contra h
  obtain ⟨φ,hφ,hu⟩ := exists_seq_forall_of_frequently (not_eventually.mp h)
  unfold dominates at hu
  push_neg at hu
  choose v hv hv' using hu
  by_cases hlarge : Tendsto (fun n => |v n|) atTop atTop
  · obtain ⟨n,hn⟩ := hb (p ∘ φ) (ht.comp hφ) (hr.comp hφ) y v hv hlarge (g/η)
    have hh' := (div_le_iff₀ he).mp hn
    have h' := hv' n
    rw [hid,wide] at h'
    change g ≤ rate (v n/8)*signalAt (p (φ n)) i y (v n)*η at hh'
    linarith only [h',hh',mul_pos (rate_pos (v n)) (signal_positive (p (φ n)) i y (v n))]
  rw [tendsto_atTop] at hlarge
  obtain ⟨L,hL⟩ := not_forall.mp hlarge
  have hf : ∃ᶠ n in atTop, v n ∈ Icc (-L) L :=
    (not_eventually.mp hL).mono fun n hn => abs_le.mp (not_le.mp hn).le
  obtain ⟨b,_,ψ,hψ,hvψ⟩ := isCompact_Icc.tendsto_subseq' hf
  have hseq := hφ.comp hψ.tendsto_atTop
  have hh' := ha (p ∘ (φ ∘ ψ)) (ht.comp hseq) (hr.comp hseq) y (v ∘ ψ) hvψ
  obtain ⟨n,hn⟩ := (eventually_lt_of_lt_liminf (hl.trans_le hh')).exists
  have hp : g < rate (v (ψ n))*signalAt (p (φ (ψ n))) i y (v (ψ n)) :=
    lt_of_not_ge fun h => not_lt_of_ge (ENNReal.ofReal_le_ofReal h) hn
  have h' := hv' (ψ n)
  rw [hid,wide] at h'
  linarith only [h',hp,mul_pos (mul_pos he (rate_pos (v (ψ n)/8)))
    (signal_positive (p (φ (ψ n))) i y (v (ψ n)))]

theorem exists_of_signals {K : Kernel Pose} (h : ∀ i, farSignal K i ∧
    ∃ H, nearSignal K i H ∧ ENNReal.ofReal prK ≤ ∫⁻ y, H y) : fibersExist K := by
  intro p ρ ht hr i
  obtain ⟨hf,H,hn,hi⟩ := h i
  exact ⟨H,line_tight hn hf ht hr,hi⟩

end Trial
end Lift
end Vision
end BridgeSpectrum
