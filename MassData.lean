import MassPassage

/-! Linear Dirichlet data at all wells and admissible extensions taking arbitrary prescribed values. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


variable (hn : 3 ≤ n) {T r : ℝ}

def prescribes (r : ℝ) (a : Coord n) (v : formDomain hn T) :=
  ∀ i, boundaryData hn r i (a i) (inclusion hn T v)

def traceSet (T r : ℝ) (a : Coord n) : Set ℝ :=
  {e | ∃ v : formDomain hn T, prescribes hn r a v ∧ energy (inclusion hn T) v = e}

/-- Infimum over the full continuous closed form, with values prescribed almost everywhere on all wells. -/
def traceEnergy (T r : ℝ) (a : Coord n) := sInf (traceSet hn T r a)

theorem prescribed_zero (T r : ℝ) : prescribes hn r 0 (0:formDomain hn T) := by
  intro i
  rw [map_zero]
  exact (Lp.coeFn_zero _ _ _).mono fun x hx _ => hx

theorem prescribed_add {u v : formDomain hn T} {a b : Coord n}
    (hu : prescribes hn r a u) (hv : prescribes hn r b v) :
    prescribes hn r (a+b) (u+v) := by
  intro i
  rw [map_add]
  filter_upwards [Lp.coeFn_add (inclusion hn T u) (inclusion hn T v),hu i,hv i] with x h hx hy
  intro hw
  rw [h,Pi.add_apply,hx hw,hy hw,Pi.add_apply]

theorem prescribed_sub {u v : formDomain hn T} {a b : Coord n}
    (hu : prescribes hn r a u) (hv : prescribes hn r b v) :
    prescribes hn r (a-b) (u-v) := by
  intro i
  rw [map_sub]
  filter_upwards [Lp.coeFn_sub (inclusion hn T u) (inclusion hn T v),hu i,hv i] with x h hx hy
  intro hw
  rw [h,Pi.sub_apply,hx hw,hy hw,Pi.sub_apply]

theorem prescribed_scale {u : formDomain hn T} {a : Coord n}
    (hu : prescribes hn r a u) (c : ℝ) :
    prescribes hn r (c • a) (c • u) := by
  intro i
  rw [map_smul]
  filter_upwards [Lp.coeFn_smul c (inclusion hn T u),hu i] with x h hx
  intro hw
  rw [h,Pi.smul_apply,hx hw,Pi.smul_apply]

theorem prescribed_sum {v : Fin n → formDomain hn T} {a : Fin n → Coord n}
    (hv : ∀ i, prescribes hn r (a i) (v i)) (s : Finset (Fin n)) :
    prescribes hn r (∑ i ∈ s, a i) (∑ i ∈ s, v i) := by
  induction s using Finset.induction_on with
  | empty => simpa using prescribed_zero hn T r
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact prescribed_add hn (hv i) ih

theorem prescribed_synthesis {v : Fin n → formDomain hn T}
    (hv : ∀ i, prescribes hn r (axis i) (v i)) (a : Vertices n) :
    prescribes hn r (fun i => a i) (synthesis v a) := by
  have he : (∑ i, a i • axis i) = (fun i => a i) := by
    funext j
    simp [Finset.sum_apply,axis]
  rw [← he]
  exact prescribed_sum hn (fun i => prescribed_scale hn (hv i) (a i)) Finset.univ

theorem prescribed_trial (ht : 0 < T) {ρ : ℝ} (hp : 0 < ρ) (hr : ρ < 1/2)
    (hs : n*r^2 < ρ^2/2) (i : Fin n) :
    ∃ v : formDomain hn T, prescribes hn r (axis i) v := by
  obtain ⟨_,_,h⟩ := trial_family hn (margin_pos hp hr) i
  obtain ⟨v,hv,_⟩ := h T ht
  refine ⟨v,?_⟩
  intro j
  filter_upwards [hv] with x hx
  exact fun hw => hx.trans (plateau_value (margin_pos hp hr) i j _ (well_bright hp hr hs j hw))

theorem trace_competitor {v : formDomain hn T} {a : Coord n} (hv : prescribes hn r a v) :
    traceEnergy hn T r a ≤ energy (inclusion hn T) v := by
  apply csInf_le _ (show energy (inclusion hn T) v ∈ traceSet hn T r a from ⟨v,hv,rfl⟩)
  exact ⟨0,by rintro _ ⟨w,_,rfl⟩; exact energy_positive hn T w⟩

end Roots
end MaxwellNetwork
