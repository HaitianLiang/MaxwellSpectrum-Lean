import MassOrthogonal

/-! A canonical symmetric family of energy minimizers with prescribed averages. Its diagonal energy is positive whenever the original gap is positive. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


open scoped RealInnerProductSpace
variable (hn : 3 ≤ n) {T r δ : ℝ} (ht : 0 < T)

theorem transport_read (r : ℝ) (σ : Perm n) {x y : formDomain hn T}
    (h : inclusion hn T y = pull hn ht σ (inclusion hn T x)) {i : Fin n}
    (hx : readWells hn ht r x = mark i) : readWells hn ht r y = mark (σ i) := by
  apply PiLp.ext
  intro j
  obtain ⟨k,rfl⟩ := σ.surjective j
  change wellCoordinates hn ht r (inclusion hn T y) (σ k) = _
  rw [coordinates_apply,h,← unitWell_perm hn ht r σ k,physical_inner,← coordinates_apply]
  change readWells hn ht r x k = _
  rw [hx]
  change axis i k = axis (σ i) (σ k)
  simp [axis]

theorem canonical_orbit (hr : 0 < r) (hs : n*r^2 < 1/32)
    (h : Localizes hn T r δ) (hd : exp (-δ/T) ≤ 1/2) :
    ∃ v : Fin n → formDomain hn T, trialOrbit hn ht v ∧
      ∀ i, minimalRead hn ht r (mark i) (v i) := by
  have he := mark_minimizer hn ht hr hs h hd
  unfold ExistsUnique at he
  choose v hv using he
  refine ⟨v,?_,fun i => (hv i).1⟩
  intro σ i
  obtain ⟨U,hu,hU⟩ := domain_symmetry hn ht σ
  have hx : minimalRead hn ht r (mark (σ i)) (U (v i)) := by
    refine ⟨transport_read hn ht r σ (hu _) (hv i).1.1,?_⟩
    intro y hy
    obtain ⟨z,hz,hE⟩ := concrete_stability hn ht σ.symm y
    have hh := transport_read hn ht r σ.symm hz hy
    rw [σ.symm_apply_apply] at hh
    rw [hU,← hE]
    exact (hv i).1.2 z hh
  rw [← hu,(hv (σ i)).2 _ hx]

theorem mark_energy_pos (hg : 0 < physicalGap hn T) {x : formDomain hn T}
    (hx : readWells hn ht r x = mark (originIndex hn)) :
    0 < energy (inclusion hn T) x := by
  by_contra! h
  have hh := (domain_optimal hn ht).1 x
  rw [← gap_value hn ht] at hh
  have hz := nonpos_of_mul_nonpos_right (hh.trans h) hg
  rw [BridgeSpectrum.variance] at hz
  have h₀ := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hz (sq_nonneg _)))
  have he := inclusion_inj hn T (h₀.trans (map_zero (inclusion hn T)).symm)
  rw [centered,sub_eq_zero] at he
  rw [he,map_smul] at hx
  have hc (i : Fin n) := congrArg (fun a : Vertices n => a i) hx
  have ha := hc (originIndex hn)
  have hb := hc (secondIndex hn)
  simp only [PiLp.smul_apply,smul_eq_mul,read_constant] at ha hb
  have hfalse : axis (originIndex hn) (originIndex hn) = axis (originIndex hn) (secondIndex hn) :=
    ha.symm.trans hb
  simp [axis,Ne.symm (initial_pair hn)] at hfalse

end Roots
end MaxwellNetwork
