import Passage

/-! Constructing the parameter bundles from raw time and tilt. No disintegration or differentiability is needed. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology
namespace BridgeSpectrum
namespace Vision
namespace Lift
open Pair.Rotating

open Pair
variable {K : Kernel Pose} {T d : ℝ}

theorem positive_patch (hvol : K.vol = (volume : Measure Pose).restrict fundamental)
    (ht : 0 < T) (d : ℝ) {S : Set Pose} (hS : MeasurableSet S)
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ π) (hab : a < b)
    (hin : ∀ z : Pose, z.2.2 ∈ Ioo a b → z ∈ S) :
    0 < (K.mid ht origin (target d)).real S := by
  apply ENNReal.toReal_pos _ (measure_ne_top (K.mid ht origin (target d)) S)
  rw [Kernel.mid_apply _ _ _ _ hS]
  apply (ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (K.norm_finite ht _ _)) _).ne'
  apply ne_of_gt
  rw [setLIntegral_pos_iff (K.weight_measurable ht _ _)]
  let U := {z : Pose | z.2.2 ∈ Ioo a b}
  have ho : IsOpen U := isOpen_Ioo.preimage (continuous_snd.comp continuous_snd)
  have hp : 0 < (volume : Measure Pose) U :=
    ho.measure_pos _ ⟨target ((a+b)/2),by
      change a < (a+b)/2 ∧ (a+b)/2 < b
      constructor <;> linarith⟩
  have hU : U ⊆ fundamental := fun _ h => ⟨ha.trans h.1.le,h.2.trans_le hb⟩
  have hv : 0 < K.vol U := by rw [hvol,Measure.restrict_apply ho.measurableSet,inter_eq_left.mpr hU]; exact hp
  apply hv.trans_le (measure_mono _)
  intro z hz
  exact ⟨mul_ne_zero (K.pos _ (half_pos ht) _ _) (K.pos _ (half_pos ht) _ _),hin z hz⟩

theorem positive_sectors (hvol : K.vol = (volume : Measure Pose).restrict fundamental)
    (ht : 0 < T) (hd : |d-π/2| ≤ 1/16) :
    0 < (K.mid ht origin (target d)).real (sectorPlus d) ∧
    0 < (K.mid ht origin (target d)).real (sectorPlus d)ᶜ := by
  rw [abs_le] at hd
  constructor
  · refine positive_patch hvol ht d (sector_measurable d) (a := π/8) (b := 3*π/8)
      (by positivity) (by linarith [pi_pos]) (by linarith [pi_pos]) ?_
    intro z hz
    apply mem_iUnion.mpr
    refine ⟨0,?_⟩
    change d-π/2 < z.2.2-(↑(0:ℤ):ℝ)*π ∧ z.2.2-(↑(0:ℤ):ℝ)*π < π/2
    rw [Int.cast_zero,zero_mul,sub_zero]
    constructor <;> linarith [hz.1,hz.2,pi_gt_three]
  · refine positive_patch hvol ht d (sector_measurable d).compl (a := 5*π/8) (b := 7*π/8)
      (by positivity) (by linarith [pi_pos]) (by linarith [pi_pos]) ?_
    intro z hz
    rw [← angularSet_east]
    change z.2.2 ∉ east d
    have hh : z.2.2-π ∉ east d :=
      avoids (by linarith [pi_gt_three]) (by linarith [hz.1,pi_pos]) (by linarith [hz.2])
    have he : z.2.2-π+π ∈ east d ↔ z.2.2-π ∈ east d := sector_period d _ true
    rw [sub_add_cancel] at he
    exact mt he.mp hh

variable {ι : Type*} {l : Filter ι} {t r : ι → ℝ} {ρ : ℝ}

theorem parameters_eventually (hvol : K.vol = (volume : Measure Pose).restrict fundamental)
    (ht : Tendsto t l (𝓝[>] 0)) (hr : Tendsto r l (𝓝 ρ)) :
    ∀ᶠ i in l, ∃ p : Parameters K, p.T = t i ∧ p.tilt = r i := by
  have hd := angle_limit ht hr
  have hm := ((tendsto_nhdsWithin_iff.mp ht).1.mul hr).const_add (π/2)
  rw [zero_mul,add_zero] at hm
  have hp := (well_limit hd (Or.inl rfl)).eventually (lt_mem_nhds prW_pos)
  have hn := (well_limit hm.neg (Or.inr rfl)).eventually (lt_mem_nhds prW_pos)
  have hk : 0 < prK+prK := by have := prD_pos; unfold prK; positivity
  have hg := (gates_limit.comp hd).eventually (lt_mem_nhds hk)
  filter_upwards [(tendsto_nhdsWithin_iff.mp ht).2,close_angle hd,hp,hn,hg] with i hi ha hb hc he
  obtain ⟨hu,hv⟩ := positive_sectors hvol hi ha
  exact ⟨⟨t i,r i,hi,hb,hc,he,hu,hv⟩,rfl,rfl⟩

theorem parameters [l.NeBot] (hvol : K.vol = (volume : Measure Pose).restrict fundamental)
    (ht : Tendsto t l (𝓝[>] 0)) (hr : Tendsto r l (𝓝 ρ)) :
    ∃ p : ι → Parameters K, ∀ᶠ i in l, (p i).T = t i ∧ (p i).tilt = r i := by
  classical
  have h := parameters_eventually hvol ht hr
  obtain ⟨i₀,⟨p₀,_⟩⟩ := h.exists
  let p := fun i => if h : ∃ p : Parameters K, p.T = t i ∧ p.tilt = r i then h.choose else p₀
  refine ⟨p,?_⟩
  filter_upwards [h] with i hi
  simp only [p,dif_pos hi]
  exact hi.choose_spec

end Lift
end Vision
end BridgeSpectrum

