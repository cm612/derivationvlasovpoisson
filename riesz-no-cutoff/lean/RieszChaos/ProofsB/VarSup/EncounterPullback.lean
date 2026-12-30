module

public import RieszChaos.ProofsB.VarSup.EncounterVolume

/-! # Pulling the encounter box back to initial phases -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace RieszChaos.ProofsB

/-- Initial pairs whose phases at time `σ` belong to the encounter box. -/
def varSupCrossing (X : ℝ → Phase → Phase) (v v' e : Pos) (δ r σ : ℝ) :
    Set (Phase × Phase) :=
  (Prod.map (X σ) (X σ)) ⁻¹' varSupBoxPair v v' e δ r

lemma varSup_crossing_measurable {X : ℝ → Phase → Phase} {σ : ℝ}
    (hX : Measurable (X σ)) (v v' e : Pos) (δ r : ℝ) :
    MeasurableSet (varSupCrossing X v v' e δ r σ) :=
  (varSup_box_measurable v v' e δ r).preimage (hX.prodMap hX)

lemma varSup_box_norm_le {v v' e : Pos} {δ r : ℝ} (hv : ‖v‖ ≤ 2) (hv' : ‖v'‖ ≤ 2)
    (he : ‖e‖ = 1) (hd : δ ∈ Icc 0 1) (hr : r ∈ Icc 0 1) {p : Phase × Phase}
    (hp : p ∈ varSupBoxPair v v' e δ r) :
    ‖p.1‖ ≤ 4 ∧ ‖p.2‖ ≤ 4 := by
  obtain ⟨hx, hvel, hx', hvel'⟩ := hp
  have hδr : δ * r ≤ r := by
    simpa using mul_le_mul_of_nonneg_right hd.2 hr.1
  have hre : ‖r • e‖ = r := by
    rw [norm_smul, he, Real.norm_eq_abs, abs_of_nonneg hr.1, mul_one]
  have hcenter := norm_sub_le p.1.1 (r • e)
  rw [hre] at hcenter
  have hpos := norm_sub_norm_le p.2.1 (p.1.1 - r • e)
  have hv1 := norm_sub_norm_le p.1.2 v
  have hv2 := norm_sub_norm_le p.2.2 v'
  constructor <;> rw [Prod.norm_def] <;> apply max_le <;> linarith [hd.2, hr.2]

lemma varSup_crossing_volume {f : ℝ → Phase → ℝ} {X : ℝ → Phase → Phase}
    {v v' e : Pos} {δ r σ c : ℝ} [IsProbabilityMeasure (vlasovMeasure f 0)]
    [IsProbabilityMeasure (vlasovMeasure f σ)]
    (hX : MeasurePreserving (X σ) (vlasovMeasure f 0) (vlasovMeasure f σ))
    (hf : Measurable (f σ)) (hc : 0 ≤ c) (hlow : ∀ z : Phase, ‖z‖ ≤ 4 → c ≤ f σ z)
    (hv : ‖v‖ ≤ 2) (hv' : ‖v'‖ ≤ 2) (he : ‖e‖ = 1)
    (hd : δ ∈ Icc 0 1) (hr : r ∈ Icc 0 1) :
    ENNReal.ofReal (c ^ 2 * δ ^ 9 * varSupW ^ 4 * r ^ 3) ≤
      ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) (varSupCrossing X v v' e δ r σ) := by
  have hbox := varSup_box_measurable v v' e δ r
  unfold varSupCrossing
  rw [(hX.prod hX).measure_preimage hbox.nullMeasurableSet]
  have hpair := varSup_pair_lower hf hc hbox (fun p hp => by
    obtain ⟨h1, h2⟩ := varSup_box_norm_le hv hv' he hd hr hp
    exact ⟨hlow p.1 h1, hlow p.2 h2⟩)
  rw [varSup_box_volume v v' e hd.1 hr.1] at hpair
  rw [show c ^ 2 * δ ^ 9 * varSupW ^ 4 * r ^ 3 =
      c * (c * (δ ^ 9 * varSupW ^ 4 * r ^ 3)) by ring,
    ENNReal.ofReal_mul hc, ENNReal.ofReal_mul hc]
  exact hpair

end RieszChaos.ProofsB
