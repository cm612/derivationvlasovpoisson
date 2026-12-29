module

public import RieszChaos.ProofsB.VarSup.EncounterPullback
public import RieszChaos.ProofsB.VarSup.EncounterTimes

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set
open scoped ENNReal

set_option maxHeartbeats 150000 in
/-- A finite union of time-separated crossings has mass of order `t * r^2`. -/
theorem varSup_crossing_union {f : ℝ → Phase → ℝ} {X : ℝ → Phase → Phase}
    {v v' e : Pos} {δ r t c : ℝ} [IsProbabilityMeasure (vlasovMeasure f 0)]
    (ht : 0 < t) (hprob : ∀ σ ∈ Icc 0 t, IsProbabilityMeasure (vlasovMeasure f σ))
    (hX : ∀ σ ∈ Icc 0 t, MeasurePreserving (X σ) (vlasovMeasure f 0) (vlasovMeasure f σ))
    (hf : ∀ σ ∈ Icc 0 t, Measurable (f σ)) (hc : 0 ≤ c)
    (hlow : ∀ σ ∈ Icc 0 t, ∀ z : Phase, ‖z‖ ≤ 4 → c ≤ f σ z)
    (hv : ‖v‖ ≤ 2) (hv' : ‖v'‖ ≤ 2) (he : ‖e‖ = 1)
    (hd : δ ∈ Icc 0 1) (hr : r ∈ Ioc 0 1)
    (hdisj : ∀ σ ∈ Icc 0 t, ∀ σ' ∈ Icc 0 t, 20*r ≤ |σ-σ'| →
      Disjoint (varSupCrossing X v v' e δ r σ) (varSupCrossing X v v' e δ r σ')) :
    ∃ U : Set (Phase × Phase), MeasurableSet U ∧
      ENNReal.ofReal (c^2 * δ^9 * varSupW^4 * t / 40 * r^2) ≤
        ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) U ∧
      ∀ p ∈ U, ∃ σ ∈ Icc (t/4) (3*t/4), p ∈ varSupCrossing X v v' e δ r σ := by
  classical
  obtain ⟨S, hcard, hmiddle, hgap⟩ := varSup_encounter_times ht hr.1
  let A := varSupCrossing X v v' e δ r
  let μ := (vlasovMeasure f 0).prod (vlasovMeasure f 0)
  let m : ℝ := c^2 * δ^9 * varSupW^4 * r^3
  have hm : 0 ≤ m := by
    dsimp [m]
    exact mul_nonneg
      (mul_nonneg (mul_nonneg (sq_nonneg c) (pow_nonneg hd.1 9))
        (pow_nonneg varSupW_pos.le 4)) (pow_nonneg hr.1.le 3)
  have htime : ∀ σ ∈ S, σ ∈ Icc 0 t := by
    intro σ hσ
    obtain ⟨hlo, hhi⟩ := hmiddle σ hσ
    constructor <;> linarith
  have hmeas : ∀ σ ∈ S, MeasurableSet (A σ) := fun σ hσ =>
    varSup_crossing_measurable (hX σ (htime σ hσ)).measurable v v' e δ r
  have hpair : (↑S : Set ℝ).PairwiseDisjoint A := fun σ hσ σ' hσ' hne =>
    hdisj σ (htime σ hσ) σ' (htime σ' hσ') (hgap σ hσ σ' hσ' hne)
  have hvol : ∀ σ ∈ S, ENNReal.ofReal m ≤ μ (A σ) := by
    intro σ hσ
    have hσ' := htime σ hσ
    letI := hprob σ hσ'
    exact varSup_crossing_volume (hX σ hσ') (hf σ hσ') hc (hlow σ hσ')
      hv hv' he hd ⟨hr.1.le, hr.2⟩
  refine ⟨⋃ σ ∈ S, A σ, Finset.measurableSet_biUnion S hmeas, ?_, ?_⟩
  · change ENNReal.ofReal _ ≤ μ (⋃ σ ∈ S, A σ)
    rw [measure_biUnion_finset hpair hmeas]
    calc
      ENNReal.ofReal (c^2 * δ^9 * varSupW^4 * t / 40 * r^2) =
          ENNReal.ofReal (t / (40*r) * m) := by
        congr 1
        dsimp [m]
        field_simp [hr.1.ne']
        <;> ring
      _ ≤ ENNReal.ofReal ((S.card : ℝ) * m) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcard hm)
      _ = ∑ σ ∈ S, ENNReal.ofReal m := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => hm), Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ σ ∈ S, μ (A σ) := Finset.sum_le_sum hvol
  · intro p hp
    obtain ⟨σ, hσ, hpσ⟩ := mem_iUnion₂.mp hp
    exact ⟨σ, hmiddle σ hσ, hpσ⟩

end RieszChaos.ProofsB
