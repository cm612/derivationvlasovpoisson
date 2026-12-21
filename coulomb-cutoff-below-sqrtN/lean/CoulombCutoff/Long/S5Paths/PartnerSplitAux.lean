module

public import CoulombCutoff.Long.S5Paths.PartnerMaskAux

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- Four masks for the partner impulse: low, counted middle, fast, and omitted middle.
Overlaps at bin boundaries are allowed. -/
def partnerSpeedMask (counted : Prop) (V M : ℝ) (speed : ℝ → ℝ) : ℕ → Set ℝ
  | 0 => {t | speed t < V}
  | 1 => {t | counted ∧ speed t ∈ Set.Icc V M}
  | 2 => {t | M ≤ speed t}
  | _ => {t | ¬ counted ∧ speed t ∈ Set.Icc V M}

/-- The four speed estimates can be added as soon as each holds on its own mask. -/
theorem partner_impulse_fourway {ι : Type*} (A : Finset ι) (counted : ι → Prop)
    {a b V M : ℝ} (hab : a ≤ b) (F speed : ι → ℝ → ℝ)
    (hF : ∀ i ∈ A, Continuous (F i)) (hspeed : ∀ i ∈ A, Continuous (speed i))
    (hF0 : ∀ i ∈ A, ∀ t ∈ Set.Icc a b, 0 ≤ F i t) :
    (∑ i ∈ A, ∫ t in a..b, F i t) ≤
      ∑ q ∈ Finset.range 4, ∑ i ∈ A, ∫ t in a..b,
        (partnerSpeedMask (counted i) V M (speed i) q).indicator (F i) t := by
  let P (q : ℕ) (i : ι) := partnerSpeedMask (counted i) V M (speed i) q
  have hc (i : ι) (_hi : i ∈ A) (t : ℝ) (_ht : t ∈ Set.Icc a b) (_h : 0 < F i t) :
      ∃ q ∈ Finset.range 4, t ∈ P q i := by
    rcases lt_or_ge (speed i t) V with hl | hV
    · exact ⟨0, by simp, hl⟩
    · rcases le_or_gt M (speed i t) with hM | hM
      · exact ⟨2, by simp, hM⟩
      · by_cases h : counted i
        · exact ⟨1, by simp, h, hV, hM.le⟩
        · exact ⟨3, by simp, h, hV, hM.le⟩
  have hm (i : ι) (hi : i ∈ A) (q : ℕ) (hq : q ∈ Finset.range 4) : MeasurableSet (P q i) := by
    have hg := (hspeed i hi).measurable
    have hq' := Finset.mem_range.mp hq
    interval_cases q
    · exact measurableSet_lt hg measurable_const
    · exact (MeasurableSet.const _).inter (hg measurableSet_Icc)
    · exact measurableSet_le measurable_const hg
    · exact (MeasurableSet.const _).inter (hg measurableSet_Icc)
  exact partner_mask_cover_sum_weighted A (Finset.range 4) hab _ F P hF0 hc
    (fun i hi => (hF i hi).intervalIntegrable _ _)
    (fun i hi q hq => partner_intervalIntegrable_indicator (hF i hi) (hm i hi q hq) _ _)
    (fun _ _ => le_rfl)

end CoulombCutoff
