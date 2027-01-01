module

public import VPFPChaos.Tracking.R2.R2StarsComb
public import VPFPChaos.Tracking.R2.R2RefLaw

/-!
# Block R2: measurability of the star weight in the configuration

The star count `trkR2StarLHS` is a finite sum of functions of finitely many pair
distances.  This file proves that it is measurable as a function of the
configuration `Fin N → Pos`, and hence a.e. measurable under `sampleLaw` for the
reference configuration (using `trkR2_ref_aemeasurable`).
-/

@[expose] public section

noncomputable section

namespace VPFPChaos.Tracking.R2

open CoulombCutoff MeasureTheory Set Classical
open scoped NNReal ENNReal BigOperators

open VPFPChaos.Tracking.Interface

/-- The real-cast neighbour count is measurable in the configuration. -/
lemma trkR2_nbrCount_cast_measurable (N : ℕ) (h : ℝ) (i : Fin N) :
    Measurable (fun X : Fin N → Pos =>
      ((trkR2NbrCount N h X i : ℕ) : ℝ)) := by
  have hcard : (fun X : Fin N → Pos => ((trkR2NbrCount N h X i : ℕ) : ℝ)) =
      fun X : Fin N → Pos =>
        ∑ k ∈ Finset.univ.erase i,
          if ‖X i - X k‖ < h then (1 : ℝ) else 0 := by
    funext X
    unfold trkR2NbrCount
    rw [Finset.card_filter]
    push_cast
    rfl
  rw [hcard]
  refine Finset.measurable_sum _ fun k _ => ?_
  have hnorm : Measurable (fun X : Fin N → Pos => ‖X i - X k‖) := by
    have hcont : Continuous (fun X : Fin N → Pos => ‖X i - X k‖) := by
      fun_prop
    exact hcont.measurable
  have hset : MeasurableSet {X : Fin N → Pos | ‖X i - X k‖ < h} :=
    hnorm measurableSet_Iio
  exact Measurable.ite hset measurable_const measurable_const

/-- Each star weight is measurable in the configuration. -/
lemma trkR2_starWeight_measurable (N : ℕ) (h : ℝ) (j : ℕ) (i : Fin N) :
    Measurable (fun X : Fin N → Pos => trkR2StarWeight N h X j i) := by
  let r : (Fin N → Pos) → ℝ := fun X => ((trkR2NbrCount N h X i : ℕ) : ℝ)
  have hr : Measurable r := trkR2_nbrCount_cast_measurable N h i
  by_cases h12 : j = 1 ∨ j = 2
  · rcases h12 with rfl | rfl
    · have hfun : (fun X : Fin N → Pos => trkR2StarWeight N h X 1 i) =
          fun X => ((trkR2NbrCount N h X i : ℕ) : ℝ) := by
        funext X
        unfold trkR2StarWeight
        simp
      rw [hfun]
      exact hr
    · have hfun : (fun X : Fin N → Pos => trkR2StarWeight N h X 2 i) =
          fun X => ((trkR2NbrCount N h X i : ℕ) : ℝ) *
            (((trkR2NbrCount N h X i : ℕ) : ℝ) - 1) / 2 := by
        funext X
        unfold trkR2StarWeight
        rw [Nat.cast_choose_two]
        norm_num
      rw [hfun]
      exact (hr.mul (hr.sub measurable_const)).div_const 2
  · have hfun : (fun X : Fin N → Pos => trkR2StarWeight N h X j i) =
        fun X => if (j : ℝ) ≤ ((trkR2NbrCount N h X i : ℕ) : ℝ) then (1 : ℝ) else 0 := by
      funext X
      unfold trkR2StarWeight
      simp only [h12, ite_false]
      have hiff : j ≤ trkR2NbrCount N h X i ↔
          (j : ℝ) ≤ ((trkR2NbrCount N h X i : ℕ) : ℝ) := by
        exact_mod_cast Iff.rfl
      by_cases hb : j ≤ trkR2NbrCount N h X i
      · rw [ite_eq_left hb, ite_eq_left (hiff.mp hb)]
      · rw [ite_eq_right hb, ite_eq_right (mt hiff.mpr hb)]
    rw [hfun]
    have hset : MeasurableSet {X : Fin N → Pos |
        (j : ℝ) ≤ ((trkR2NbrCount N h X i : ℕ) : ℝ)} :=
      measurableSet_le measurable_const hr
    exact Measurable.ite hset measurable_const measurable_const

/-- The star weight sum `trkR2StarLHS` is measurable in the configuration. -/
lemma trkR2_starLHS_measurable (N : ℕ) (h : ℝ) (j : ℕ) :
    Measurable (fun X : Fin N → Pos => trkR2StarLHS N h X j) := by
  unfold trkR2StarLHS
  exact Finset.measurable_sum _ fun i _ => trkR2_starWeight_measurable N h j i

/-- Composition of `trkR2StarLHS` with an a.e. measurable configuration is a.e.
measurable. -/
lemma trkR2_starLHS_aemeasurable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} {h : ℝ} {j : ℕ} {X : Ω → Fin N → Pos}
    (hX : AEMeasurable X P) :
    AEMeasurable (fun ω => trkR2StarLHS N h (X ω) j) P :=
  (trkR2_starLHS_measurable N h j).comp_aemeasurable hX

/-- The `ENNReal.ofReal`-valued reference star weight is a.e. measurable under
`sampleLaw`. -/
lemma trkR2_ref_starLHS_aemeasurable {T C0 m κ ν : ℝ} {fIn : Phase → ℝ}
    {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hD : IsData T C0 m κ ν fIn W E γ) {N : ℕ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T)
    (h : ℝ) (j : ℕ) :
    AEMeasurable (fun ω : Config N × Noise N =>
      ENNReal.ofReal (trkR2StarLHS N h (trkR2Y γ ω t) j))
      (sampleLaw N fIn W) := by
  have hY : AEMeasurable (fun ω : Config N × Noise N =>
      fun i : Fin N => (γ (ω.1 i, ω.2 i) t).1) (sampleLaw N fIn W) :=
    trkR2_ref_aemeasurable (N := N) hD ht
  exact ENNReal.continuous_ofReal.measurable.comp_aemeasurable
    (trkR2_starLHS_aemeasurable (h := h) (j := j) hY)

end VPFPChaos.Tracking.R2
