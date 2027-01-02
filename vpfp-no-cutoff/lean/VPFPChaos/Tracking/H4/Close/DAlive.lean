module

public import VPFPChaos.Tracking.H4.Close.DUnif

/-!
# Bounds before the stop

Before the stopping time `trkH2_tau` every configuration is not bad: the phases lie in the box
`trkH3Fin_box`, the pairwise distances are larger than `N^{-4}`, the velocities are below `N` and the
values `c_i` are below `B`. Also the stopped support `trkH3Fin_support` is a bounded set, so it has finite
volume, and the box is compact.

Main declarations: `trkH2_notBad_of_lt_tau`, `trkH2_alive_bounds`, `trkH3Fin_support_volume_ne_top`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H4.Close

open CoulombCutoff MeasureTheory Set Filter
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.H3Close

/-- Before the stopping time no non-initial stop condition holds at a time in `[0,T]`. -/
lemma trkH2_notBad_of_lt_tau {φ : Pos → ℝ} {m b M0 T : ℝ} {N : ℕ} {E : ℝ → Pos → Pos} {n : ℕ}
    (Z : ℝ → Config n) {s : ℝ} (hs0 : 0 ≤ s) (hsT : s ≤ T)
    (hlt : s < trkH2_tau φ m N b M0 T E Z) : ¬ trkH2_bad φ m N b E Z s := by
  intro hbad
  unfold trkH2_tau at hlt
  by_cases hI : trkH2_initOK N M0 (fun i : Fin n => (Z 0 i).1)
  · rw [if_neg (not_not.2 hI)] at hlt
    by_cases hne : {t : ℝ | 0 ≤ t ∧ t ≤ T ∧ trkH2_bad φ m N b E Z t}.Nonempty
    · rw [dif_pos hne] at hlt
      have hmem : s ∈ {t : ℝ | 0 ≤ t ∧ t ≤ T ∧ trkH2_bad φ m N b E Z t} := ⟨hs0, hsT, hbad⟩
      have hbdd : BddBelow {t : ℝ | 0 ≤ t ∧ t ≤ T ∧ trkH2_bad φ m N b E Z t} :=
        ⟨0, fun x hx => hx.1⟩
      have := csInf_le hbdd hmem
      linarith
    · exfalso
      rw [dif_neg hne] at hlt
      exact hne ⟨s, hs0, hsT, hbad⟩
  · rw [if_pos hI] at hlt
    linarith

/-- Before the stopping time the regular bounds hold: the `c_i` are below `B`, the velocities below `N`,
the positions in the box and the pairwise distances above `N^{-4}`. -/
lemma trkH2_alive_bounds {φ : Pos → ℝ} {m b M0 T : ℝ} {N : ℕ} {E : ℝ → Pos → Pos} {n : ℕ}
    (Z : ℝ → Config n) {s : ℝ} (hs0 : 0 ≤ s) (hsT : s ≤ T)
    (hlt : s < trkH2_tau φ m N b M0 T E Z) :
    (∀ i, ‖trkH2_c φ (trkH2_a N) N E Z s i‖ < trkH2_B b N) ∧
    (∀ i, ‖(Z s i).2‖ < N) ∧
    (∀ i, (Z s i).1 ∈ Metric.closedBall (0 : Pos) ((N : ℝ) ^ trkH2_J m)) ∧
    (∀ i j, i ≠ j → (N : ℝ) ^ (-4 : ℝ) < ‖(Z s i).1 - (Z s j).1‖) := by
  have h := trkH2_notBad_of_lt_tau Z hs0 hsT hlt
  unfold trkH2_bad at h
  push_neg at h
  obtain ⟨hc, hv, hx, hsep⟩ := h
  refine ⟨hc, hv, fun i => ?_, hsep⟩
  rw [mem_closedBall_zero_iff]
  exact (hx i).le

/-- The box of the stopped region is compact. -/
lemma trkH3Fin_box_isCompact (N : ℕ) (m : ℝ) : IsCompact (trkH3Fin_box N m) :=
  (ProperSpace.isCompact_closedBall _ _).prod (ProperSpace.isCompact_closedBall _ _)

/-- The stopped support has finite volume. -/
lemma trkH3Fin_support_volume_ne_top (N : ℕ) (m : ℝ) (l : ℕ) :
    volume (trkH3Fin_support N m l) ≠ ⊤ := by
  have hc : IsCompact (univ.pi fun _ : Fin l => trkH3Fin_box N m) :=
    isCompact_univ_pi fun _ => trkH3Fin_box_isCompact N m
  have hsub : trkH3Fin_support N m l ⊆ univ.pi fun _ : Fin l => trkH3Fin_box N m :=
    fun z hz i _ => hz.1 i
  exact (lt_of_le_of_lt (measure_mono hsub) hc.measure_lt_top).ne

end VPFPChaos.Tracking.H4.Close
