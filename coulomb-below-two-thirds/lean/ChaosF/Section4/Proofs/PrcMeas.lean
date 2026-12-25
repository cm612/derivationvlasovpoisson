module

public import ChaosF.Section4.StepDefs

/-! # Part F, Section 4: measurability of the pair quantities `pr`, `pu` (P1, helper)

For a step `I` lying in time, the map `(z,z') ↦ I.pr E back z z'` is the infimum over the compact
interval `[I.a, I.b]` of a function which is jointly continuous in the time and in the two marks
(continuity of the reference flow on the padded window).  Hence `pr` is continuous, and `pu` is
continuous as well, so both are measurable. -/

@[expose] public section

namespace ChaosF.Proofs

open Set MeasureTheory
open ChaosF

/-- The interval of the step lies in the padded window. -/
lemma prc_Icc_sub_window {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) {N : ℕ}
    {I : Step N} (hI : I.InTime E.T) :
    Icc I.a I.b ⊆ paddedWindow E.T pad := by
  intro u hu
  have hp := hE.data.pad_pos
  exact ⟨by linarith [hu.1, hI.start], by linarith [hu.2, hI.stop]⟩

/-- The start of the step (in either direction) lies in the padded window. -/
lemma prc_from'_mem {E : Env} {N : ℕ}
    {I : Step N} (hI : I.InTime E.T) (back : Bool) :
    I.from' back ∈ Icc I.a I.b := by
  unfold Step.from'
  split_ifs
  · exact ⟨by linarith [hI.order], le_rfl⟩
  · exact ⟨le_rfl, hI.order⟩

/-- Joint continuity of the characteristic on the interval of the step, with the start `s`
of the step fixed and the mark free. -/
lemma prc_flow_cont {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) {N : ℕ}
    {I : Step N} (hI : I.InTime E.T) (back : Bool) :
    Continuous fun q : Icc I.a I.b × (Phase × Phase) => E.φ (q.1 : ℝ) (I.from' back) q.2.1 := by
  have hs : I.from' back ∈ paddedWindow E.T pad := prc_Icc_sub_window hE hI (prc_from'_mem hI back)
  have hcont : Continuous fun q : Icc I.a I.b × (Phase × Phase) =>
      ((q.1 : ℝ), I.from' back, q.2.1) :=
    (continuous_subtypeVal.comp continuous_fst).prodMk
      (continuous_const.prodMk (continuous_fst.comp continuous_snd))
  have := hE.flow.joint_continuous.comp_continuous hcont
    (fun q => ⟨prc_Icc_sub_window hE hI q.1.2, hs, mem_univ _⟩)
  exact this

/-- The function whose infimum over `[a,b]` is `pr`, jointly continuous in the time and the marks. -/
lemma prc_gap_cont {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) {N : ℕ}
    {I : Step N} (hI : I.InTime E.T) (back : Bool) :
    Continuous fun q : Icc I.a I.b × (Phase × Phase) =>
      max (E.ε N) ‖(E.φ (q.1 : ℝ) (I.from' back) q.2.1).1 - (E.φ (q.1 : ℝ) (I.from' back) q.2.2).1‖ := by
  have h1 := prc_flow_cont hE hI back
  have hcont : Continuous fun q : Icc I.a I.b × (Phase × Phase) =>
      ((q.1 : ℝ), I.from' back, q.2.2) :=
    (continuous_subtypeVal.comp continuous_fst).prodMk
      (continuous_const.prodMk (continuous_snd.comp continuous_snd))
  have hs : I.from' back ∈ paddedWindow E.T pad := prc_Icc_sub_window hE hI (prc_from'_mem hI back)
  have h2 := hE.flow.joint_continuous.comp_continuous hcont
    (fun q => ⟨prc_Icc_sub_window hE hI q.1.2, hs, mem_univ _⟩)
  exact continuous_const.max ((h1.fst.sub h2.fst).norm)

/-- **Continuity of `pr`** in the two marks. -/
theorem prc_pr_continuous {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) {N : ℕ}
    (I : Step N) (hI : I.InTime E.T) (back : Bool) :
    Continuous fun p : Phase × Phase => I.pr E back p.1 p.2 := by
  have hg := (prc_gap_cont hE hI back).comp continuous_swap
  have hc := IsCompact.continuous_sInf (f := fun (p : Phase × Phase) (u : Icc I.a I.b) =>
    max (E.ε N) ‖(E.φ (u : ℝ) (I.from' back) p.1).1 - (E.φ (u : ℝ) (I.from' back) p.2).1‖)
    (isCompact_univ (X := Icc I.a I.b)) hg
  have hcongr : (fun p : Phase × Phase => I.pr E back p.1 p.2) =
      fun p : Phase × Phase => sInf
        ((fun u : Icc I.a I.b => max (E.ε N) ‖(E.φ (u : ℝ) (I.from' back) p.1).1 -
          (E.φ (u : ℝ) (I.from' back) p.2).1‖) '' univ) := by
    funext p
    have himg : ∀ g : ℝ → ℝ, (fun u : Icc I.a I.b => g u) '' univ = g '' Icc I.a I.b := by
      intro g
      ext x
      constructor
      · rintro ⟨u, -, rfl⟩
        exact ⟨u, u.2, rfl⟩
      · rintro ⟨u, hu, rfl⟩
        exact ⟨⟨u, hu⟩, mem_univ _, rfl⟩
    unfold Step.pr
    congr 1
    exact (himg (fun u : ℝ => max (E.ε N) ‖(E.φ u (I.from' back) p.1).1 -
      (E.φ u (I.from' back) p.2).1‖)).symm
  rw [hcongr]
  exact hc

/-- **Continuity of `pu`** in the two marks. -/
theorem prc_pu_continuous {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) {N : ℕ}
    (I : Step N) (hI : I.InTime E.T) (back : Bool) :
    Continuous fun p : Phase × Phase => I.pu E back p.1 p.2 := by
  unfold Step.pu
  exact (((continuous_snd.comp continuous_fst).sub (continuous_snd.comp continuous_snd)).norm).max
    ((prc_pr_continuous hE I hI back).div_const _)

/-- Joint measurability of `pr` and `pu`. -/
theorem prc_pr_measurable {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) {N : ℕ}
    (I : Step N) (hI : I.InTime E.T) (back : Bool) :
    Measurable fun p : Phase × Phase => I.pr E back p.1 p.2 :=
  (prc_pr_continuous hE I hI back).measurable

theorem prc_pu_measurable {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) {N : ℕ}
    (I : Step N) (hI : I.InTime E.T) (back : Bool) :
    Measurable fun p : Phase × Phase => I.pu E back p.1 p.2 :=
  (prc_pu_continuous hE I hI back).measurable

end ChaosF.Proofs
