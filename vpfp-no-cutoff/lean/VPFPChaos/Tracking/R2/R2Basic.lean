module

public import VPFPChaos.Tracking.Interface.R2

/-!
# Block R2: basic consequences of the good event

This file starts the self-contained R2 package.  It records the elementary
consequences of the definition of the stopping time `trkR2Tau` and the good event
`trkR2Good = {T < trkR2Tau}`: on the good event the initial inverse-distance
restriction holds and none of the four stopping conditions holds at any time
`t ∈ [0,T]`.  These are the deterministic inequalities used on `𝒢` in
`VPFP-tracking.tex` lines 657--710.
-/

@[expose] public section

noncomputable section

namespace VPFPChaos.Tracking.R2

open CoulombCutoff MeasureTheory Set Classical
open scoped NNReal ENNReal

open VPFPChaos.Tracking.Interface

/-- Unfolding of the good event `𝒢 = {τ > T}`. -/
lemma trkR2_good_iff {φ : Pos → ℝ} {m : ℝ} {N : ℕ} {b M0 T : ℝ}
    {E : ℝ → Pos → Pos} {Z : Config N × Noise N → ℝ → Config N}
    (ω : Config N × Noise N) :
    trkR2Good φ m N b M0 T E Z ω ↔
      T < trkR2Tau φ m N b M0 T E (Z ω) := Iff.rfl

/-- The stopping time is `0` when the initial restriction fails. -/
lemma trkR2Tau_eq_zero_of_not_init {φ : Pos → ℝ} {m : ℝ} {N : ℕ} {b M0 T : ℝ}
    {E : ℝ → Pos → Pos} {Z : ℝ → Config N}
    (h : ¬ trkR2InitOK N M0 (fun i : Fin N => (Z 0 i).1)) :
    trkR2Tau φ m N b M0 T E Z = 0 := by
  unfold trkR2Tau
  exact ite_eq_left h

/-- The stopping time is the infimum of the bad set when the initial restriction
holds and the bad set is nonempty. -/
lemma trkR2Tau_eq_sInf {φ : Pos → ℝ} {m : ℝ} {N : ℕ} {b M0 T : ℝ}
    {E : ℝ → Pos → Pos} {Z : ℝ → Config N}
    (hinit : trkR2InitOK N M0 (fun i : Fin N => (Z 0 i).1))
    (hS : {t : ℝ | 0 ≤ t ∧ t ≤ T ∧ trkR2Bad φ m N b E Z t}.Nonempty) :
    trkR2Tau φ m N b M0 T E Z =
      sInf {t : ℝ | 0 ≤ t ∧ t ≤ T ∧ trkR2Bad φ m N b E Z t} := by
  unfold trkR2Tau
  rw [ite_eq_right (not_not.mpr hinit), dite_eq_left hS]

/-- The stopping time is `T+1` when the initial restriction holds and there is no
bad time in `[0,T]`. -/
lemma trkR2Tau_eq_succ {φ : Pos → ℝ} {m : ℝ} {N : ℕ} {b M0 T : ℝ}
    {E : ℝ → Pos → Pos} {Z : ℝ → Config N}
    (hinit : trkR2InitOK N M0 (fun i : Fin N => (Z 0 i).1))
    (hS : ¬ {t : ℝ | 0 ≤ t ∧ t ≤ T ∧ trkR2Bad φ m N b E Z t}.Nonempty) :
    trkR2Tau φ m N b M0 T E Z = T + 1 := by
  unfold trkR2Tau
  rw [ite_eq_right (not_not.mpr hinit), dite_eq_right hS]

/-- On the good event the initial restriction holds. -/
lemma trkR2_good_initOK {φ : Pos → ℝ} {m : ℝ} {N : ℕ} {b M0 T : ℝ}
    {E : ℝ → Pos → Pos} {Z : Config N × Noise N → ℝ → Config N}
    (hT : 0 < T) {ω : Config N × Noise N}
    (hgood : trkR2Good φ m N b M0 T E Z ω) :
    trkR2InitOK N M0 (fun i : Fin N => (Z ω 0 i).1) := by
  by_contra h
  have h0 := trkR2Tau_eq_zero_of_not_init (φ := φ) (m := m) (N := N) (b := b)
    (M0 := M0) (T := T) (E := E) (Z := Z ω) h
  rw [trkR2_good_iff, h0] at hgood
  linarith

/-- On the good event no stopping condition holds at any time in `[0,T]`. -/
lemma trkR2_good_not_bad {φ : Pos → ℝ} {m : ℝ} {N : ℕ} {b M0 T : ℝ}
    {E : ℝ → Pos → Pos} {Z : Config N × Noise N → ℝ → Config N}
    {ω : Config N × Noise N} (hgood : trkR2Good φ m N b M0 T E Z ω)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    ¬ trkR2Bad φ m N b E (Z ω) t := by
  intro hbad
  by_cases hinit : trkR2InitOK N M0 (fun i : Fin N => (Z ω 0 i).1)
  · have hS : ({t : ℝ | 0 ≤ t ∧ t ≤ T ∧ trkR2Bad φ m N b E (Z ω) t}).Nonempty :=
      ⟨t, ht.1, ht.2, hbad⟩
    have htau := trkR2Tau_eq_sInf (φ := φ) (m := m) (N := N) (b := b)
      (M0 := M0) (T := T) (E := E) (Z := Z ω) hinit hS
    rw [trkR2_good_iff, htau] at hgood
    have hsInf : sInf {t : ℝ | 0 ≤ t ∧ t ≤ T ∧ trkR2Bad φ m N b E (Z ω) t} ≤ t :=
      csInf_le ⟨0, fun s hs => hs.1⟩ ⟨ht.1, ht.2, hbad⟩
    have htT : t ≤ T := ht.2
    linarith
  · have h0 := trkR2Tau_eq_zero_of_not_init (φ := φ) (m := m) (N := N) (b := b)
      (M0 := M0) (T := T) (E := E) (Z := Z ω) hinit
    rw [trkR2_good_iff, h0] at hgood
    have ht0 : 0 ≤ t := ht.1
    have htT : t ≤ T := ht.2
    linarith

/-- On the good event, the mollified field `c_i(t)` stays strictly below `B`. -/
lemma trkR2_good_c_lt {φ : Pos → ℝ} {m : ℝ} {N : ℕ} {b M0 T : ℝ}
    {E : ℝ → Pos → Pos} {Z : Config N × Noise N → ℝ → Config N}
    {ω : Config N × Noise N} (hgood : trkR2Good φ m N b M0 T E Z ω)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (i : Fin N) :
    ‖trkR2C φ N E (Z ω) t i‖ < trkR2B b N := by
  have h := trkR2_good_not_bad hgood ht
  unfold trkR2Bad at h
  exact lt_of_not_ge fun hi => h (Or.inl ⟨i, hi⟩)

/-- On the good event, the velocities stay strictly below `N`. -/
lemma trkR2_good_vel_lt {φ : Pos → ℝ} {m : ℝ} {N : ℕ} {b M0 T : ℝ}
    {E : ℝ → Pos → Pos} {Z : Config N × Noise N → ℝ → Config N}
    {ω : Config N × Noise N} (hgood : trkR2Good φ m N b M0 T E Z ω)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (i : Fin N) :
    ‖(Z ω t i).2‖ < (N : ℝ) := by
  have h := trkR2_good_not_bad hgood ht
  unfold trkR2Bad at h
  exact lt_of_not_ge fun hi => h (Or.inr (Or.inl ⟨i, hi⟩))

/-- On the good event, the positions stay strictly below `N^J`. -/
lemma trkR2_good_pos_lt {φ : Pos → ℝ} {m : ℝ} {N : ℕ} {b M0 T : ℝ}
    {E : ℝ → Pos → Pos} {Z : Config N × Noise N → ℝ → Config N}
    {ω : Config N × Noise N} (hgood : trkR2Good φ m N b M0 T E Z ω)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (i : Fin N) :
    ‖(Z ω t i).1‖ < (N : ℝ) ^ (trkR2J m) := by
  have h := trkR2_good_not_bad hgood ht
  unfold trkR2Bad at h
  exact lt_of_not_ge fun hi => h (Or.inr (Or.inr (Or.inl ⟨i, hi⟩)))

/-- On the good event, distinct particles stay strictly farther than `N^{-4}` apart. -/
lemma trkR2_good_dist_gt {φ : Pos → ℝ} {m : ℝ} {N : ℕ} {b M0 T : ℝ}
    {E : ℝ → Pos → Pos} {Z : Config N × Noise N → ℝ → Config N}
    {ω : Config N × Noise N} (hgood : trkR2Good φ m N b M0 T E Z ω)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) {i j : Fin N} (hij : i ≠ j) :
    (N : ℝ) ^ (-4 : ℝ) < ‖(Z ω t i).1 - (Z ω t j).1‖ := by
  have h := trkR2_good_not_bad hgood ht
  unfold trkR2Bad at h
  exact lt_of_not_ge fun hi => h (Or.inr (Or.inr (Or.inr ⟨i, j, hij, hi⟩)))

end VPFPChaos.Tracking.R2
