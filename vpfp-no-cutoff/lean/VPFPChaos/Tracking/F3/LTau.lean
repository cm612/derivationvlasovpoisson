module

public import VPFPChaos.Tracking.F3.Strengthened
public import VPFPChaos.Tracking.F3.Modulus

/-!
# Block F3: rational characterization of `t < τ`

This file proves that for a solution path the stopping time condition `t < τ` is
equivalent to the initial restriction plus the existence of a rational margin `1/k`
satisfying the strengthened non-stopping inequalities at every rational time in `[0,t]`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.F3

open VPFPChaos
open VPFPChaos.Tracking
open VPFPChaos.Tracking.Interface
open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

/-- A finite family strictly below thresholds at a single point has a common neighbourhood
where all inequalities still hold strictly. -/
lemma trkF3_local_margin {ι : Type*} [Fintype ι] {T : ℝ}
    {f : ι → ℝ → ℝ} {c : ι → ℝ} {t : ℝ}
    (hf : ∀ i, ContinuousWithinAt (f i) (Icc (0 : ℝ) T) t)
    (h : ∀ i, f i t < c i) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ Icc (0 : ℝ) T, |u - t| < δ → ∀ i, f i u < c i := by
  classical
  by_cases hne : Nonempty ι
  · have hstep : ∀ i, ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ Icc (0 : ℝ) T,
        dist u t < δ → dist (f i u) (f i t) < (c i - f i t) / 2 := by
      intro i
      have hpos : 0 < (c i - f i t) / 2 := by linarith [h i]
      have hcont := Metric.continuousWithinAt_iff.mp (hf i) _ hpos
      obtain ⟨δ, hδ, hδb⟩ := hcont
      exact ⟨δ, hδ, hδb⟩
    choose δi hδipos hδib using hstep
    let vals : Finset ℝ := Finset.univ.image δi
    have hvals_ne : vals.Nonempty := by
      obtain ⟨i0⟩ := hne
      exact ⟨δi i0, Finset.mem_image.mpr ⟨i0, Finset.mem_univ _, rfl⟩⟩
    let δ : ℝ := vals.min' hvals_ne
    have hδ_mem : δ ∈ vals := Finset.min'_mem vals hvals_ne
    have hδ_pos : 0 < δ := by
      rw [Finset.mem_image] at hδ_mem
      obtain ⟨i, _, hi⟩ := hδ_mem
      rw [← hi]
      exact hδipos i
    refine ⟨δ, hδ_pos, fun u hu hdist i => ?_⟩
    have hδle : δ ≤ δi i := by
      have hmem : δi i ∈ vals := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
      exact Finset.min'_le vals (δi i) hmem
    have hdu : dist u t < δi i := by
      have hdu' : dist u t < δ := by simpa [Real.dist_eq] using hdist
      exact lt_of_lt_of_le hdu' hδle
    have hclose := hδib i u hu hdu
    rw [Real.dist_eq] at hclose
    have habs := abs_lt.mp hclose
    linarith [habs.2, h i]
  · refine ⟨1, zero_lt_one, fun u hu hdist i => ?_⟩
    exact (hne ⟨i⟩).elim

/-- **Stopping-time rational characterization**: for a solution path and `t ∈ [0,T]`,
`t < τ` iff the initial restriction holds and some margin `1/k`, `k ≥ 1`, gives the
strengthened non-stopping inequalities at all rational times in `[0,t]`. -/
theorem trkF3_lt_tau_iff_strengthened
    (T C0 m κ : ℝ) (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ)
    {φ : Pos → ℝ} (hφ : trkF1_Mollifier φ) {ν : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hData : IsData T C0 m κ ν fIn W E γ)
    {N n : ℕ} (hN : 2 ≤ N) (hnpos : 0 < n)
    {b M0 : ℝ} {z0 : Config n} {w : Noise n} {Z : ℝ → Config n}
    (hZs : trkF1_IsSolN N ν T z0 w Z)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    t < trkF1_tau φ m N b M0 T E Z ↔
      trkF1_initOK N M0 (fun i : Fin n => (Z 0 i).1) ∧
        ∃ k : ℕ, 1 ≤ k ∧ ∀ q : ℚ, 0 ≤ (q : ℝ) → (q : ℝ) ≤ t →
          trkF3_strengthened φ m N b E Z k (q : ℝ) := by
  classical
  have hc_cont : ∀ i : Fin n,
      ContinuousOn (fun s : ℝ => ‖trkF1_c φ (trkF1_a N) N E Z s i‖) (Icc (0 : ℝ) T) :=
    fun i => (trkF3_c_continuousOn T C0 m κ hT hm hκ hφ hν0 hν1 hData (b := b) (M0 := M0) hN hZs i).norm
  have hpos_cont : ∀ i : Fin n,
      ContinuousOn (fun s : ℝ => (Z s i).1) (Icc (0 : ℝ) T) := by
    intro i
    have h := (continuous_fst.comp (continuous_apply i : Continuous (fun z : Config n => z i))).comp_continuousOn hZs.continuousOn
    simpa [Function.comp_def] using h
  have hvel_cont : ∀ i : Fin n,
      ContinuousOn (fun s : ℝ => (Z s i).2) (Icc (0 : ℝ) T) := by
    intro i
    have h := (continuous_snd.comp (continuous_apply i : Continuous (fun z : Config n => z i))).comp_continuousOn hZs.continuousOn
    simpa [Function.comp_def] using h
  have hdist_cont : ∀ i j : Fin n,
      ContinuousOn (fun s : ℝ => ‖(Z s i).1 - (Z s j).1‖) (Icc (0 : ℝ) T) :=
    fun i j => ((hpos_cont i).sub (hpos_cont j)).norm
  constructor
  · intro hlt
    have hinit : trkF1_initOK N M0 (fun i : Fin n => (Z 0 i).1) := by
      by_contra hni
      unfold trkF1_tau at hlt
      rw [if_pos (by simpa using hni)] at hlt
      linarith [ht.1]
    have hno_bad : ∀ s ∈ Icc (0 : ℝ) t, ¬ trkF1_bad φ m N b E Z s := by
      intro s hs
      have hstau : s < trkF1_tau φ m N b M0 T E Z := lt_of_le_of_lt hs.2 hlt
      have hsT : s ≤ T := le_trans hs.2 ht.2
      exact trkF3_bad_false_of_lt_tau hstau hs.1 hsT
    have hstrict : ∀ s ∈ Icc (0 : ℝ) t,
        (∀ i : Fin n, ‖trkF1_c φ (trkF1_a N) N E Z s i‖ < trkF1_B b N) ∧
        (∀ i : Fin n, ‖(Z s i).2‖ < (N : ℝ)) ∧
        (∀ i : Fin n, ‖(Z s i).1‖ < (N : ℝ) ^ (trkF1_J m)) ∧
        (∀ i j : Fin n, i ≠ j → (N : ℝ) ^ (-4 : ℝ) < ‖(Z s i).1 - (Z s j).1‖) := by
      intro s hs
      have hnb := hno_bad s hs
      unfold trkF1_bad at hnb
      simp only [not_or, not_exists, not_le] at hnb
      refine ⟨hnb.1, hnb.2.1, hnb.2.2.1, fun i j hij => ?_⟩
      exact lt_of_not_ge fun hdist => hnb.2.2.2 i j ⟨hij, hdist⟩
    have hKc : IsCompact (Icc (0 : ℝ) t) := isCompact_Icc
    have hKne : (Icc (0 : ℝ) t).Nonempty := ⟨0, le_rfl, ht.1⟩
    obtain ⟨δB, hδBpos, hδB⟩ := trkF3_finite_margin (ι := Fin n) hKc hKne
      (f := fun i s => ‖trkF1_c φ (trkF1_a N) N E Z s i‖) (c := fun _ => trkF1_B b N)
      (fun i => (hc_cont i).mono (Icc_subset_Icc le_rfl ht.2))
      (fun s hs i => (hstrict s hs).1 i)
    obtain ⟨δV, hδVpos, hδV⟩ := trkF3_finite_margin (ι := Fin n) hKc hKne
      (f := fun i s => ‖(Z s i).2‖) (c := fun _ => (N : ℝ))
      (fun i => (hvel_cont i).norm.mono (Icc_subset_Icc le_rfl ht.2))
      (fun s hs i => (hstrict s hs).2.1 i)
    obtain ⟨δX, hδXpos, hδX⟩ := trkF3_finite_margin (ι := Fin n) hKc hKne
      (f := fun i s => ‖(Z s i).1‖) (c := fun _ => (N : ℝ) ^ (trkF1_J m))
      (fun i => (hpos_cont i).norm.mono (Icc_subset_Icc le_rfl ht.2))
      (fun s hs i => (hstrict s hs).2.2.1 i)
    obtain ⟨δP, hδPpos, hδP⟩ := trkF3_finite_margin
      (ι := {p : Fin n × Fin n // p.1 ≠ p.2}) hKc hKne
      (f := fun p s => (N : ℝ) ^ (-4 : ℝ) - ‖(Z s p.1.1).1 - (Z s p.1.2).1‖)
      (c := fun _ => 0)
      (fun p => continuousOn_const.sub
        ((hdist_cont p.1.1 p.1.2).mono (Icc_subset_Icc le_rfl ht.2)))
      (fun s hs p => by
        have hd := (hstrict s hs).2.2.2 p.1.1 p.1.2 p.2
        linarith)
    let δ : ℝ := min (min δB δV) (min δX δP)
    have hδpos : 0 < δ := lt_min (lt_min hδBpos hδVpos) (lt_min hδXpos hδPpos)
    obtain ⟨k, hk1, hkδ⟩ := trkF3_exists_nat_inv_le hδpos
    refine ⟨hinit, k, hk1, ?_⟩
    intro q hq0 hqt
    have hqK : (q : ℝ) ∈ Icc (0 : ℝ) t := ⟨hq0, hqt⟩
    have hkB : δ ≤ δB := le_trans (min_le_left _ _) (min_le_left _ _)
    have hkV : δ ≤ δV := le_trans (min_le_left _ _) (min_le_right _ _)
    have hkX : δ ≤ δX := le_trans (min_le_right _ _) (min_le_left _ _)
    have hkP : δ ≤ δP := le_trans (min_le_right _ _) (min_le_right _ _)
    have hδB' : (1 : ℝ) / (k : ℝ) ≤ δB := le_trans hkδ hkB
    have hδV' : (1 : ℝ) / (k : ℝ) ≤ δV := le_trans hkδ hkV
    have hδX' : (1 : ℝ) / (k : ℝ) ≤ δX := le_trans hkδ hkX
    have hδP' : (1 : ℝ) / (k : ℝ) ≤ δP := le_trans hkδ hkP
    refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i j hij => ?_⟩
    · have h := hδB (q : ℝ) hqK i
      linarith
    · have h := hδV (q : ℝ) hqK i
      linarith
    · have h := hδX (q : ℝ) hqK i
      linarith
    · have h := hδP (q : ℝ) hqK ⟨(i, j), hij⟩
      dsimp at h
      linarith
  · rintro ⟨hinit, k, hk1, hqall⟩
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    have hkinv_pos : 0 < (1 : ℝ) / (k : ℝ) := by positivity
    have hno_bad : ∀ s ∈ Icc (0 : ℝ) t, ¬ trkF1_bad φ m N b E Z s := by
      intro s hs
      have hBs : ∀ i : Fin n, ‖trkF1_c φ (trkF1_a N) N E Z s i‖ ≤
          trkF1_B b N - (1 : ℝ) / (k : ℝ) := by
        intro i
        exact trkF3_le_of_rat_le (T := T) (t := t) (c := trkF1_B b N - (1 : ℝ)/(k : ℝ))
          ht.1 ht.2 (f := fun r => ‖trkF1_c φ (trkF1_a N) N E Z r i‖)
          (hc_cont i) (fun q hq0 hqt => (hqall q hq0 hqt).1 i) hs
      have hVs : ∀ i : Fin n, ‖(Z s i).2‖ ≤ (N : ℝ) - (1 : ℝ) / (k : ℝ) := by
        intro i
        exact trkF3_le_of_rat_le (T := T) (t := t) (c := (N : ℝ) - (1 : ℝ)/(k : ℝ))
          ht.1 ht.2 (f := fun r => ‖(Z r i).2‖)
          ((hvel_cont i).norm) (fun q hq0 hqt => (hqall q hq0 hqt).2.1 i) hs
      have hXs : ∀ i : Fin n, ‖(Z s i).1‖ ≤ (N : ℝ) ^ (trkF1_J m) - (1 : ℝ)/(k : ℝ) := by
        intro i
        exact trkF3_le_of_rat_le (T := T) (t := t)
          (c := (N : ℝ) ^ (trkF1_J m) - (1 : ℝ)/(k : ℝ))
          ht.1 ht.2 (f := fun r => ‖(Z r i).1‖)
          ((hpos_cont i).norm) (fun q hq0 hqt => (hqall q hq0 hqt).2.2.1 i) hs
      have hDs : ∀ i j : Fin n, i ≠ j →
          (N : ℝ) ^ (-4 : ℝ) + (1 : ℝ) / (k : ℝ) ≤ ‖(Z s i).1 - (Z s j).1‖ := by
        intro i j hij
        have hle := trkF3_le_of_rat_le (T := T) (t := t)
          (c := -((1 : ℝ) / (k : ℝ)))
          ht.1 ht.2
          (f := fun r => (N : ℝ) ^ (-4 : ℝ) - ‖(Z r i).1 - (Z r j).1‖)
          (continuousOn_const.sub (hdist_cont i j))
          (fun q hq0 hqt => by
            have h := (hqall q hq0 hqt).2.2.2 i j hij
            linarith [h]) hs
        linarith
      have hnb : ¬((∃ i : Fin n, trkF1_B b N ≤ ‖trkF1_c φ (trkF1_a N) N E Z s i‖) ∨
          (∃ i : Fin n, (N : ℝ) ≤ ‖(Z s i).2‖) ∨
          (∃ i : Fin n, (N : ℝ) ^ (trkF1_J m) ≤ ‖(Z s i).1‖) ∨
          (∃ i j : Fin n, i ≠ j ∧ ‖(Z s i).1 - (Z s j).1‖ ≤ (N : ℝ) ^ (-4 : ℝ))) := by
        rintro (⟨i, hi⟩ | ⟨i, hi⟩ | ⟨i, hi⟩ | ⟨i, j, hij, hi⟩)
        · exact not_le_of_gt (lt_of_le_of_lt (hBs i) (sub_lt_self _ hkinv_pos)) hi
        · exact not_le_of_gt (lt_of_le_of_lt (hVs i) (sub_lt_self _ hkinv_pos)) hi
        · exact not_le_of_gt (lt_of_le_of_lt (hXs i) (sub_lt_self _ hkinv_pos)) hi
        · have hlt : (N : ℝ) ^ (-4 : ℝ) < ‖(Z s i).1 - (Z s j).1‖ :=
            lt_of_lt_of_le (lt_add_of_pos_right _ hkinv_pos) (hDs i j hij)
          exact not_le_of_gt hlt hi
      simpa [trkF1_bad] using hnb
    -- a small neighbourhood of `t` has no bad times either
    have hstrict_t := hno_bad t ⟨ht.1, le_rfl⟩
    unfold trkF1_bad at hstrict_t
    simp only [not_or, not_exists, not_le] at hstrict_t
    have hloc_cont_c : ∀ i : Fin n,
        ContinuousWithinAt (fun r => ‖trkF1_c φ (trkF1_a N) N E Z r i‖)
          (Icc (0 : ℝ) T) t :=
      fun i => hc_cont i t ht
    have hloc_cont_v : ∀ i : Fin n,
        ContinuousWithinAt (fun r => ‖(Z r i).2‖) (Icc (0 : ℝ) T) t :=
      fun i => (hvel_cont i).norm t ht
    have hloc_cont_x : ∀ i : Fin n,
        ContinuousWithinAt (fun r => ‖(Z r i).1‖) (Icc (0 : ℝ) T) t :=
      fun i => (hpos_cont i).norm t ht
    have hloc_cont_d : ∀ i j : Fin n,
        ContinuousWithinAt (fun r => (N : ℝ) ^ (-4 : ℝ) - ‖(Z r i).1 - (Z r j).1‖)
          (Icc (0 : ℝ) T) t :=
      fun i j => continuousWithinAt_const.sub ((hdist_cont i j) t ht)
    obtain ⟨δB, hδBpos, hδB⟩ := trkF3_local_margin
      (T := T) (f := fun i r => ‖trkF1_c φ (trkF1_a N) N E Z r i‖)
      (c := fun _ => trkF1_B b N) hloc_cont_c (fun i => hstrict_t.1 i)
    obtain ⟨δV, hδVpos, hδV⟩ := trkF3_local_margin
      (T := T) (f := fun i r => ‖(Z r i).2‖) (c := fun _ => (N : ℝ))
      hloc_cont_v (fun i => hstrict_t.2.1 i)
    obtain ⟨δX, hδXpos, hδX⟩ := trkF3_local_margin
      (T := T) (f := fun i r => ‖(Z r i).1‖) (c := fun _ => (N : ℝ) ^ (trkF1_J m))
      hloc_cont_x (fun i => hstrict_t.2.2.1 i)
    obtain ⟨δP, hδPpos, hδP⟩ := trkF3_local_margin
      (T := T) (ι := {p : Fin n × Fin n // p.1 ≠ p.2})
      (f := fun p r => (N : ℝ) ^ (-4 : ℝ) - ‖(Z r p.1.1).1 - (Z r p.1.2).1‖)
      (c := fun _ => 0) (fun p => hloc_cont_d p.1.1 p.1.2)
      (fun p => by
        have hnot := hstrict_t.2.2.2 p.1.1 p.1.2
        have hlt : (N : ℝ) ^ (-4 : ℝ) <
            ‖(Z t p.1.1).1 - (Z t p.1.2).1‖ :=
          lt_of_not_ge fun hle => hnot ⟨p.2, hle⟩
        change (N : ℝ) ^ (-4 : ℝ) -
          ‖(Z t p.1.1).1 - (Z t p.1.2).1‖ < 0
        linarith)
    let δ0 : ℝ := min (min δB δV) (min δX δP)
    have hδ0pos : 0 < δ0 := lt_min (lt_min hδBpos hδVpos) (lt_min hδXpos hδPpos)
    have hnear : ∀ u ∈ Icc (0 : ℝ) T, |u - t| < δ0 → ¬ trkF1_bad φ m N b E Z u := by
      intro u hu hdist
      have hduB : |u - t| < δB := lt_of_lt_of_le hdist
        (le_trans (min_le_left _ _) (min_le_left _ _))
      have hduV : |u - t| < δV := lt_of_lt_of_le hdist
        (le_trans (min_le_left _ _) (min_le_right _ _))
      have hduX : |u - t| < δX := lt_of_lt_of_le hdist
        (le_trans (min_le_right _ _) (min_le_left _ _))
      have hduP : |u - t| < δP := lt_of_lt_of_le hdist
        (le_trans (min_le_right _ _) (min_le_right _ _))
      have h1 := hδB u hu hduB
      have h2 := hδV u hu hduV
      have h3 := hδX u hu hduX
      have h4 := hδP u hu hduP
      have hnb : ¬((∃ i : Fin n, trkF1_B b N ≤ ‖trkF1_c φ (trkF1_a N) N E Z u i‖) ∨
          (∃ i : Fin n, (N : ℝ) ≤ ‖(Z u i).2‖) ∨
          (∃ i : Fin n, (N : ℝ) ^ (trkF1_J m) ≤ ‖(Z u i).1‖) ∨
          (∃ i j : Fin n, i ≠ j ∧ ‖(Z u i).1 - (Z u j).1‖ ≤ (N : ℝ) ^ (-4 : ℝ))) := by
        rintro (⟨i, hi⟩ | ⟨i, hi⟩ | ⟨i, hi⟩ | ⟨i, j, hij, hi⟩)
        · exact not_le_of_gt (h1 i) hi
        · exact not_le_of_gt (h2 i) hi
        · exact not_le_of_gt (h3 i) hi
        · have hd := h4 ⟨(i, j), hij⟩
          dsimp at hd
          linarith
      simpa [trkF1_bad] using hnb
    -- conclude `t < τ`
    unfold trkF1_tau
    rw [if_neg (not_not.mpr hinit)]
    by_cases hS : {s : ℝ | 0 ≤ s ∧ s ≤ T ∧ trkF1_bad φ m N b E Z s}.Nonempty
    · rw [dif_pos hS]
      let M : ℝ := min T (t + δ0 / 2)
      have hMgt : t < M := by
        by_contra hle
        have hMle : M ≤ t := le_of_not_gt hle
        obtain ⟨u0, hu0⟩ := hS
        have hu0_gt : t < u0 := by
          by_contra hleu
          have hu0le : u0 ≤ t := le_of_not_gt hleu
          exact hno_bad u0 ⟨hu0.1, hu0le⟩ hu0.2.2
        have hu0T : u0 ≤ T := hu0.2.1
        have hcases : T ≤ t ∨ t + δ0 / 2 ≤ t := by
          by_contra hc
          push Not at hc
          have hMgt' : t < M := lt_min hc.1 hc.2
          linarith
        rcases hcases with hTle | hble
        · have htT : t = T := le_antisymm ht.2 hTle
          linarith
        · linarith
      have hbound : ∀ u ∈ {s : ℝ | 0 ≤ s ∧ s ≤ T ∧ trkF1_bad φ m N b E Z s},
          M < u := by
        intro u hu
        by_contra hleu
        have hule : u ≤ M := le_of_not_gt hleu
        have huT : u ≤ T := hu.2.1
        have hu0 : 0 ≤ u := hu.1
        by_cases hut : u ≤ t
        · exact hno_bad u ⟨hu0, hut⟩ hu.2.2
        · have htlt : t < u := lt_of_not_ge hut
          have hu_close : |u - t| < δ0 := by
            rw [abs_of_pos (by linarith)]
            have hMle2 : M ≤ t + δ0 / 2 := min_le_right _ _
            have : u - t ≤ δ0 / 2 := by linarith
            linarith
          exact hnear u ⟨hu0, huT⟩ hu_close hu.2.2
      have hMle_sInf : M ≤ sInf {s : ℝ | 0 ≤ s ∧ s ≤ T ∧ trkF1_bad φ m N b E Z s} :=
        le_csInf hS (fun u hu => le_of_lt (hbound u hu))
      linarith
    · rw [dif_neg hS]
      linarith [ht.2]

end VPFPChaos.Tracking.F3
