module

public import VPFPChaos.Tracking.F3.Modulus
public import VPFPChaos.Tracking.F3.StopMesh
public import VPFPChaos.Tracking.F3.ContinuityRef
public import VPFPChaos.Tracking.F3.LTau
public import VPFPChaos.Tracking.F3.PathContinuous
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Block F3: `RefData` + time-Hölder variant of the `eq:stop` mesh assembly

This file contains the pathwise and measure-theoretic core of the stopping estimate
`ℙ(τ ≤ T) ≲ N^{-1}`.  It assumes the two F1 stop bounds, a time-zero `c`-stop bound, the
modulus bound, and the `N^{-10}` survival bound at every time in `[0,T]`; it covers
`{τ ≤ T}` by initial failure, the last three stops, a time-zero `c`-stop, or a finite mesh
of times at which `|c_i| ≥ B/2`.  The mesh step/count, `trkF3_previous_mesh` and
`trkF3_modulus_at_tau` are taken from production `F3.StopMesh` (no redeclaration).
-/

@[expose] public section

namespace VPFPChaos.Tracking.F3

open VPFPChaos
open VPFPChaos.Tracking
open VPFPChaos.Tracking.Interface
open CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Topology

/-- A neighbourhood of a non-bad time on which every stop condition still fails. -/
lemma trkF3_not_bad_near_ref
    (T C0 m κ : ℝ) (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ)
    {φ : Pos → ℝ} (hφ : trkF1_Mollifier φ) {ν : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    {N n : ℕ} {C₀' : ℝ} (hData : trkP3_RefData T C0 m κ ν C₀' N fIn W E γ)
    (CS : ℝ) (hCS : 0 ≤ CS)
    (hTime : ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos,
      ‖E s x - E t x‖ ≤ CS * |s - t| ^ (1 / 4 : ℝ))
    (hN : 2 ≤ N) (hnpos : 0 < n)
    {b M0 : ℝ} {z0 : Config n} {w : Noise n} {Z : ℝ → Config n}
    (hZs : trkF1_IsSolN N ν T z0 w Z)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (hnot : ¬ trkF1_bad φ m N b E Z t) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ Icc (0 : ℝ) T, |u - t| < δ →
      ¬ trkF1_bad φ m N b E Z u := by
  classical
  have hc_cont : ∀ i : Fin n,
      ContinuousOn (fun s : ℝ => ‖trkF1_c φ (trkF1_a N) N E Z s i‖) (Icc (0 : ℝ) T) :=
    fun i => (trkF3_c_continuousOn_of_refdata T C0 m κ hT hm hκ hφ hν0 hν1 hData CS hCS hTime
      (b := b) (M0 := M0) hN hZs i).norm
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
  have hstrict_t := hnot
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
      have hnotp := hstrict_t.2.2.2 p.1.1 p.1.2
      have hlt : (N : ℝ) ^ (-4 : ℝ) <
          ‖(Z t p.1.1).1 - (Z t p.1.2).1‖ :=
        lt_of_not_ge fun hle => hnotp ⟨p.2, hle⟩
      change (N : ℝ) ^ (-4 : ℝ) -
        ‖(Z t p.1.1).1 - (Z t p.1.2).1‖ < 0
      linarith)
  let δ0 : ℝ := min (min δB δV) (min δX δP)
  have hδ0pos : 0 < δ0 := lt_min (lt_min hδBpos hδVpos) (lt_min hδXpos hδPpos)
  refine ⟨δ0, hδ0pos, fun u hu hdist => ?_⟩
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


/-- At a finite first stopping time the bad predicate holds (by continuity along solutions). -/
lemma trkF3_bad_at_sInf_ref
    (T C0 m κ : ℝ) (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ)
    {φ : Pos → ℝ} (hφ : trkF1_Mollifier φ) {ν : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    {N n : ℕ} {C₀' : ℝ} (hData : trkP3_RefData T C0 m κ ν C₀' N fIn W E γ)
    (CS : ℝ) (hCS : 0 ≤ CS)
    (hTime : ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos,
      ‖E s x - E t x‖ ≤ CS * |s - t| ^ (1 / 4 : ℝ))
    (hN : 2 ≤ N) (hnpos : 0 < n)
    {b M0 : ℝ} {z0 : Config n} {w : Noise n} {Z : ℝ → Config n}
    (hZs : trkF1_IsSolN N ν T z0 w Z)
    (hS : {s : ℝ | 0 ≤ s ∧ s ≤ T ∧ trkF1_bad φ m N b E Z s}.Nonempty) :
    trkF1_bad φ m N b E Z
      (sInf {s : ℝ | 0 ≤ s ∧ s ≤ T ∧ trkF1_bad φ m N b E Z s}) := by
  classical
  let S : Set ℝ := {s : ℝ | 0 ≤ s ∧ s ≤ T ∧ trkF1_bad φ m N b E Z s}
  have hbdd : BddBelow S := ⟨0, fun x hx => hx.1⟩
  have hτ0 : 0 ≤ sInf S := le_csInf hS fun x hx => hx.1
  have hτT : sInf S ≤ T := by
    obtain ⟨u0, hu0⟩ := hS
    exact (csInf_le hbdd hu0).trans hu0.2.1
  by_contra hnot
  obtain ⟨δ, hδpos, hδ⟩ := trkF3_not_bad_near_ref T C0 m κ hT hm hκ hφ hν0 hν1
    hData CS hCS hTime hN hnpos (b := b) (M0 := M0) hZs ⟨hτ0, hτT⟩ hnot
  obtain ⟨u, _hu_anti, hu_tend, huS⟩ := exists_seq_tendsto_sInf hS hbdd
  obtain ⟨n0, hn0⟩ := Metric.tendsto_atTop.mp hu_tend δ hδpos
  have hclose : |u n0 - sInf S| < δ := by
    simpa [Real.dist_eq] using hn0 n0 le_rfl
  have hu_mem : u n0 ∈ S := huS n0
  exact hδ (u n0) ⟨hu_mem.1, hu_mem.2.1⟩ hclose hu_mem.2.2

/-- Pathwise cover of `{τ ≤ T}` by initial failure, the last three stops, a time-zero
`c`-stop, or a mesh point with `|c_i(s)| ≥ B/2`. -/
lemma trkF3_stop_pathwise_cover_ref
    (T C0 m κ : ℝ) (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ)
    {φ : Pos → ℝ} (hφ : trkF1_Mollifier φ) {ν : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    {N n : ℕ} {C₀' : ℝ} (hData : trkP3_RefData T C0 m κ ν C₀' N fIn W E γ)
    (CS : ℝ) (hCS : 0 ≤ CS)
    (hTime : ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos,
      ‖E s x - E t x‖ ≤ CS * |s - t| ^ (1 / 4 : ℝ))
    (hN : 2 ≤ N) (hnpos : 0 < n)
    {b M0 Cmod : ℝ} (hb : 0 < b) (hCmod : 0 ≤ Cmod)
    {z0 : Config n} {w : Noise n} {Z : ℝ → Config n}
    (hZs : trkF1_IsSolN N ν T z0 w Z)
    (hmod : trkF3_modulusOK φ m N b M0 T E Cmod Z)
    (hmodsmall : Cmod * ((N : ℝ) * (trkF1_a N) ^ (-(3 : ℝ)) * trkF3_meshStep N +
        (trkF3_meshStep N) ^ (1 / 4 : ℝ)) ≤ trkF1_B b N / 2)
    (hτT : trkF1_tau φ m N b M0 T E Z ≤ T) :
    (¬ trkF1_initOK N M0 (fun i : Fin n => (Z 0 i).1)) ∨
      (trkF1_initOK N M0 (fun i : Fin n => (Z 0 i).1) ∧
        ((∃ t ∈ Icc (0 : ℝ) T, trkF1_lastBad m N Z t) ∨
          (∃ i : Fin n, trkF1_B b N ≤
            ‖trkF1_c φ (trkF1_a N) N E Z 0 i‖) ∨
          (∃ k : ℕ, k < trkF3_meshCount T N ∧
            trkF3_survBad φ m N b M0 T E Z ((k : ℝ) * trkF3_meshStep N)))) := by
  classical
  by_cases hinit : trkF1_initOK N M0 (fun i : Fin n => (Z 0 i).1)
  · right
    refine ⟨hinit, ?_⟩
    let S : Set ℝ := {s : ℝ | 0 ≤ s ∧ s ≤ T ∧ trkF1_bad φ m N b E Z s}
    have htau_eq : trkF1_tau φ m N b M0 T E Z =
        if h : S.Nonempty then sInf S else T + 1 := by
      unfold trkF1_tau
      rw [if_neg (not_not.mpr hinit)]
    have hS : S.Nonempty := by
      by_contra hne
      have hτval : trkF1_tau φ m N b M0 T E Z = T + 1 := by
        rw [htau_eq, dif_neg hne]
      linarith
    have hτval : trkF1_tau φ m N b M0 T E Z = sInf S := by
      rw [htau_eq, dif_pos hS]
    have hτ0 : 0 ≤ sInf S := le_csInf hS (fun x (hx : x ∈ S) => hx.1)
    have hτT' : sInf S ≤ T := by
      obtain ⟨u0, hu0⟩ := hS
      exact (csInf_le ⟨0, fun x (hx : x ∈ S) => hx.1⟩ hu0).trans hu0.2.1
    have hbad : trkF1_bad φ m N b E Z (sInf S) :=
      trkF3_bad_at_sInf_ref T C0 m κ hT hm hκ hφ hν0 hν1 hData CS hCS hTime hN hnpos
        (b := b) (M0 := M0) hZs hS
    have hc_or_last : (∃ i : Fin n, trkF1_B b N ≤
        ‖trkF1_c φ (trkF1_a N) N E Z (sInf S) i‖) ∨
        trkF1_lastBad m N Z (sInf S) := by
      unfold trkF1_bad at hbad
      unfold trkF1_lastBad
      tauto
    have hτIcc : sInf S ∈ Icc (0 : ℝ) T := ⟨hτ0, hτT'⟩
    rcases hc_or_last with ⟨i, hi⟩ | hlast
    · -- c-stop at τ
      by_cases hτpos : 0 < sInf S
      · right; right
        have hstep_pos : 0 < trkF3_meshStep N := by
          dsimp [trkF3_meshStep]
          exact Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < N)) _
        obtain ⟨k, hk_lt, hk_le⟩ := trkF3_previous_mesh hτpos hstep_pos
        refine ⟨k, ?_, ?_⟩
        · -- index bound
          have hk_real_lt : (k : ℝ) < T / trkF3_meshStep N := by
            rw [lt_div_iff₀ hstep_pos]
            have hkT : (k : ℝ) * trkF3_meshStep N < T :=
              lt_of_lt_of_le (by simpa using hk_lt) hτT'
            exact hkT
          dsimp [trkF3_meshCount]
          exact Nat.lt_ceil.mpr hk_real_lt
        · -- |c_k| ≥ B/2
          let s : ℝ := (k : ℝ) * trkF3_meshStep N
          have hs0 : 0 ≤ s := by dsimp [s]; positivity
          have hsτ : s < sInf S := by simpa [s] using hk_lt
          have hsT : s ≤ T := le_trans hsτ.le hτT'
          have hsIcc : s ∈ Icc (0 : ℝ) T := ⟨hs0, hsT⟩
          have hc_cont : ContinuousOn (fun r : ℝ =>
              trkF1_c φ (trkF1_a N) N E Z r i) (Icc (0 : ℝ) T) :=
            trkF3_c_continuousOn_of_refdata T C0 m κ hT hm hκ hφ hν0 hν1 hData CS hCS hTime
              (b := b) (M0 := M0) hN hZs i
          have hτeqtau : sInf S = trkF1_tau φ m N b M0 T E Z := hτval.symm
          have hmod_at := trkF3_modulus_at_tau (φ := φ) (m := m) (N := N)
            (b := b) (M0 := M0) (T := T) (E := E) (Z := Z) (C := Cmod) (i := i)
            hN hmod hc_cont hCmod hs0 hsτ hτT' hτeqtau
          have hdiff_le : ‖trkF1_c φ (trkF1_a N) N E Z (sInf S) i -
              trkF1_c φ (trkF1_a N) N E Z s i‖ ≤
              Cmod * ((N : ℝ) * (trkF1_a N) ^ (-(3 : ℝ)) * trkF3_meshStep N +
                (trkF3_meshStep N) ^ (1 / 4 : ℝ)) := by
            refine hmod_at.trans (mul_le_mul_of_nonneg_left ?_ hCmod)
            have hτs_le : sInf S - s ≤ trkF3_meshStep N := by
              have h := hk_le
              dsimp [s]
              linarith
            have hτs_nn : 0 ≤ sInf S - s := by linarith
            have hNcoef_nn : 0 ≤ (N : ℝ) * (trkF1_a N) ^ (-(3 : ℝ)) := by
              have := VPFPChaos.Tracking.F2.trkF2_a_pos N hN
              positivity
            have h1 : (N : ℝ) * (trkF1_a N) ^ (-(3 : ℝ)) *
                (sInf S - s) ≤
                (N : ℝ) * (trkF1_a N) ^ (-(3 : ℝ)) * trkF3_meshStep N :=
              mul_le_mul_of_nonneg_left hτs_le hNcoef_nn
            have h2 : (sInf S - s) ^ (1 / 4 : ℝ) ≤
                (trkF3_meshStep N) ^ (1 / 4 : ℝ) :=
              Real.rpow_le_rpow hτs_nn hτs_le (by norm_num)
            exact add_le_add h1 h2
          have hhalf : ‖trkF1_c φ (trkF1_a N) N E Z (sInf S) i -
              trkF1_c φ (trkF1_a N) N E Z s i‖ ≤ trkF1_B b N / 2 :=
            hdiff_le.trans hmodsmall
          have hci_s : trkF1_B b N / 2 ≤
              ‖trkF1_c φ (trkF1_a N) N E Z s i‖ := by
            have htri : ‖trkF1_c φ (trkF1_a N) N E Z (sInf S) i‖ ≤
                ‖trkF1_c φ (trkF1_a N) N E Z s i‖ +
                  ‖trkF1_c φ (trkF1_a N) N E Z (sInf S) i -
                    trkF1_c φ (trkF1_a N) N E Z s i‖ := by
              have h := norm_add_le
                (trkF1_c φ (trkF1_a N) N E Z s i)
                (trkF1_c φ (trkF1_a N) N E Z (sInf S) i -
                  trkF1_c φ (trkF1_a N) N E Z s i)
              have heq : trkF1_c φ (trkF1_a N) N E Z s i +
                  (trkF1_c φ (trkF1_a N) N E Z (sInf S) i -
                    trkF1_c φ (trkF1_a N) N E Z s i) =
                  trkF1_c φ (trkF1_a N) N E Z (sInf S) i := by abel
              rwa [heq] at h
            linarith
          have hsτ_tau : s < trkF1_tau φ m N b M0 T E Z := by
            rw [hτval]; exact hsτ
          unfold trkF3_survBad
          exact ⟨hsτ_tau, i, hci_s⟩
      · -- τ = 0: time-zero c-stop
        right; left
        have hτzero : sInf S = 0 := le_antisymm (le_of_not_gt hτpos) hτ0
        refine ⟨i, ?_⟩
        have hi' : trkF1_B b N ≤
            ‖trkF1_c φ (trkF1_a N) N E Z (sInf S) i‖ := hi
        simpa [hτzero] using hi'
    · -- last three stops at τ
      left
      exact ⟨sInf S, hτIcc, hlast⟩
  · left
    exact hinit

end VPFPChaos.Tracking.F3
