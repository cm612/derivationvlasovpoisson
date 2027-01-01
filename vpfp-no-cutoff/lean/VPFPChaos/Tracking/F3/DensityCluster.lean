module

public import VPFPChaos.Tracking.Interface.F3
public import VPFPChaos.Tracking.F3.DensityBound
public import VPFPChaos.Tracking.F3.KaBound

/-!
# Block F3: deterministic density-failure cluster reduction

The density-failure estimate of `VPFP-tracking.tex` (L404--412) starts from the
observation that if the fresh-cloud density `M_{s,t}` exceeds the threshold `C` at some
point `x`, then at least `j = ceil (C_* N a^3)` particles lie within distance `a / 2`
of `x` (hence pairwise within distance `a`).  This file proves that deterministic
implication for the repaired `trkF3All` interface, with the explicit threshold
`C * N * a^3 / M`, where `M` bounds the mollifier `φ`.

Main declarations: `trkF3_freshPos`, `trkF3_densityBad_cluster`,
`trkF3_densityBad_cluster_card`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.F3

open VPFPChaos
open VPFPChaos.Tracking
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.A1
open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal BigOperators

/-- The fresh reference position of particle `i` started from `Z s`. -/
noncomputable def trkF3_freshPos (G : trkF2_FlowMap) {n : ℕ} (Z : ℝ → Config n)
    (s t : ℝ) (w' : Fin n → C(ℝ≥0, Pos)) (i : Fin n) : Pos :=
  ((G s t (Z s i) (w' i)) t).1

/-- The fresh-cloud density written with `trkF3_freshPos`. -/
lemma trkF3_M_eq_freshPos (φ : Pos → ℝ) (a : ℝ) (N : ℕ)
    (G : trkF2_FlowMap) {n : ℕ} (Z : ℝ → Config n) (s t : ℝ)
    (w' : Fin n → C(ℝ≥0, Pos)) (x : Pos) :
    trkF3_M φ a N G Z s t w' x =
      (N : ℝ)⁻¹ * ∑ i : Fin n,
        trkF1_phiA φ a (x - trkF3_freshPos G Z s t w' i) := rfl

/-- A nonzero value of `φ_a` forces distance at most `a / 2`. -/
lemma trkF3_phiA_support {φ : Pos → ℝ} (hφ : trkF1_Mollifier φ) {a : ℝ} (ha : 0 < a)
    {x : Pos} (hx : trkF1_phiA φ a x ≠ 0) : ‖x‖ ≤ a / 2 :=
  trkA1_phiA_support (trkF3_F1_mollifier_A1 hφ) ha hx

/-- **Deterministic density-failure cluster**: if `|M_{s,t}(x)| > C` at some point `x`,
then the set `S` of particles whose mollified contribution at `x` does not vanish has
cardinality strictly larger than `C N a^3 / M`, and all its fresh positions lie within
`a / 2` of `x`, hence pairwise within `a`. -/
theorem trkF3_densityBad_cluster
    {φ : Pos → ℝ} (hφ : trkF1_Mollifier φ) {M : ℝ} (hM : 0 < M)
    (hMb : ∀ y : Pos, |φ y| ≤ M) {a : ℝ} (ha : 0 < a)
    {N : ℕ} (hN : 1 ≤ N) {n : ℕ} (hn : n ≤ N)
    (G : trkF2_FlowMap) (Z : ℝ → Config n) (s t : ℝ)
    (w' : Fin n → C(ℝ≥0, Pos)) {C : ℝ} (hC : 0 < C)
    (hbad : trkF3_densityBad φ a N C G Z s t w') :
    ∃ x : Pos, ∃ S : Finset (Fin n),
      C * (N : ℝ) * a ^ 3 / M < (S.card : ℝ) ∧
        (∀ i ∈ S, ‖x - trkF3_freshPos G Z s t w' i‖ ≤ a / 2) ∧
        (∀ i ∈ S, ∀ j ∈ S,
          ‖trkF3_freshPos G Z s t w' i - trkF3_freshPos G Z s t w' j‖ ≤ a) := by
  classical
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have ha3pos : (0 : ℝ) < a ^ 3 := pow_pos ha 3
  have ha_neg3 : a ^ (-3 : ℝ) = (a ^ 3)⁻¹ := by
    rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg ha.le, Real.rpow_natCast]
  have ha3inv_pos : (0 : ℝ) < a ^ (-3 : ℝ) := by
    rw [ha_neg3]; positivity
  -- Extract the failure point.
  unfold trkF3_densityBad at hbad
  push Not at hbad
  obtain ⟨x, hx⟩ := hbad
  -- The labels contributing at `x`.
  let S : Finset (Fin n) :=
    Finset.univ.filter (fun i : Fin n =>
      trkF1_phiA φ a (x - trkF3_freshPos G Z s t w' i) ≠ 0)
  refine ⟨x, S, ?_, ?_, ?_⟩
  · -- Cardinality bound.
    have hsum_eq : ∑ i : Fin n, trkF1_phiA φ a (x - trkF3_freshPos G Z s t w' i) =
        ∑ i ∈ S, trkF1_phiA φ a (x - trkF3_freshPos G Z s t w' i) := by
      have hS : S = Finset.univ.filter (fun i : Fin n =>
          trkF1_phiA φ a (x - trkF3_freshPos G Z s t w' i) ≠ 0) := rfl
      rw [hS, Finset.sum_filter]
      refine (Finset.sum_congr rfl fun i _hi => ?_).symm
      by_cases h : trkF1_phiA φ a (x - trkF3_freshPos G Z s t w' i) ≠ 0
      · simp [h]
      · have h0 : trkF1_phiA φ a (x - trkF3_freshPos G Z s t w' i) = 0 :=
          not_not.mp h
        simp [h0]
    have hterm : ∀ i ∈ S,
        |trkF1_phiA φ a (x - trkF3_freshPos G Z s t w' i)| ≤ M * a ^ (-3 : ℝ) := by
      intro i _hi
      exact trkF3_phiA_abs_le hM.le hMb ha _
    have habs : |trkF3_M φ a N G Z s t w' x| ≤
        (N : ℝ)⁻¹ * ((S.card : ℝ) * (M * a ^ (-3 : ℝ))) := by
      rw [trkF3_M_eq_freshPos, abs_mul, abs_inv, abs_of_pos hNpos, hsum_eq]
      have h1 : |∑ i ∈ S, trkF1_phiA φ a (x - trkF3_freshPos G Z s t w' i)|
          ≤ ∑ i ∈ S, |trkF1_phiA φ a (x - trkF3_freshPos G Z s t w' i)| :=
        Finset.abs_sum_le_sum_abs _ _
      have h2 : ∑ i ∈ S, |trkF1_phiA φ a (x - trkF3_freshPos G Z s t w' i)|
          ≤ ∑ _i ∈ S, (M * a ^ (-3 : ℝ)) :=
        Finset.sum_le_sum hterm
      have h3 : ∑ _i ∈ S, (M * a ^ (-3 : ℝ)) = (S.card : ℝ) * (M * a ^ (-3 : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      calc (N : ℝ)⁻¹ * |∑ i ∈ S, trkF1_phiA φ a (x - trkF3_freshPos G Z s t w' i)|
          ≤ (N : ℝ)⁻¹ * ∑ i ∈ S,
              |trkF1_phiA φ a (x - trkF3_freshPos G Z s t w' i)| :=
            mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hNpos).le
        _ ≤ (N : ℝ)⁻¹ * ((S.card : ℝ) * (M * a ^ (-3 : ℝ))) := by
            rw [← h3]
            exact mul_le_mul_of_nonneg_left h2 (inv_pos.mpr hNpos).le
    -- Multiply the strict bound by `N` and `a ^ 3`, then divide by `M`.
    have hstrict : C < (N : ℝ)⁻¹ * ((S.card : ℝ) * (M * a ^ (-3 : ℝ))) :=
      lt_of_lt_of_le hx habs
    have h1 : C * (N : ℝ) < (S.card : ℝ) * (M * a ^ (-3 : ℝ)) := by
      have h1' := mul_lt_mul_of_pos_left hstrict hNpos
      have hNmul : (N : ℝ) * ((N : ℝ)⁻¹ * ((S.card : ℝ) * (M * a ^ (-3 : ℝ)))) =
          (S.card : ℝ) * (M * a ^ (-3 : ℝ)) := by
        rw [← mul_assoc, mul_inv_cancel₀ hNpos.ne', one_mul]
      calc C * (N : ℝ) = (N : ℝ) * C := mul_comm _ _
        _ < (N : ℝ) * ((N : ℝ)⁻¹ * ((S.card : ℝ) * (M * a ^ (-3 : ℝ)))) := h1'
        _ = (S.card : ℝ) * (M * a ^ (-3 : ℝ)) := hNmul
    have h2 : C * (N : ℝ) * a ^ 3 < (S.card : ℝ) * M := by
      have hmul := mul_lt_mul_of_pos_right h1 ha3pos
      have hpow : a ^ (-3 : ℝ) * a ^ 3 = 1 := by
        rw [ha_neg3, inv_mul_cancel₀ (ne_of_gt ha3pos)]
      calc C * (N : ℝ) * a ^ 3
          < ((S.card : ℝ) * (M * a ^ (-3 : ℝ))) * a ^ 3 := hmul
        _ = (S.card : ℝ) * M := by
            rw [mul_assoc, mul_assoc (M), hpow, mul_one]
    rw [div_lt_iff₀ hM]
    exact h2
  · -- Support of `φ_a` around `x`.
    intro i hi
    have hne : trkF1_phiA φ a (x - trkF3_freshPos G Z s t w' i) ≠ 0 := by
      simpa [S] using hi
    exact trkF3_phiA_support hφ ha hne
  · -- Pairwise distance at most `a`.
    intro i hi j hj
    have hxi : ‖x - trkF3_freshPos G Z s t w' i‖ ≤ a / 2 := by
      have hne : trkF1_phiA φ a (x - trkF3_freshPos G Z s t w' i) ≠ 0 := by
        simpa [S] using hi
      exact trkF3_phiA_support hφ ha hne
    have hxj : ‖x - trkF3_freshPos G Z s t w' j‖ ≤ a / 2 := by
      have hne : trkF1_phiA φ a (x - trkF3_freshPos G Z s t w' j) ≠ 0 := by
        simpa [S] using hj
      exact trkF3_phiA_support hφ ha hne
    have hdecomp : trkF3_freshPos G Z s t w' i - trkF3_freshPos G Z s t w' j =
        (trkF3_freshPos G Z s t w' i - x) + (x - trkF3_freshPos G Z s t w' j) := by abel
    rw [hdecomp]
    have htri := norm_add_le (trkF3_freshPos G Z s t w' i - x)
      (x - trkF3_freshPos G Z s t w' j)
    rw [norm_sub_rev (trkF3_freshPos G Z s t w' i) x] at htri
    linarith

/-- **Cardinality form**: for any target size `j` with `j ≤ C N a^3 / M`, a density
failure produces a set of `j` labels whose fresh positions are pairwise within `a`. -/
theorem trkF3_densityBad_cluster_card
    {φ : Pos → ℝ} (hφ : trkF1_Mollifier φ) {M : ℝ} (hM : 0 < M)
    (hMb : ∀ y : Pos, |φ y| ≤ M) {a : ℝ} (ha : 0 < a)
    {N : ℕ} (hN : 1 ≤ N) {n : ℕ} (hn : n ≤ N)
    (G : trkF2_FlowMap) (Z : ℝ → Config n) (s t : ℝ)
    (w' : Fin n → C(ℝ≥0, Pos)) {C : ℝ} (hC : 0 < C)
    (hbad : trkF3_densityBad φ a N C G Z s t w')
    {j : ℕ} (hj : (j : ℝ) ≤ C * (N : ℝ) * a ^ 3 / M) :
    ∃ x : Pos, ∃ S : Finset (Fin n),
      j ≤ S.card ∧
        (∀ i ∈ S, ‖x - trkF3_freshPos G Z s t w' i‖ ≤ a / 2) ∧
        (∀ i ∈ S, ∀ j' ∈ S,
          ‖trkF3_freshPos G Z s t w' i - trkF3_freshPos G Z s t w' j'‖ ≤ a) := by
  obtain ⟨x, S, hcard, hball, hpair⟩ :=
    trkF3_densityBad_cluster hφ hM hMb ha hN hn G Z s t w' hC hbad
  refine ⟨x, S, ?_, hball, hpair⟩
  have hlt : (j : ℝ) < (S.card : ℝ) := lt_of_le_of_lt hj hcard
  exact le_of_lt (by exact_mod_cast hlt)

end VPFPChaos.Tracking.F3
