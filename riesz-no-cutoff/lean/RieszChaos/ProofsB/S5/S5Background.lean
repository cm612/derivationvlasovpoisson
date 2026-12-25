module

public import RieszChaos.ProofsB.S5.S5OneStep

/-!
# S5 iterate closeness: the induction of section 4 (i)

This module assembles the one-step estimate `prediction_update_step_close`
along the recursive background and tested updates of the explicit
prediction (`Estimates/SignDefsPart2.lean`).
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

namespace RieszChaos

lemma erase_predictionIndexSet_eq_predictionOmitIndex {N : ℕ} (i j k : Fin N) :
    (predictionIndexSet i j).erase k = predictionOmitIndex k i j := by
  ext l
  simp only [Finset.mem_erase, mem_predictionIndexSet, mem_predictionOmitIndex]

lemma predictionOmitIndex_self_eq_predictionIndexSet {N : ℕ} {i j start other : Fin N}
    (hstart : start = i ∨ start = j) (hother : other = i ∨ other = j)
    (hne : start ≠ other) :
    predictionOmitIndex start other other = predictionIndexSet i j := by
  rcases hstart with rfl | rfl <;> rcases hother with rfl | rfl
  · exact False.elim (hne rfl)
  · ext l
    simp only [mem_predictionOmitIndex, mem_predictionIndexSet]
    tauto
  · ext l
    simp only [mem_predictionOmitIndex, mem_predictionIndexSet]
    tauto
  · exact False.elim (hne rfl)

lemma backgroundPath_zero_eq (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow)
    (Φ : ℝ → ℝ → Phase → Phase) (n : ℕ) (s : ℝ) (N : ℕ) (i j k : Fin N)
    (u : ℝ) (Z : Config N) :
    backgroundPath α χ row Φ n s N i j 0 k u Z = independentPath Φ s u (Z k) := rfl

lemma backgroundPath_succ_eq_of_mem {α : ℝ} (χ : ℝ → ℝ) (row : ScalesRow)
    (Φ : ℝ → ℝ → Phase → Phase) {n : ℕ} {s : ℝ} {N : ℕ} {i j k : Fin N}
    (hk : k ∈ predictionIndexSet i j) (t : ℕ) (u : ℝ) (Z : Config N) :
    backgroundPath α χ row Φ n s N i j (t + 1) k u Z =
      integralUpdate
        (fun r => ((N : ℝ)⁻¹) • ∑ p' ∈ predictionOmitIndex k i j,
          predictionQ α χ row N (if t + 1 = n then signBPrime row N else signB row N)
            (position (backgroundPath α χ row Φ n s N i j t k r Z -
              backgroundPath α χ row Φ n s N i j t p' r Z))
            (velocity (backgroundPath α χ row Φ n s N i j t k r Z -
              backgroundPath α χ row Φ n s N i j t p' r Z)))
        (Z k) u := by
  have hki : k ≠ i := (mem_predictionIndexSet.mp hk).1
  have hkj : k ≠ j := (mem_predictionIndexSet.mp hk).2
  conv_lhs => unfold backgroundPath
  rw [dif_neg (by tauto : ¬ (k = i ∨ k = j))]
  simp only [erase_predictionIndexSet_eq_predictionOmitIndex]

lemma backgroundPath_succ_eq_of_not_mem {α : ℝ} (χ : ℝ → ℝ) (row : ScalesRow)
    (Φ : ℝ → ℝ → Phase → Phase) {n : ℕ} {s : ℝ} {N : ℕ} {i j k : Fin N}
    (hk : k ∉ predictionIndexSet i j) (t : ℕ) (u : ℝ) (Z : Config N) :
    backgroundPath α χ row Φ n s N i j (t + 1) k u Z = independentPath Φ s u (Z k) := by
  have hkij : k = i ∨ k = j := by
    by_contra h
    push_neg at h
    exact hk (mem_predictionIndexSet.mpr h)
  conv_lhs => unfold backgroundPath
  rw [dif_pos hkij]

/-- Induction for the coarse (`l = b`) background iterates of `eq:update`:
all `t < n` iterates stay within `2 (b/b') C N^{-a_0+κ}` in the scaled
coordinates `(X,hV)/b'`, and remain continuous in time. -/
theorem backgroundPath_coarse_close
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (flow : IndependentVlasovFlow α T f)
    {s C : ℝ} {N : ℕ} {Z : Config N}
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) < 1) (hN : 1 ≤ N)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    (hC : 0 ≤ C) (hgood : PredictionGood C α T f χ flow s N Z)
    (hQ0 : PredictionScaledForceDerivInput α χ row N (signB row N) 1)
    (hEcontAll : ∀ k : Fin N, ContinuousOn
      (fun r : ℝ => rieszField α f (s + r)
        (position (independentPath flow.Φ s r (Z k))))
      (Set.Icc (0 : ℝ) (signH row N)))
    {i j : Fin N} (n : ℕ)
    (hsmall : 36 * (hQ0.C 1) * C * predictionTarget row N 0 ≤ 1)
    (hεmaj : signBPrime row N *
      (2 * (2 * (signB row N / signBPrime row N) * (C * predictionTarget row N 0))) *
        (predictionP row + 1) ≤ signB row N / 2) :
    ∀ t : ℕ, t < n →
      (∀ k : Fin N, ∀ r ∈ Set.Icc (0 : ℝ) (signH row N),
        ‖scalePhase (signBPrime row N) (signH row N)
          (backgroundPath α χ row flow.Φ n s N i j t k r Z -
            independentPath flow.Φ s r (Z k))‖ ≤
          2 * (signB row N / signBPrime row N) * (C * predictionTarget row N 0)) ∧
      (∀ k : Fin N, ContinuousOn
        (fun r : ℝ => backgroundPath α χ row flow.Φ n s N i j t k r Z)
        (Set.Icc (0 : ℝ) (signH row N))) := by
  let b : ℝ := signBPrime row N
  let h : ℝ := signH row N
  let bc : ℝ := signB row N
  let T0 : ℝ := C * predictionTarget row N 0
  let εc : ℝ := 2 * (bc / b) * T0
  have hbpos : 0 < b := signBPrime_pos' row hN
  have hhpos : 0 < h := signH_pos'' row hN
  have hhle : h ≤ 1 := signH_le_one'' row hrow hN
  have hbcpos : 0 < bc := signB_pos' row hN
  have hT0nn : 0 ≤ T0 := by
    have htp : 0 < predictionTarget row N 0 := predictionTarget_pos row hrow hN 0
    exact mul_nonneg hC htp.le
  have hεcnn : 0 ≤ εc := by
    have hr : 0 ≤ bc / b := div_nonneg hbcpos.le hbpos.le
    exact mul_nonneg (mul_nonneg (by norm_num) hr) hT0nn
  have hC1nn : 0 ≤ hQ0.C 1 := hQ0.C_nonneg 1
  have hsum_bound : (bc / b) * T0 + 18 * (hQ0.C 1) * T0 * εc ≤ εc := by
    have hA : 0 ≤ (bc / b) * T0 :=
      mul_nonneg (div_nonneg hbcpos.le hbpos.le) hT0nn
    have hsmall' : 36 * (hQ0.C 1) * T0 ≤ 1 := by simpa [T0, mul_assoc] using hsmall
    have hmul : 36 * (hQ0.C 1) * T0 * ((bc / b) * T0) ≤ 1 * ((bc / b) * T0) :=
      mul_le_mul_of_nonneg_right hsmall' hA
    dsimp [εc]
    nlinarith [hmul]
  intro t
  induction t with
  | zero =>
    intro _
    constructor
    · intro k r hr
      rw [show backgroundPath α χ row flow.Φ n s N i j 0 k r Z =
          independentPath flow.Φ s r (Z k) from rfl]
      simp only [sub_self]
      simp only [scalePhase_zero, norm_zero, b, h, bc, T0]
      exact hεcnn
    · intro k
      change ContinuousOn (fun r : ℝ => independentPath flow.Φ s r (Z k))
        (Set.Icc (0 : ℝ) (signH row N))
      exact continuousOn_independentPath flow.characteristic hs hT hhle (Z k)
  | succ t ih =>
    intro hlt
    have ht_lt : t < n := Nat.lt_of_succ_lt hlt
    have hne : t + 1 ≠ n := Nat.ne_of_lt hlt
    obtain ⟨hclose_ih, hcont_ih⟩ := ih ht_lt
    constructor
    · intro k r hr
      by_cases hk : k ∈ predictionIndexSet i j
      · have hγclose : ∀ k' : Fin N, ∀ r' ∈ Set.Icc (0 : ℝ) (signH row N),
            ‖scalePhase (signBPrime row N) (signH row N)
              (backgroundPath α χ row flow.Φ n s N i j t k' r' Z -
                independentPath flow.Φ s r' (Z k'))‖ ≤ εc := by
          intro k' r' hr'
          simpa [εc, b, h, bc, T0] using hclose_ih k' r' hr'
        have hstep := prediction_update_step_close (flow := flow) (s := s) (C := C)
          (N := N) (Z := Z) hχ hrow hd hN hs hT hC hgood 0 hQ0 k i j
          (fun k' r' => backgroundPath α χ row flow.Φ n s N i j t k' r' Z)
          hcont_ih (u := r) (ε := εc) hr hεcnn hγclose
          (by simpa [predictionRadii_zero] using hεmaj) (hEcontAll k)
        have hbpeq := backgroundPath_succ_eq_of_mem (α := α) (n := n) (s := s) (Φ := flow.Φ) χ row hk t r Z
        rw [hbpeq]
        simp only [if_neg hne]
        refine hstep.trans ?_
        simpa [predictionRadii_zero, εc, T0, bc, b] using hsum_bound
      · have hb : backgroundPath α χ row flow.Φ n s N i j (t + 1) k r Z =
            independentPath flow.Φ s r (Z k) :=
          backgroundPath_succ_eq_of_not_mem (α := α) (n := n) (s := s) χ row flow.Φ hk t r Z
        rw [hb]
        simp only [sub_self]
        simp only [scalePhase_zero, norm_zero, b, h, bc, T0]
        exact hεcnn
    · intro k
      by_cases hk : k ∈ predictionIndexSet i j
      · -- continuity of the update
        let S : Finset (Fin N) := predictionOmitIndex k i j
        let rhs : ℝ → Pos := fun r => ((N : ℝ)⁻¹) • ∑ p' ∈ S,
          predictionQ α χ row N (if t + 1 = n then signBPrime row N else signB row N)
            (position (backgroundPath α χ row flow.Φ n s N i j t k r Z -
              backgroundPath α χ row flow.Φ n s N i j t p' r Z))
            (velocity (backgroundPath α χ row flow.Φ n s N i j t k r Z -
              backgroundPath α χ row flow.Φ n s N i j t p' r Z))
        have hrhs : ContinuousOn rhs (Set.Icc (0 : ℝ) h) := by
          have hQsum : ContinuousOn (fun r : ℝ => ∑ p' ∈ S,
              predictionQ α χ row N (if t + 1 = n then signBPrime row N else signB row N)
                (position (backgroundPath α χ row flow.Φ n s N i j t k r Z -
                  backgroundPath α χ row flow.Φ n s N i j t p' r Z))
                (velocity (backgroundPath α χ row flow.Φ n s N i j t k r Z -
                  backgroundPath α χ row flow.Φ n s N i j t p' r Z)))
              (Set.Icc (0 : ℝ) h) := by
            refine continuousOn_finsetSum S (fun p' hp' => ?_)
            exact continuousOn_predictionQ_comp hχ
              ((hcont_ih k).sub (hcont_ih p'))
          have hsm := continuousOn_smul_const_fun hQsum (N : ℝ)⁻¹
          simpa [rhs, S] using hsm
        have hintcont := continuousOn_integralUpdate rhs (Z k) hhpos.le hrhs
        have heqfun : (fun r : ℝ => backgroundPath α χ row flow.Φ n s N i j (t + 1) k r Z) =
            fun r => integralUpdate rhs (Z k) r := by
          funext r
          rw [backgroundPath_succ_eq_of_mem (α := α) (n := n) (s := s) (Φ := flow.Φ) χ row hk t r Z]
        rw [heqfun]
        exact hintcont
      · have hb : ∀ r : ℝ, backgroundPath α χ row flow.Φ n s N i j (t + 1) k r Z =
            independentPath flow.Φ s r (Z k) :=
          fun r => backgroundPath_succ_eq_of_not_mem (α := α) (n := n) (s := s) χ row flow.Φ hk t r Z
        have heqfun : (fun r : ℝ => backgroundPath α χ row flow.Φ n s N i j (t + 1) k r Z) =
            fun r => independentPath flow.Φ s r (Z k) := by
          funext r; exact hb r
        rw [heqfun]
        exact continuousOn_independentPath flow.characteristic hs hT (by simpa [h] using hhle) (Z k)

/-- The last background update (`l = b'`) of `eq:update`: its scaled
displacement is `O(N^{a_1+κ})`, i.e. `2 C N^{a_1+κ}`, in `(X,hV)/b'`. -/
theorem backgroundPath_final_close
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (flow : IndependentVlasovFlow α T f)
    {s C : ℝ} {N : ℕ} {Z : Config N}
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) < 1) (hN : 1 ≤ N)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    (hC : 0 ≤ C) (hgood : PredictionGood C α T f χ flow s N Z)
    (hQ0 : PredictionScaledForceDerivInput α χ row N (signB row N) 1)
    (hQ1 : PredictionScaledForceDerivInput α χ row N (signBPrime row N) 1)
    (hEcontAll : ∀ k : Fin N, ContinuousOn
      (fun r : ℝ => rieszField α f (s + r)
        (position (independentPath flow.Φ s r (Z k))))
      (Set.Icc (0 : ℝ) (signH row N)))
    {i j : Fin N} {n : ℕ} (hn : 1 ≤ n)
    (hsmall : 36 * (hQ0.C 1) * C * predictionTarget row N 0 ≤ 1)
    (hεmaj : signBPrime row N *
      (2 * (2 * (signB row N / signBPrime row N) * (C * predictionTarget row N 0))) *
        (predictionP row + 1) ≤ signB row N / 2)
    (hsmall_fine : 18 * (hQ1.C 1) *
      (2 * (signB row N / signBPrime row N) * (C * predictionTarget row N 0)) ≤ 1)
    (hεmaj_fine : signBPrime row N *
      (2 * (2 * (signB row N / signBPrime row N) * (C * predictionTarget row N 0))) *
        (predictionP row + 1) ≤ signBPrime row N / 2) :
    (∀ k : Fin N, ∀ r ∈ Set.Icc (0 : ℝ) (signH row N),
      ‖scalePhase (signBPrime row N) (signH row N)
        (backgroundPath α χ row flow.Φ n s N i j n k r Z -
          independentPath flow.Φ s r (Z k))‖ ≤
        2 * (C * predictionTarget row N 1)) ∧
    (∀ k : Fin N, ContinuousOn
      (fun r : ℝ => backgroundPath α χ row flow.Φ n s N i j n k r Z)
      (Set.Icc (0 : ℝ) (signH row N))) := by
  let b : ℝ := signBPrime row N
  let h : ℝ := signH row N
  let bc : ℝ := signB row N
  let T0 : ℝ := C * predictionTarget row N 0
  let T1 : ℝ := C * predictionTarget row N 1
  let εc : ℝ := 2 * (bc / b) * T0
  let εf : ℝ := 2 * T1
  have hbpos : 0 < b := signBPrime_pos' row hN
  have hhpos : 0 < h := signH_pos'' row hN
  have hhle : h ≤ 1 := signH_le_one'' row hrow hN
  have hbcpos : 0 < bc := signB_pos' row hN
  have hT1nn : 0 ≤ T1 := by
    have htp : 0 < predictionTarget row N 1 := predictionTarget_pos row hrow hN 1
    exact mul_nonneg hC htp.le
  have hεfnn : 0 ≤ εf := by dsimp [εf]; positivity
  have hlt : n - 1 < n := Nat.sub_one_lt (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hn))
  have hsub : n - 1 + 1 = n := Nat.sub_add_cancel hn
  obtain ⟨hclose_ih, hcont_ih⟩ := backgroundPath_coarse_close (flow := flow)
    (s := s) (C := C) (N := N) (Z := Z) hχ hrow hd hN hs hT hC hgood hQ0 hEcontAll
    n hsmall hεmaj (n - 1) hlt
  have hγclose : ∀ k' : Fin N, ∀ r' ∈ Set.Icc (0 : ℝ) (signH row N),
      ‖scalePhase (signBPrime row N) (signH row N)
        (backgroundPath α χ row flow.Φ n s N i j (n - 1) k' r' Z -
          independentPath flow.Φ s r' (Z k'))‖ ≤ εc := by
    intro k' r' hr'
    simpa [εc, b, h, bc, T0] using hclose_ih k' r' hr'
  have hT1eq : C * predictionTarget row N 1 = T1 := rfl
  constructor
  · intro k r hr
    by_cases hk : k ∈ predictionIndexSet i j
    · have hstep := prediction_update_step_close (flow := flow) (s := s) (C := C)
        (N := N) (Z := Z) hχ hrow hd hN hs hT hC hgood 1 hQ1 k i j
        (fun k' r' => backgroundPath α χ row flow.Φ n s N i j (n - 1) k' r' Z)
        hcont_ih (u := r) (ε := εc) hr (by simpa [εc, b, h, bc, T0] using
          (show 0 ≤ 2 * (signB row N / signBPrime row N) * (C * predictionTarget row N 0) from by
            have hT0nn : 0 ≤ T0 := by
              have htp : 0 < predictionTarget row N 0 := predictionTarget_pos row hrow hN 0
              exact mul_nonneg hC htp.le
            positivity))
        hγclose (by simpa [predictionRadii_one] using hεmaj_fine) (hEcontAll k)
      have hstage : backgroundPath α χ row flow.Φ n s N i j n k r Z =
          backgroundPath α χ row flow.Φ n s N i j (n - 1 + 1) k r Z := by rw [hsub]
      rw [hstage, backgroundPath_succ_eq_of_mem (α := α) (n := n) (s := s)
        (Φ := flow.Φ) χ row hk (n - 1) r Z]
      simp only [hsub, if_pos]
      refine hstep.trans ?_
      -- arithmetic: `T1 + 18 C1 T1 εc ≤ 2 T1`
      have hC1 : 0 ≤ hQ1.C 1 := hQ1.C_nonneg 1
      have hsmallf : 18 * (hQ1.C 1) * εc ≤ 1 := by
        simpa [εc, b, bc, T0] using hsmall_fine
      have hmul : (18 * (hQ1.C 1) * εc) * T1 ≤ 1 * T1 :=
        mul_le_mul_of_nonneg_right hsmallf hT1nn
      have htarget_eq : predictionRadii row N 1 = b := by
        simp [predictionRadii, b]
      have hfin : (predictionRadii row N 1 / signBPrime row N) * (C * predictionTarget row N 1) +
          18 * (hQ1.C 1) * (C * predictionTarget row N 1) * εc ≤ εf := by
        rw [htarget_eq]
        have hcoef : b / signBPrime row N = 1 := by
          dsimp [b]
          exact div_self (ne_of_gt hbpos)
        rw [hcoef, one_mul]
        have hmul' : 18 * (hQ1.C 1) * (C * predictionTarget row N 1) * εc ≤ T1 := by
          calc 18 * (hQ1.C 1) * (C * predictionTarget row N 1) * εc
              = 18 * (hQ1.C 1) * εc * T1 := by ring
            _ ≤ 1 * T1 := hmul
            _ = T1 := one_mul _
        dsimp [εf]
        linarith [hT1eq]
      exact hfin
    · have hb : backgroundPath α χ row flow.Φ n s N i j n k r Z =
          independentPath flow.Φ s r (Z k) := by
        have := backgroundPath_succ_eq_of_not_mem (α := α) (n := n) (s := s)
          χ row flow.Φ hk (n - 1) r Z
        simpa [hsub] using this
      rw [hb]
      simp only [sub_self, scalePhase_zero, norm_zero]
      exact hεfnn
  · intro k
    by_cases hk : k ∈ predictionIndexSet i j
    · let S : Finset (Fin N) := predictionOmitIndex k i j
      let rhs : ℝ → Pos := fun r => ((N : ℝ)⁻¹) • ∑ p' ∈ S,
        predictionQ α χ row N (if n - 1 + 1 = n then signBPrime row N else signB row N)
          (position (backgroundPath α χ row flow.Φ n s N i j (n - 1) k r Z -
            backgroundPath α χ row flow.Φ n s N i j (n - 1) p' r Z))
          (velocity (backgroundPath α χ row flow.Φ n s N i j (n - 1) k r Z -
            backgroundPath α χ row flow.Φ n s N i j (n - 1) p' r Z))
      have hrhs : ContinuousOn rhs (Set.Icc (0 : ℝ) h) := by
        have hQsum : ContinuousOn (fun r : ℝ => ∑ p' ∈ S,
            predictionQ α χ row N (if n - 1 + 1 = n then signBPrime row N else signB row N)
              (position (backgroundPath α χ row flow.Φ n s N i j (n - 1) k r Z -
                backgroundPath α χ row flow.Φ n s N i j (n - 1) p' r Z))
              (velocity (backgroundPath α χ row flow.Φ n s N i j (n - 1) k r Z -
                backgroundPath α χ row flow.Φ n s N i j (n - 1) p' r Z)))
            (Set.Icc (0 : ℝ) h) := by
          refine continuousOn_finsetSum S (fun p' hp' => ?_)
          exact continuousOn_predictionQ_comp hχ ((hcont_ih k).sub (hcont_ih p'))
        have hsm := continuousOn_smul_const_fun hQsum (N : ℝ)⁻¹
        simpa [rhs, S] using hsm
      have hintcont := continuousOn_integralUpdate rhs (Z k) hhpos.le hrhs
      have heqfun : (fun r : ℝ => backgroundPath α χ row flow.Φ n s N i j n k r Z) =
          fun r => integralUpdate rhs (Z k) r := by
        funext r
        have hstage : backgroundPath α χ row flow.Φ n s N i j n k r Z =
            backgroundPath α χ row flow.Φ n s N i j (n - 1 + 1) k r Z := by rw [hsub]
        rw [hstage, backgroundPath_succ_eq_of_mem (α := α) (n := n) (s := s)
          (Φ := flow.Φ) χ row hk (n - 1) r Z]
      rw [heqfun]
      exact hintcont
    · have hb : ∀ r : ℝ, backgroundPath α χ row flow.Φ n s N i j n k r Z =
          independentPath flow.Φ s r (Z k) := by
        intro r
        have := backgroundPath_succ_eq_of_not_mem (α := α) (n := n) (s := s)
          χ row flow.Φ hk (n - 1) r Z
        simpa [hsub] using this
      have heqfun : (fun r : ℝ => backgroundPath α χ row flow.Φ n s N i j n k r Z) =
          fun r => independentPath flow.Φ s r (Z k) := by
        funext r; exact hb r
      rw [heqfun]
      exact continuousOn_independentPath flow.characteristic hs hT (by simpa [h] using hhle) (Z k)


end RieszChaos
