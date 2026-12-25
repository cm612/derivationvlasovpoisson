module

public import RieszChaos.ProofsB.S5.Limit.S5LimitDetBound
public import RieszChaos.ProofsB.S5.Base.S5BaseUpdate
public import RieszChaos.ProofsB.S4.S4S1First
public import RieszChaos.ProofsB.S5.Regularity.S5CharacteristicRegularity
public import RieszChaos.ProofsB.S5.FiniteStep.S5FiniteStepDeriv

public import RieszChaos.ProofsB.S5.FiniteStep.S5FiniteStepGeom07

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

namespace RieszChaos
set_option maxHeartbeats 790000 in
/-- One-step contraction of the spatial derivative differences of the tested
family, from the second-derivative force bound. -/
lemma testedFamily_J_step_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {row : ScalesRow} (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) < 1) {N : ℕ} (hN : 1 ≤ N)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    (n : ℕ) (i j start : Fin N) (Z : Config N)
    (hstart : start = i ∨ start = j)
    (hQ1 : PredictionScaledForceDerivInput α χ row N (signB row N) 1)
    (hQ2 : PredictionScaledForceDerivInput α χ row N (signB row N) 2)
    {t : ℕ}
    (H : ∀ u : ℕ, ScaledPathDerivInput (signBPrime row N) (signH row N)
      (signB row N) (testedFamily α χ row Φ n s N i j start Z u) 1)
    (hJcont_all : ∀ u : ℕ, ∀ z : Phase, ContinuousOn (fun q : ℝ =>
      fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
        (testedFamily α χ row Φ n s N i j start Z u) q) z)
      (Set.Icc (0 : ℝ) (signH row N)))
    {D1 δp0 δJ0 : ℝ} (hD1_nonneg : 0 ≤ D1)
    (hδp0 : 0 ≤ δp0) (hδJ0 : 0 ≤ δJ0)
    (hD1 : ∀ u : ℕ, ∀ q ∈ Set.Icc (0 : ℝ) (signH row N), ∀ z : Phase,
      ‖fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
        (testedFamily α χ row Φ n s N i j start Z u) q) z‖ ≤ D1)
    (hδp : ∀ q ∈ Set.Icc (0 : ℝ) (signH row N), ∀ z : Phase,
      ‖scaledPath (signBPrime row N) (signH row N)
          (testedFamily α χ row Φ n s N i j start Z (t + 1)) q z -
        scaledPath (signBPrime row N) (signH row N)
          (testedFamily α χ row Φ n s N i j start Z t) q z‖ ≤ δp0)
    (hδJ : ∀ q ∈ Set.Icc (0 : ℝ) (signH row N), ∀ z : Phase,
      ‖fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
            (testedFamily α χ row Φ n s N i j start Z (t + 1)) q) z -
          fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
            (testedFamily α χ row Φ n s N i j start Z t) q) z‖ ≤ δJ0) :
    ∀ r ∈ Set.Icc (0 : ℝ) (signH row N), ∀ z : Phase,
      ‖fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
            (testedFamily α χ row Φ n s N i j start Z (t + 2)) r) z -
          fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
            (testedFamily α χ row Φ n s N i j start Z (t + 1)) r) z‖ ≤
        ((signH row N) ^ 2 * hQ2.C 2 * (signBPrime row N / signB row N) *
            predMbar row N (signB row N) * D1) * δp0 +
          ((signH row N) ^ 2 * hQ1.C 1 * predMbar row N (signB row N)) * δJ0 := by
  let b : ℝ := signBPrime row N
  let h : ℝ := signH row N
  let lval : ℝ := signB row N
  have hbpos : 0 < b := signBPrime_pos' row hN
  have hhpos : 0 < h := signH_pos'' row hN
  have hhle : h ≤ 1 := signH_le_one'' row hrow hN
  have hlpos : 0 < lval := signB_pos' row hN
  have hlh : lval ≤ signH row N := (signBPrime_le_signB_le_signH row hrow hN).2
  let S : Finset (Fin N) := predictionIndexSet i j
  let B : Fin N → ℝ → Phase := fun k q =>
    backgroundPath α χ row Φ n s N i j n k q Z
  have hScont : ∀ u : ℕ, ∀ x : Phase, ContinuousOn (fun q : ℝ =>
      scaledPath b h (testedFamily α χ row Φ n s N i j start Z u) q x)
      (Set.Icc (0 : ℝ) h) := by
    intro u x
    exact continuousOn_scaledPath_testedFamily (Φ := Φ) hΦ hχ hrow hN hs hT
      n i j start Z u x
  have hBcont : ∀ k : Fin N, ContinuousOn (fun q : ℝ => B k q) (Set.Icc (0 : ℝ) h) :=
    continuousOn_backgroundPath_final (Φ := Φ) hΦ hχ hrow hN hs hT n i j Z
  intro r hr z
  have hJnext := hasFDerivAt_scaledPath_testedFamily_succ (α := α) (χ := χ) hχ
    (row := row) (N := N) hN hrow hd Φ n s i j start Z hstart hQ1 (H (t + 1))
    (hScont (t + 1)) (hJcont_all (t + 1)) hBcont hr z
  have hJcurr := hasFDerivAt_scaledPath_testedFamily_succ (α := α) (χ := χ) hχ
    (row := row) (N := N) hN hrow hd Φ n s i j start Z hstart hQ1 (H t)
    (hScont t) (hJcont_all t) hBcont hr z
  have hdiff_eq :
      fderiv ℝ (scaledPath b h (testedFamily α χ row Φ n s N i j start Z (t + 2)) r) z -
        fderiv ℝ (scaledPath b h (testedFamily α χ row Φ n s N i j start Z (t + 1)) r) z =
      ∑ k ∈ S,
        (fderivScaledSummandUpdate (α := α) (χ := χ) (row := row) (N := N)
            (lval := lval) (b := b) (h := h)
            (γ := testedFamily α χ row Φ n s N i j start Z (t + 1))
            (B := B k) (w₂ := (0 : Phase)) r z -
          fderivScaledSummandUpdate (α := α) (χ := χ) (row := row) (N := N)
            (lval := lval) (b := b) (h := h)
            (γ := testedFamily α χ row Φ n s N i j start Z t)
            (B := B k) (w₂ := (0 : Phase)) r z) := by
    have h1 : fderiv ℝ (scaledPath b h
        (testedFamily α χ row Φ n s N i j start Z (t + 2)) r) z =
        freeScaledCLM h r + ∑ k ∈ S,
          fderivScaledSummandUpdate (α := α) (χ := χ) (row := row) (N := N)
            (lval := lval) (b := b) (h := h)
            (γ := testedFamily α χ row Φ n s N i j start Z (t + 1))
            (B := B k) (w₂ := (0 : Phase)) r z := by
      simpa [b, h, lval, S, B, Nat.add_assoc] using hJnext.fderiv
    have h2 : fderiv ℝ (scaledPath b h
        (testedFamily α χ row Φ n s N i j start Z (t + 1)) r) z =
        freeScaledCLM h r + ∑ k ∈ S,
          fderivScaledSummandUpdate (α := α) (χ := χ) (row := row) (N := N)
            (lval := lval) (b := b) (h := h)
            (γ := testedFamily α χ row Φ n s N i j start Z t)
            (B := B k) (w₂ := (0 : Phase)) r z := by
      simpa [b, h, lval, S, B] using hJcurr.fderiv
    rw [h1, h2, add_sub_add_left_eq_sub, Finset.sum_sub_distrib]
  have hterm_bound : ∀ k ∈ S,
      ‖fderivScaledSummandUpdate (α := α) (χ := χ) (row := row) (N := N)
            (lval := lval) (b := b) (h := h)
            (γ := testedFamily α χ row Φ n s N i j start Z (t + 1))
            (B := B k) (w₂ := (0 : Phase)) r z -
          fderivScaledSummandUpdate (α := α) (χ := χ) (row := row) (N := N)
            (lval := lval) (b := b) (h := h)
            (γ := testedFamily α χ row Φ n s N i j start Z t)
            (B := B k) (w₂ := (0 : Phase)) r z‖ ≤
      (N : ℝ)⁻¹ * h *
        ((hQ2.C 2 * (b / lval) * h * predMbar row N lval) * δp0 * D1 +
          (hQ1.C 1 * h * predMbar row N lval) * δJ0) := by
    intro k hk
    exact norm_fderivScaledSummandUpdate_diff_le (α := α) (χ := χ) (row := row)
      (N := N) (lval := lval)
      (γ₁ := testedFamily α χ row Φ n s N i j start Z (t + 1))
      (γ₂ := testedFamily α χ row Φ n s N i j start Z t)
      (B := B k) (w₂ := (0 : Phase))
      hχ hrow hd hN hlpos hlh hQ1 hQ2 (hScont (t + 1)) (hScont t)
      (hJcont_all (t + 1)) (hJcont_all t) (hBcont k)
      hD1_nonneg hδp0 hδJ0 (hD1 (t + 1)) hδp hδJ hr z
  have hsum_bound : ‖∑ k ∈ S,
      (fderivScaledSummandUpdate (α := α) (χ := χ) (row := row) (N := N)
          (lval := lval) (b := b) (h := h)
          (γ := testedFamily α χ row Φ n s N i j start Z (t + 1))
          (B := B k) (w₂ := (0 : Phase)) r z -
        fderivScaledSummandUpdate (α := α) (χ := χ) (row := row) (N := N)
          (lval := lval) (b := b) (h := h)
          (γ := testedFamily α χ row Φ n s N i j start Z t)
          (B := B k) (w₂ := (0 : Phase)) r z)‖ ≤
      ((signH row N) ^ 2 * hQ2.C 2 * (signBPrime row N / signB row N) *
          predMbar row N (signB row N) * D1) * δp0 +
        ((signH row N) ^ 2 * hQ1.C 1 * predMbar row N (signB row N)) * δJ0 := by
    let V : ℝ := (N : ℝ)⁻¹ * h *
      ((hQ2.C 2 * (b / lval) * h * predMbar row N lval) * δp0 * D1 +
        (hQ1.C 1 * h * predMbar row N lval) * δJ0)
    have hV0 : 0 ≤ V := by
      have hC1 := hQ1.C_nonneg 1
      have hC2 := hQ2.C_nonneg 2
      have hM := predMbar_nonneg (N := N) row hlpos
      have hdiv : 0 ≤ b / lval := div_nonneg hbpos.le hlpos.le
      dsimp [V]
      positivity
    have h1 := (norm_sum_le _ _).trans (Finset.sum_le_sum hterm_bound)
    have h2 : ∑ k ∈ S, V = (S.card : ℝ) * V := by
      simp [Finset.sum_const, nsmul_eq_mul]
    have h3 : (S.card : ℝ) * V ≤ (N : ℝ) * V := by
      have hcard : (S.card : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (by simpa using Finset.card_le_univ S)
      exact mul_le_mul_of_nonneg_right hcard hV0
    have h4 : (N : ℝ) * V =
        ((signH row N) ^ 2 * hQ2.C 2 * (signBPrime row N / signB row N) *
            predMbar row N (signB row N) * D1) * δp0 +
          ((signH row N) ^ 2 * hQ1.C 1 * predMbar row N (signB row N)) * δJ0 := by
      dsimp [V, b, h, lval]
      have hNne : (N : ℝ) ≠ 0 := by positivity
      field_simp [hNne]
    exact h1.trans (h2.trans_le (h3.trans_eq h4))
  rw [hdiff_eq]
  simpa [b, h, lval] using hsum_bound

set_option maxHeartbeats 790000 in
/-- Geometric contraction of the spatial derivative differences of the tested
iterates, conditional on the order-two force derivative input. -/
theorem testedFamily_J_geom
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hα : IsRieszExponent α) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (hf : StrongProfile α T f) (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {row : ScalesRow} (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1)
    (hdα : (row.d : ℝ) ≤ 2 - α) {N : ℕ} (hN : 1 ≤ N)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    (n : ℕ) (i j start : Fin N) (Z : Config N)
    (hstart : start = i ∨ start = j)
    (hQ1 : PredictionScaledForceDerivInput α χ row N (signB row N) 1)
    (hQ2 : PredictionScaledForceDerivInput α χ row N (signB row N) 2)
    {L : ℝ} (hL0 : 0 ≤ L) (hL1 : L < 1)
    (hLpath_lt : (signH row N) ^ 2 * hQ1.C 1 * predMbar row N (signB row N) < L) :
    ∃ Kj : ℝ, 0 ≤ Kj ∧
      ∀ t : ℕ, ∀ r ∈ Set.Icc (0 : ℝ) (signH row N), ∀ z : Phase,
        ‖fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
              (testedFamily α χ row Φ n s N i j start Z (t + 1)) r) z -
            fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
              (testedFamily α χ row Φ n s N i j start Z t) r) z‖ ≤
          Kj * L ^ t := by
  classical
  let Lp : ℝ := (signH row N) ^ 2 * hQ1.C 1 * predMbar row N (signB row N)
  have hLp_nonneg : 0 ≤ Lp := by
    have hC := hQ1.C_nonneg 1
    have hM := predMbar_nonneg (N := N) row (signB_pos' row hN)
    have hh := signH_pos'' row hN
    dsimp [Lp]
    positivity
  have hLp_lt_one : Lp < 1 := lt_trans hLpath_lt hL1
  have hLp_le_L : Lp ≤ L := le_of_lt hLpath_lt
  have hgap_pos : 0 < L - Lp := sub_pos.mpr hLpath_lt
  obtain ⟨H, hJcont⟩ := testedFamily_step_inputs_all (α := α) (T := T) (f := f)
    (Φ := Φ) (χ := χ) hα hχ hf hΦ hrow hd hdα hN hs hT n i j start Z hstart
  obtain ⟨D1, hD1_nonneg, hD1⟩ := testedFamily_Jbound_all (α := α) (T := T) (f := f)
    (χ := χ) hα hχ hf hΦ hrow hd hdα hN hs hT n i j start Z hstart hQ1 hLp_lt_one
  let Kp : ℝ := pathBaseBound hα hχ hf row hrow hd hN
  have hKp_nonneg : 0 ≤ Kp := pathBaseBound_nonneg hα hχ hf row hrow hd hN
  have hpath_all : ∀ t : ℕ, ∀ r ∈ Set.Icc (0 : ℝ) (signH row N), ∀ z : Phase,
      ‖scaledPath (signBPrime row N) (signH row N)
            (testedFamily α χ row Φ n s N i j start Z (t + 1)) r z -
          scaledPath (signBPrime row N) (signH row N)
            (testedFamily α χ row Φ n s N i j start Z t) r z‖ ≤
        Kp * Lp ^ t := by
    intro t
    simpa [Kp, Lp] using testedFamily_path_geom (α := α) (T := T) (f := f) (Φ := Φ)
      (χ := χ) hα hχ hf hΦ hrow hd hN hs hT n i j start Z hstart hQ1 t
  let Jforce : ℝ := (signH row N) ^ 2 * hQ2.C 2 *
    (signBPrime row N / signB row N) * predMbar row N (signB row N) * D1
  have hJforce_nonneg : 0 ≤ Jforce := by
    have hC := hQ2.C_nonneg 2
    have hM := predMbar_nonneg (N := N) row (signB_pos' row hN)
    have hb := signBPrime_pos' row hN
    have hh := signH_pos'' row hN
    dsimp [Jforce]
    have hdiv : 0 ≤ signBPrime row N / signB row N :=
      div_nonneg hb.le (signB_pos' row hN).le
    positivity
  let Kj : ℝ := max (2 * D1) (Jforce * Kp / (L - Lp))
  have hKj_nonneg : 0 ≤ Kj := by
    have h2D : 0 ≤ 2 * D1 := by positivity
    have hdiv : 0 ≤ Jforce * Kp / (L - Lp) :=
      div_nonneg (mul_nonneg hJforce_nonneg hKp_nonneg) hgap_pos.le
    dsimp [Kj]
    exact le_trans h2D (le_max_left _ _)
  have hKj_ge_base : 2 * D1 ≤ Kj := le_max_left _ _
  have hKj_ge_force : Jforce * Kp / (L - Lp) ≤ Kj := le_max_right _ _
  refine ⟨Kj, hKj_nonneg, ?_⟩
  intro t
  induction t with
  | zero =>
      intro r hr z
      have hJ1 : ‖fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
          (testedFamily α χ row Φ n s N i j start Z 1) r) z‖ ≤ D1 :=
        hD1 1 r hr z
      have hJ0 : ‖fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
          (testedFamily α χ row Φ n s N i j start Z 0) r) z‖ ≤ D1 :=
        hD1 0 r hr z
      have hdiff : ‖fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
            (testedFamily α χ row Φ n s N i j start Z (0 + 1)) r) z -
          fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
            (testedFamily α χ row Φ n s N i j start Z 0) r) z‖ ≤ 2 * D1 := by
        calc ‖fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
                (testedFamily α χ row Φ n s N i j start Z (0 + 1)) r) z -
              fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
                (testedFamily α χ row Φ n s N i j start Z 0) r) z‖
            ≤ ‖fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
                  (testedFamily α χ row Φ n s N i j start Z (0 + 1)) r) z‖ +
                ‖fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
                  (testedFamily α χ row Φ n s N i j start Z 0) r) z‖ := norm_sub_le _ _
          _ ≤ D1 + D1 := by
              rw [zero_add]
              exact add_le_add hJ1 hJ0
          _ = 2 * D1 := by ring
      have hpow : L ^ 0 = 1 := pow_zero L
      calc ‖fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
              (testedFamily α χ row Φ n s N i j start Z (0 + 1)) r) z -
            fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
              (testedFamily α χ row Φ n s N i j start Z 0) r) z‖
          ≤ 2 * D1 := hdiff
        _ ≤ Kj := hKj_ge_base
        _ = Kj * L ^ 0 := by rw [pow_zero, mul_one]
  | succ t ih =>
      intro r hr z
      have hδp0 : 0 ≤ Kp * Lp ^ t :=
        mul_nonneg hKp_nonneg (pow_nonneg hLp_nonneg t)
      have hδJ0 : 0 ≤ Kj * L ^ t :=
        mul_nonneg hKj_nonneg (pow_nonneg hL0 t)
      have hstep := testedFamily_J_step_le (α := α) (T := T) (f := f) (Φ := Φ)
        (χ := χ) hΦ hχ hrow hd hN hs hT n i j start Z hstart hQ1 hQ2
        (t := t) H hJcont hD1_nonneg hδp0 hδJ0 hD1
        (fun q hq z' => by simpa [Kp, Lp] using hpath_all t q hq z')
        (fun q hq z' => ih q hq z') r hr z
      have hstep' : ‖fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
            (testedFamily α χ row Φ n s N i j start Z (t + 1 + 1)) r) z -
          fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
            (testedFamily α χ row Φ n s N i j start Z (t + 1)) r) z‖ ≤
          Jforce * (Kp * Lp ^ t) + Lp * (Kj * L ^ t) := by
        simpa [Jforce, Lp] using hstep
      have hpow_le : Lp ^ t ≤ L ^ t := pow_le_pow_left₀ hLp_nonneg hLp_le_L t
      have hforce_le : Jforce * (Kp * Lp ^ t) ≤ Jforce * (Kp * L ^ t) := by
        have hKpL : Kp * Lp ^ t ≤ Kp * L ^ t :=
          mul_le_mul_of_nonneg_left hpow_le hKp_nonneg
        exact mul_le_mul_of_nonneg_left hKpL hJforce_nonneg
      have hgap_bound : Jforce * Kp + Lp * Kj ≤ L * Kj := by
        have h1 : Jforce * Kp ≤ (L - Lp) * Kj := by
          have h2 := mul_le_mul_of_nonneg_right hKj_ge_force hgap_pos.le
          have hcancel : (Jforce * Kp / (L - Lp)) * (L - Lp) = Jforce * Kp := by
            field_simp [hgap_pos.ne']
          rw [hcancel] at h2
          simpa [mul_comm] using h2
        linarith
      have hsum_le : Jforce * (Kp * L ^ t) + Lp * (Kj * L ^ t) ≤
          (L * Kj) * L ^ t := by
        have hLt := pow_nonneg hL0 t
        calc Jforce * (Kp * L ^ t) + Lp * (Kj * L ^ t)
            = (Jforce * Kp + Lp * Kj) * L ^ t := by ring
          _ ≤ (L * Kj) * L ^ t := mul_le_mul_of_nonneg_right hgap_bound hLt
      have hfinal : (L * Kj) * L ^ t = Kj * L ^ (t + 1) := by
        rw [pow_succ]
        ring
      have hcombine : Jforce * (Kp * Lp ^ t) + Lp * (Kj * L ^ t) ≤
          Jforce * (Kp * L ^ t) + Lp * (Kj * L ^ t) := by
        linarith [hforce_le]
      calc ‖fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
              (testedFamily α χ row Φ n s N i j start Z (t + 1 + 1)) r) z -
            fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
              (testedFamily α χ row Φ n s N i j start Z (t + 1)) r) z‖
          ≤ Jforce * (Kp * Lp ^ t) + Lp * (Kj * L ^ t) := hstep'
        _ ≤ Jforce * (Kp * L ^ t) + Lp * (Kj * L ^ t) := hcombine
        _ ≤ (L * Kj) * L ^ t := hsum_le
        _ = Kj * L ^ (t + 1) := hfinal

/-- Explicit choice of the uniform derivative bound for the tested family. -/
noncomputable def testedFamilyJBoundConst
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {χ : ℝ → ℝ} {row : ScalesRow} {N : ℕ} {s : ℝ}
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ) (hf : StrongProfile α T f)
    (hΦ : IsVlasovCharacteristicFamily α T f Φ) (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) < 1) (hdα : (row.d : ℝ) ≤ 2 - α) (hN : 1 ≤ N)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    (n : ℕ) (i j start : Fin N) (Z : Config N)
    (hstart : start = i ∨ start = j)
    (hQ1 : PredictionScaledForceDerivInput α χ row N (signB row N) 1)
    (hLp1 : (signH row N) ^ 2 * hQ1.C 1 * predMbar row N (signB row N) < 1) : ℝ :=
  Classical.choose (testedFamily_Jbound_all (α := α) (T := T) (f := f) (Φ := Φ)
    (χ := χ) hα hχ hf hΦ hrow hd hdα hN hs hT n i j start Z hstart hQ1 hLp1)

lemma testedFamilyJBoundConst_nonneg
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {χ : ℝ → ℝ} {row : ScalesRow} {N : ℕ} {s : ℝ}
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ) (hf : StrongProfile α T f)
    (hΦ : IsVlasovCharacteristicFamily α T f Φ) (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) < 1) (hdα : (row.d : ℝ) ≤ 2 - α) (hN : 1 ≤ N)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    (n : ℕ) (i j start : Fin N) (Z : Config N)
    (hstart : start = i ∨ start = j)
    (hQ1 : PredictionScaledForceDerivInput α χ row N (signB row N) 1)
    (hLp1 : (signH row N) ^ 2 * hQ1.C 1 * predMbar row N (signB row N) < 1) :
    0 ≤ testedFamilyJBoundConst hα hχ hf hΦ hrow hd hdα hN hs hT
      n i j start Z hstart hQ1 hLp1 :=
  (Classical.choose_spec (testedFamily_Jbound_all (α := α) (T := T) (f := f) (Φ := Φ)
    (χ := χ) hα hχ hf hΦ hrow hd hdα hN hs hT n i j start Z hstart hQ1 hLp1)).1


end RieszChaos
