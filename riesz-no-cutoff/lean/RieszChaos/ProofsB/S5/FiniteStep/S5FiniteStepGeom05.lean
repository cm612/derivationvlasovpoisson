module

public import RieszChaos.ProofsB.S5.Limit.S5LimitDetBound
public import RieszChaos.ProofsB.S5.Base.S5BaseUpdate
public import RieszChaos.ProofsB.S4.S4S1First
public import RieszChaos.ProofsB.S5.Regularity.S5CharacteristicRegularity
public import RieszChaos.ProofsB.S5.FiniteStep.S5FiniteStepDeriv

public import RieszChaos.ProofsB.S5.FiniteStep.S5FiniteStepGeom04

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

namespace RieszChaos
/-- Global norm bound for the derivative of one scaled summand update. -/
lemma norm_fderivScaledSummandUpdate_le_global
    {α : ℝ} {χ : ℝ → ℝ} {row : ScalesRow} {N : ℕ} {lval : ℝ}
    {γ : ℝ → Phase → Phase} {B : ℝ → Phase} {w₂ : Phase}
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) < 1) (hN : 1 ≤ N)
    (hl : 0 < lval) (hlh : lval ≤ signH row N)
    (hQ : PredictionScaledForceDerivInput α χ row N lval 1)
    (hγcont : ∀ x : Phase, ContinuousOn (fun r : ℝ =>
      scaledPath (signBPrime row N) (signH row N) γ r x)
      (Set.Icc (0 : ℝ) (signH row N)))
    (hJcont : ∀ x : Phase, ContinuousOn (fun r : ℝ =>
      fderiv ℝ (scaledPath (signBPrime row N) (signH row N) γ r) x)
      (Set.Icc (0 : ℝ) (signH row N)))
    (hBcont : ContinuousOn B (Set.Icc (0 : ℝ) (signH row N)))
    {D : ℝ} (hD0 : 0 ≤ D)
    (hD : ∀ r ∈ Set.Icc (0 : ℝ) (signH row N), ∀ z : Phase,
      ‖fderiv ℝ (scaledPath (signBPrime row N) (signH row N) γ r) z‖ ≤ D)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) (signH row N)) (z : Phase) :
    ‖fderivScaledSummandUpdate (α := α) (χ := χ) (row := row) (N := N)
        (lval := lval) (b := signBPrime row N) (h := signH row N)
        (γ := γ) (B := B) (w₂ := w₂) u z‖ ≤
      (N : ℝ)⁻¹ * signH row N *
        (hQ.C 1 * signH row N * predMbar row N lval) * D := by
  let b : ℝ := signBPrime row N
  let h : ℝ := signH row N
  have hbpos : 0 < b := signBPrime_pos' row hN
  have hhpos : 0 < h := signH_pos'' row hN
  have hhle : h ≤ 1 := signH_le_one'' row hrow hN
  have hδ0 : 0 ≤ D := hD0
  let Q : Phase → Pos := fun p => scaledPredictionQ α χ row N lval b h p
  have hQcd : ContDiff ℝ (⊤ : ℕ∞) Q :=
    contDiff_scaledPredictionQ hχ row hN hl b h
  have hdfQ_cont : Continuous (fderiv ℝ Q) := hQcd.continuous_fderiv (by simp)
  let Cq : ℝ := hQ.C 1 * h * predMbar row N lval
  have hCq_nonneg : 0 ≤ Cq := by
    have hC := hQ.C_nonneg 1
    have hM := predMbar_nonneg (N := N) row hl
    dsimp [Cq]
    positivity
  let G : ℝ → Phase → (Phase →L[ℝ] Pos) := fun q z' =>
    (fderiv ℝ Q (scaledRelativePath b h γ (fun r _ => B r) q (z', w₂))).comp
      (fderiv ℝ (scaledPath b h γ q) z')
  have hrel_cont : ContinuousOn (fun q : ℝ =>
      scaledRelativePath b h γ (fun r _ => B r) q (z, w₂))
      (Set.Icc (0 : ℝ) h) := by
    have h2 : ContinuousOn (fun q : ℝ => scalePhase b h (B q)) (Set.Icc (0 : ℝ) h) :=
      (continuous_scalePhase b h).comp_continuousOn hBcont
    have hsub := (hγcont z).sub h2
    refine hsub.congr ?_
    intro q hq
    simp [b, h, scaledRelativePath, scaledPath]
  have hGcont : ContinuousOn (fun q : ℝ => G q z) (Set.Icc (0 : ℝ) h) := by
    have hA : ContinuousOn (fun q : ℝ =>
        fderiv ℝ Q (scaledRelativePath b h γ (fun r _ => B r) q (z, w₂)))
        (Set.Icc (0 : ℝ) h) := hdfQ_cont.comp_continuousOn hrel_cont
    exact hA.clm_comp (hJcont z)
  have hGbound : ∀ q ∈ Set.Icc (0 : ℝ) h, ‖G q z‖ ≤ Cq * D := by
    intro q hq
    have hA : ‖fderiv ℝ Q (scaledRelativePath b h γ (fun r _ => B r) q (z, w₂))‖ ≤ Cq := by
      have h := norm_fderiv_scaledPredictionQ_global_le (α := α) (χ := χ) (row := row)
        (N := N) (lval := lval) hχ hd hN hl hlh hQ
        (scaledRelativePath b h γ (fun r _ => B r) q (z, w₂))
      simpa [Q, Cq, predMbar, b, h] using h
    have hJ : ‖fderiv ℝ (scaledPath b h γ q) z‖ ≤ D := hD q hq z
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hA hJ (norm_nonneg _) hCq_nonneg)
  let V : ℝ := (N : ℝ)⁻¹ * h * Cq * D
  have hVnonneg : 0 ≤ V := by
    have hNinv : 0 ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg N)
    dsimp [V]
    positivity
  have hGint : IntervalIntegrable (fun q : ℝ => G q z) volume (0 : ℝ) u := by
    have h' : ContinuousOn (fun q : ℝ => G q z) (Set.uIcc (0 : ℝ) u) := by
      rw [Set.uIcc_of_le hu.1]
      exact hGcont.mono (fun q hq => ⟨hq.1, le_trans hq.2 hu.2⟩)
    exact h'.intervalIntegrable
  have hvel_bound : ‖(N : ℝ)⁻¹ • ∫ q in (0 : ℝ)..u, G q z‖ ≤ V := by
    have hnorm := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := fun q => G q z) hu.1
    have hmono : ∫ q in (0 : ℝ)..u, ‖G q z‖ ≤ ∫ _q in (0 : ℝ)..u, (Cq * D) := by
      refine intervalIntegral.integral_mono_on hu.1 hGint.norm intervalIntegrable_const ?_
      intro q hq
      exact hGbound q ⟨hq.1, le_trans hq.2 hu.2⟩
    have hint_const : ∫ _q in (0 : ℝ)..u, (Cq * D) = u * (Cq * D) := by
      rw [intervalIntegral.integral_const]
      simp
    have h1 : ‖∫ q in (0 : ℝ)..u, G q z‖ ≤ u * (Cq * D) :=
      hnorm.trans (hmono.trans_eq hint_const)
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hN)
    have hu_le : u * (Cq * D) ≤ h * (Cq * D) := by
      exact mul_le_mul_of_nonneg_right hu.2 (mul_nonneg hCq_nonneg hδ0)
    calc ‖(N : ℝ)⁻¹ • ∫ q in (0 : ℝ)..u, G q z‖
        ≤ (N : ℝ)⁻¹ * (u * (Cq * D)) := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hNpos)]
          exact mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hNpos.le)
      _ ≤ (N : ℝ)⁻¹ * (h * (Cq * D)) :=
          mul_le_mul_of_nonneg_left hu_le (inv_nonneg.mpr hNpos.le)
      _ = V := by dsimp [V]; ring
  let H : ℝ → (Phase →L[ℝ] Pos) := fun r =>
    (N : ℝ)⁻¹ • ∫ q in (0 : ℝ)..r, G q z
  have hHcont : ContinuousOn H (Set.Icc (0 : ℝ) h) := by
    have hcontG_h : ContinuousOn (fun q : ℝ => G q z) (Set.Icc (0 : ℝ) h) := hGcont
    have hprim : ContinuousOn (fun r : ℝ => ∫ q in (0 : ℝ)..r, G q z)
        (Set.Icc (0 : ℝ) h) :=
      continuousOn_intervalIntegral_primitive hhpos.le hcontG_h
    have hsmul : ContinuousOn (fun r : ℝ => (N : ℝ)⁻¹ • ∫ q in (0 : ℝ)..r, G q z)
        (Set.Icc (0 : ℝ) h) :=
      continuousOn_const_smul_fun_gen hprim ((N : ℝ)⁻¹)
    simpa [H] using hsmul
  have hHbound : ∀ r ∈ Set.Icc (0 : ℝ) (signH row N), ‖H r‖ ≤ V := by
    intro r hr
    have hrIcc : r ∈ Set.Icc (0 : ℝ) h := ⟨hr.1, hr.2⟩
    have hGint_r : IntervalIntegrable (fun q : ℝ => G q z) volume (0 : ℝ) r := by
      have h' : ContinuousOn (fun q : ℝ => G q z) (Set.uIcc (0 : ℝ) r) := by
        rw [Set.uIcc_of_le hr.1]
        exact hGcont.mono (fun q hq => ⟨hq.1, le_trans hq.2 hr.2⟩)
      exact h'.intervalIntegrable
    have hnorm := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := fun q => G q z) hr.1
    have hmono : ∫ q in (0 : ℝ)..r, ‖G q z‖ ≤ ∫ _q in (0 : ℝ)..r, (Cq * D) := by
      refine intervalIntegral.integral_mono_on hr.1 hGint_r.norm intervalIntegrable_const ?_
      intro q hq
      exact hGbound q ⟨hq.1, le_trans hq.2 hr.2⟩
    have hint_const : ∫ _q in (0 : ℝ)..r, (Cq * D) = r * (Cq * D) := by
      rw [intervalIntegral.integral_const]
      simp
    have h1 : ‖∫ q in (0 : ℝ)..r, G q z‖ ≤ r * (Cq * D) :=
      hnorm.trans (hmono.trans_eq hint_const)
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hN)
    have hr_le : r * (Cq * D) ≤ h * (Cq * D) :=
      mul_le_mul_of_nonneg_right hr.2 (mul_nonneg hCq_nonneg hδ0)
    calc ‖H r‖ = ‖(N : ℝ)⁻¹ • ∫ q in (0 : ℝ)..r, G q z‖ := rfl
      _ ≤ (N : ℝ)⁻¹ * (r * (Cq * D)) := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hNpos)]
          exact mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hNpos.le)
      _ ≤ (N : ℝ)⁻¹ * (h * (Cq * D)) :=
          mul_le_mul_of_nonneg_left hr_le (inv_nonneg.mpr hNpos.le)
      _ = V := by dsimp [V]; ring
  have hHint : IntervalIntegrable H volume (0 : ℝ) u := by
    have h' : ContinuousOn H (Set.uIcc (0 : ℝ) u) := by
      rw [Set.uIcc_of_le hu.1]
      exact hHcont.mono (fun q hq => ⟨hq.1, le_trans hq.2 hu.2⟩)
    exact h'.intervalIntegrable
  have hpos_bound : ‖(h⁻¹ : ℝ) • ∫ r in (0 : ℝ)..u, H r‖ ≤ V := by
    have hnorm := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := H) hu.1
    have hHnormInt : IntervalIntegrable (fun r : ℝ => ‖H r‖) volume (0 : ℝ) u := by
      have hsub : Set.Icc (0 : ℝ) u ⊆ Set.Icc (0 : ℝ) h :=
        fun q hq => ⟨hq.1, le_trans hq.2 hu.2⟩
      have hcontu : ContinuousOn (fun r : ℝ => ‖H r‖) (Set.Icc (0 : ℝ) u) :=
        (hHcont.mono hsub).norm
      have h' : ContinuousOn (fun r : ℝ => ‖H r‖) (Set.uIcc (0 : ℝ) u) := by
        rwa [Set.uIcc_of_le hu.1]
      exact h'.intervalIntegrable
    have hmono : ∫ r in (0 : ℝ)..u, ‖H r‖ ≤ ∫ _r in (0 : ℝ)..u, V := by
      refine intervalIntegral.integral_mono_on hu.1 hHnormInt intervalIntegrable_const ?_
      intro r hr
      exact hHbound r ⟨hr.1, le_trans hr.2 hu.2⟩
    have hint_const : ∫ _r in (0 : ℝ)..u, V = u * V := by
      rw [intervalIntegral.integral_const]
      simp
    have h1 : ‖∫ r in (0 : ℝ)..u, H r‖ ≤ u * V :=
      hnorm.trans (hmono.trans_eq hint_const)
    have hu_le : u * V ≤ h * V := mul_le_mul_of_nonneg_right hu.2 hVnonneg
    calc ‖(h⁻¹ : ℝ) • ∫ r in (0 : ℝ)..u, H r‖
        ≤ h⁻¹ * (u * V) := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hhpos)]
          exact mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hhpos.le)
      _ ≤ h⁻¹ * (h * V) := mul_le_mul_of_nonneg_left hu_le (inv_nonneg.mpr hhpos.le)
      _ = V := by field_simp [hhpos.ne']
  have hvel_eq : (N : ℝ)⁻¹ • ∫ q in (0 : ℝ)..u, G q z =
      (N : ℝ)⁻¹ • ∫ q in (0 : ℝ)..u,
        (fderiv ℝ Q (scaledRelativePath b h γ (fun r _ => B r) q (z, w₂))).comp
          (fderiv ℝ (scaledPath b h γ q) z) := rfl
  have hpos_eq : (h⁻¹ : ℝ) • ∫ r in (0 : ℝ)..u, H r =
      (h⁻¹ : ℝ) • ∫ r in (0 : ℝ)..u, (N : ℝ)⁻¹ • ∫ q in (0 : ℝ)..r,
        (fderiv ℝ Q (scaledRelativePath b h γ (fun r _ => B r) q (z, w₂))).comp
          (fderiv ℝ (scaledPath b h γ q) z) := rfl
  have hFDS_eq : fderivScaledSummandUpdate (α := α) (χ := χ) (row := row) (N := N)
      (lval := lval) (b := b) (h := h) (γ := γ) (B := B) (w₂ := w₂) u z =
      ((h⁻¹ : ℝ) • ∫ r in (0 : ℝ)..u, H r).prod
        ((N : ℝ)⁻¹ • ∫ q in (0 : ℝ)..u, G q z) := by
    unfold fderivScaledSummandUpdate
    dsimp [Q, G, H]
  rw [hFDS_eq, ContinuousLinearMap.opNorm_prod, Prod.norm_def]
  exact max_le hpos_bound hvel_bound

set_option maxHeartbeats 790000 in
/-- One-step uniform bound for the spatial derivative of the tested family,
from the derivative recursion and the global force-derivative bound. -/
lemma norm_fderiv_testedFamily_succ_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {row : ScalesRow} (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) < 1) {N : ℕ} (hN : 1 ≤ N)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    (n : ℕ) (i j start : Fin N) (Z : Config N)
    (hstart : start = i ∨ start = j)
    (hQ : PredictionScaledForceDerivInput α χ row N (signB row N) 1)
    {t : ℕ}
    (h₁ : ScaledPathDerivInput (signBPrime row N) (signH row N) (signB row N)
      (testedFamily α χ row Φ n s N i j start Z t) 1)
    (hJcont : ∀ z : Phase, ContinuousOn (fun q : ℝ =>
      fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
        (testedFamily α χ row Φ n s N i j start Z t) q) z)
      (Set.Icc (0 : ℝ) (signH row N)))
    {D : ℝ} (hD0 : 0 ≤ D)
    (hD : ∀ q ∈ Set.Icc (0 : ℝ) (signH row N), ∀ z : Phase,
      ‖fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
        (testedFamily α χ row Φ n s N i j start Z t) q) z‖ ≤ D) :
    ∀ r ∈ Set.Icc (0 : ℝ) (signH row N), ∀ z : Phase,
      ‖fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
        (testedFamily α χ row Φ n s N i j start Z (t + 1)) r) z‖ ≤
        2 + (signH row N) ^ 2 * hQ.C 1 * predMbar row N (signB row N) * D := by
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
  have hScont : ∀ x : Phase, ContinuousOn (fun q : ℝ =>
      scaledPath b h (testedFamily α χ row Φ n s N i j start Z t) q x)
      (Set.Icc (0 : ℝ) h) := by
    intro x
    exact continuousOn_scaledPath_testedFamily (Φ := Φ) hΦ hχ hrow hN hs hT
      n i j start Z t x
  have hBcont : ∀ k : Fin N, ContinuousOn (fun q : ℝ => B k q) (Set.Icc (0 : ℝ) h) :=
    continuousOn_backgroundPath_final (Φ := Φ) hΦ hχ hrow hN hs hT n i j Z
  intro r hr z
  have hder := hasFDerivAt_scaledPath_testedFamily_succ (α := α) (χ := χ) hχ
    (row := row) (N := N) hN hrow hd Φ n s i j start Z hstart hQ h₁
    hScont hJcont hBcont hr z
  have hfd : fderiv ℝ (scaledPath b h
      (testedFamily α χ row Φ n s N i j start Z (t + 1)) r) z =
      freeScaledCLM h r +
        ∑ k ∈ S, fderivScaledSummandUpdate (α := α) (χ := χ) (row := row)
          (N := N) (lval := lval) (b := b) (h := h)
          (γ := testedFamily α χ row Φ n s N i j start Z t)
          (B := B k) (w₂ := (0 : Phase)) r z := by
    simpa [b, h, lval, S, B] using hder.fderiv
  rw [hfd]
  refine (norm_add_le _ _).trans ?_
  have hfree : ‖freeScaledCLM h r‖ ≤ 2 := norm_freeScaledCLM_le_two hhpos hr.1 hr.2
  let Cq : ℝ := hQ.C 1 * h * predMbar row N lval
  have hCq0 : 0 ≤ Cq := by
    have hC := hQ.C_nonneg 1
    have hM := predMbar_nonneg (N := N) row hlpos
    dsimp [Cq]
    positivity
  let V : ℝ := (N : ℝ)⁻¹ * h * Cq * D
  have hV0 : 0 ≤ V := by
    have hNinv : 0 ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg N)
    dsimp [V]
    positivity
  have hterm : ∀ k ∈ S,
      ‖fderivScaledSummandUpdate (α := α) (χ := χ) (row := row) (N := N)
          (lval := lval) (b := b) (h := h)
          (γ := testedFamily α χ row Φ n s N i j start Z t)
          (B := B k) (w₂ := (0 : Phase)) r z‖ ≤ V := by
    intro k hk
    have hFDS := norm_fderivScaledSummandUpdate_le_global (α := α) (χ := χ)
      (row := row) (N := N) (lval := lval)
      (γ := testedFamily α χ row Φ n s N i j start Z t)
      (B := B k) (w₂ := (0 : Phase))
      hχ hrow hd hN hlpos hlh hQ hScont hJcont (hBcont k) hD0 hD hr z
    simpa [V, Cq, b, h, lval] using hFDS
  have hsum : ‖∑ k ∈ S, fderivScaledSummandUpdate (α := α) (χ := χ) (row := row)
        (N := N) (lval := lval) (b := b) (h := h)
        (γ := testedFamily α χ row Φ n s N i j start Z t)
        (B := B k) (w₂ := (0 : Phase)) r z‖ ≤ h * Cq * D := by
    have h1 := (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
    have h2 : ∑ k ∈ S, V = (S.card : ℝ) * V := by
      simp [Finset.sum_const, nsmul_eq_mul]
    have h3 : (S.card : ℝ) * V ≤ (N : ℝ) * V := by
      have hcard : (S.card : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (by simpa using Finset.card_le_univ S)
      exact mul_le_mul_of_nonneg_right hcard hV0
    have h4 : (N : ℝ) * V = h * Cq * D := by
      dsimp [V]
      have hNne : (N : ℝ) ≠ 0 := by positivity
      field_simp [hNne]
    exact h1.trans (h2.trans_le (h3.trans_eq h4))
  have hcomp : 2 + h * Cq * D = 2 + (signH row N) ^ 2 * hQ.C 1 *
      predMbar row N (signB row N) * D := by
    dsimp [Cq, b, h, lval]
    ring
  exact (add_le_add hfree hsum).trans_eq hcomp

set_option maxHeartbeats 790000 in
/-- Uniform spatial derivative bound for all tested iterates. -/
theorem testedFamily_Jbound_all
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hα : IsRieszExponent α) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (hf : StrongProfile α T f) (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {row : ScalesRow} (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1)
    (hdα : (row.d : ℝ) ≤ 2 - α) {N : ℕ} (hN : 1 ≤ N)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    (n : ℕ) (i j start : Fin N) (Z : Config N)
    (hstart : start = i ∨ start = j)
    (hQ : PredictionScaledForceDerivInput α χ row N (signB row N) 1)
    (hLpath1 : (signH row N) ^ 2 * hQ.C 1 * predMbar row N (signB row N) < 1) :
    ∃ D1 : ℝ, 0 ≤ D1 ∧
      ∀ t : ℕ, ∀ q ∈ Set.Icc (0 : ℝ) (signH row N), ∀ z : Phase,
        ‖fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
          (testedFamily α χ row Φ n s N i j start Z t) q) z‖ ≤ D1 := by
  obtain ⟨H, hJcont⟩ := testedFamily_step_inputs_all (α := α) (T := T) (f := f)
    (Φ := Φ) (χ := χ) hα hχ hf hΦ hrow hd hdα hN hs hT n i j start Z hstart
  let L : ℝ := (signH row N) ^ 2 * hQ.C 1 * predMbar row N (signB row N)
  let D0 : ℝ := (H 0).D 1
  have hD0_nonneg : 0 ≤ D0 := (H 0).D_nonneg 1
  have hL1 : L < 1 := hLpath1
  have hL0 : 0 ≤ L := by
    have hC := hQ.C_nonneg 1
    have hM := predMbar_nonneg (N := N) row (signB_pos' row hN)
    have hh := signH_pos'' row hN
    dsimp [L]
    positivity
  let Dstar : ℝ := max D0 (2 / (1 - L))
  have hDstar_nonneg : 0 ≤ Dstar := le_trans hD0_nonneg (le_max_left _ _)
  have hone : 0 < 1 - L := sub_pos.mpr hL1
  have hDstar_ge : 2 / (1 - L) ≤ Dstar := le_max_right _ _
  have hbound : ∀ t : ℕ, ∀ q ∈ Set.Icc (0 : ℝ) (signH row N), ∀ z : Phase,
      ‖fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
        (testedFamily α χ row Φ n s N i j start Z t) q) z‖ ≤ Dstar := by
    intro t
    induction t with
    | zero =>
        intro q hq z
        have hder := (H 0).deriv q hq 1 le_rfl le_rfl z
        rw [norm_iteratedFDeriv_one] at hder
        rw [pow_zero, mul_one] at hder
        exact hder.trans (le_max_left _ _)
    | succ t ih =>
        intro q hq z
        have hnext := norm_fderiv_testedFamily_succ_le (α := α) (T := T) (f := f)
          (Φ := Φ) hΦ hχ hrow hd hN hs hT n i j start Z hstart hQ (H t) (hJcont t)
          hDstar_nonneg ih q hq z
        have hDstar_ge2 : 2 + L * Dstar ≤ Dstar := by
          have hprod : 2 ≤ (1 - L) * Dstar := by
            calc (2 : ℝ) = (1 - L) * (2 / (1 - L)) := by field_simp [hone.ne']
              _ ≤ (1 - L) * Dstar := mul_le_mul_of_nonneg_left hDstar_ge hone.le
          linarith
        exact hnext.trans hDstar_ge2
  exact ⟨Dstar, hDstar_nonneg, hbound⟩


end RieszChaos
