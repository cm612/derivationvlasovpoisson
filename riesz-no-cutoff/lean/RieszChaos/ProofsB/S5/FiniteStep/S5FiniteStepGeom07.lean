module

public import RieszChaos.ProofsB.S5.Limit.S5LimitDetBound
public import RieszChaos.ProofsB.S5.Base.S5BaseUpdate
public import RieszChaos.ProofsB.S4.S4S1First
public import RieszChaos.ProofsB.S5.Regularity.S5CharacteristicRegularity
public import RieszChaos.ProofsB.S5.FiniteStep.S5FiniteStepDeriv

public import RieszChaos.ProofsB.S5.FiniteStep.S5FiniteStepGeom06

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

namespace RieszChaos
set_option maxHeartbeats 790000 in
/-- Difference of the derivative of one scaled summand update for two input
path families with the same constant background, bounded by the global
second-derivative force bound and the input displacement/derivative bounds. -/
lemma norm_fderivScaledSummandUpdate_diff_le
    {α : ℝ} {χ : ℝ → ℝ} {row : ScalesRow} {N : ℕ} {lval : ℝ}
    {γ₁ γ₂ : ℝ → Phase → Phase} {B : ℝ → Phase} {w₂ : Phase}
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1)
    (hN : 1 ≤ N) (hl : 0 < lval) (hlh : lval ≤ signH row N)
    (hQ1 : PredictionScaledForceDerivInput α χ row N lval 1)
    (hQ2 : PredictionScaledForceDerivInput α χ row N lval 2)
    (hγ₁cont : ∀ x : Phase, ContinuousOn (fun r : ℝ =>
      scaledPath (signBPrime row N) (signH row N) γ₁ r x)
      (Set.Icc (0 : ℝ) (signH row N)))
    (hγ₂cont : ∀ x : Phase, ContinuousOn (fun r : ℝ =>
      scaledPath (signBPrime row N) (signH row N) γ₂ r x)
      (Set.Icc (0 : ℝ) (signH row N)))
    (hJ₁cont : ∀ x : Phase, ContinuousOn (fun r : ℝ =>
      fderiv ℝ (scaledPath (signBPrime row N) (signH row N) γ₁ r) x)
      (Set.Icc (0 : ℝ) (signH row N)))
    (hJ₂cont : ∀ x : Phase, ContinuousOn (fun r : ℝ =>
      fderiv ℝ (scaledPath (signBPrime row N) (signH row N) γ₂ r) x)
      (Set.Icc (0 : ℝ) (signH row N)))
    (hBcont : ContinuousOn B (Set.Icc (0 : ℝ) (signH row N)))
    {D1 δp δJ : ℝ} (hD1_nonneg : 0 ≤ D1) (hδp0 : 0 ≤ δp) (hδJ0 : 0 ≤ δJ)
    (hD₁ : ∀ q ∈ Set.Icc (0 : ℝ) (signH row N), ∀ z : Phase,
      ‖fderiv ℝ (scaledPath (signBPrime row N) (signH row N) γ₁ q) z‖ ≤ D1)
    (hδp : ∀ q ∈ Set.Icc (0 : ℝ) (signH row N), ∀ z : Phase,
      ‖scaledPath (signBPrime row N) (signH row N) γ₁ q z -
        scaledPath (signBPrime row N) (signH row N) γ₂ q z‖ ≤ δp)
    (hδJ : ∀ q ∈ Set.Icc (0 : ℝ) (signH row N), ∀ z : Phase,
      ‖fderiv ℝ (scaledPath (signBPrime row N) (signH row N) γ₁ q) z -
        fderiv ℝ (scaledPath (signBPrime row N) (signH row N) γ₂ q) z‖ ≤ δJ)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) (signH row N)) (z : Phase) :
    ‖fderivScaledSummandUpdate (α := α) (χ := χ) (row := row) (N := N)
        (lval := lval) (b := signBPrime row N) (h := signH row N)
        (γ := γ₁) (B := B) (w₂ := w₂) u z -
      fderivScaledSummandUpdate (α := α) (χ := χ) (row := row) (N := N)
        (lval := lval) (b := signBPrime row N) (h := signH row N)
        (γ := γ₂) (B := B) (w₂ := w₂) u z‖ ≤
      (N : ℝ)⁻¹ * signH row N *
        ((hQ2.C 2 * (signBPrime row N / lval) * signH row N * predMbar row N lval) *
            δp * D1 +
          (hQ1.C 1 * signH row N * predMbar row N lval) * δJ) := by
  let b : ℝ := signBPrime row N
  let h : ℝ := signH row N
  have hbpos : 0 < b := signBPrime_pos' row hN
  have hhpos : 0 < h := signH_pos'' row hN
  have hhle : h ≤ 1 := signH_le_one'' row hrow hN
  let Q : Phase → Pos := fun p => scaledPredictionQ α χ row N lval b h p
  have hQcd : ContDiff ℝ (⊤ : ℕ∞) Q :=
    contDiff_scaledPredictionQ hχ row hN hl b h
  have hdfQ_cont : Continuous (fderiv ℝ Q) := hQcd.continuous_fderiv (by simp)
  let L2 : ℝ := hQ2.C 2 * (b / lval) * h * predMbar row N lval
  let L1 : ℝ := hQ1.C 1 * h * predMbar row N lval
  have hL2_nonneg : 0 ≤ L2 := by
    have hC := hQ2.C_nonneg 2
    have hM := predMbar_nonneg (N := N) row hl
    have hdiv : 0 ≤ b / lval := div_nonneg hbpos.le hl.le
    dsimp [L2]; positivity
  have hL1_nonneg : 0 ≤ L1 := by
    have hC := hQ1.C_nonneg 1
    have hM := predMbar_nonneg (N := N) row hl
    dsimp [L1]; positivity
  let K : ℝ := L2 * δp * D1 + L1 * δJ
  have hK_nonneg : 0 ≤ K := by
    have h1 : 0 ≤ L2 * δp * D1 := mul_nonneg (mul_nonneg hL2_nonneg hδp0) hD1_nonneg
    have h2 : 0 ≤ L1 * δJ := mul_nonneg hL1_nonneg hδJ0
    dsimp [K]; linarith
  let A : ℝ → Phase → (Phase →L[ℝ] Pos) := fun q z' =>
    fderiv ℝ Q (scaledRelativePath b h γ₁ (fun r _ => B r) q (z', w₂))
  let A' : ℝ → Phase → (Phase →L[ℝ] Pos) := fun q z' =>
    fderiv ℝ Q (scaledRelativePath b h γ₂ (fun r _ => B r) q (z', w₂))
  let J₁ : ℝ → Phase → (Phase →L[ℝ] Phase) := fun q z' =>
    fderiv ℝ (scaledPath b h γ₁ q) z'
  let J₂ : ℝ → Phase → (Phase →L[ℝ] Phase) := fun q z' =>
    fderiv ℝ (scaledPath b h γ₂ q) z'
  let G₁ : ℝ → Phase → (Phase →L[ℝ] Pos) := fun q z' => (A q z').comp (J₁ q z')
  let G₂ : ℝ → Phase → (Phase →L[ℝ] Pos) := fun q z' => (A' q z').comp (J₂ q z')
  have hrel_cont : ∀ (γ : ℝ → Phase → Phase),
      (∀ x : Phase, ContinuousOn (fun r : ℝ => scaledPath b h γ r x)
        (Set.Icc (0 : ℝ) h)) →
      ContinuousOn (fun q : ℝ =>
        scaledRelativePath b h γ (fun r _ => B r) q (z, w₂))
        (Set.Icc (0 : ℝ) h) := by
    intro γ hγ
    have h2 : ContinuousOn (fun q : ℝ => scalePhase b h (B q)) (Set.Icc (0 : ℝ) h) :=
      (continuous_scalePhase b h).comp_continuousOn hBcont
    have hsub := (hγ z).sub h2
    refine hsub.congr ?_
    intro q hq
    simp [b, h, scaledRelativePath, scaledPath]
  have hrel₁ : ContinuousOn (fun q : ℝ =>
      scaledRelativePath b h γ₁ (fun r _ => B r) q (z, w₂)) (Set.Icc (0 : ℝ) h) :=
    hrel_cont γ₁ hγ₁cont
  have hrel₂ : ContinuousOn (fun q : ℝ =>
      scaledRelativePath b h γ₂ (fun r _ => B r) q (z, w₂)) (Set.Icc (0 : ℝ) h) :=
    hrel_cont γ₂ hγ₂cont
  have hG₁cont : ContinuousOn (fun q : ℝ => G₁ q z) (Set.Icc (0 : ℝ) h) := by
    have hA : ContinuousOn (fun q : ℝ => A q z) (Set.Icc (0 : ℝ) h) :=
      hdfQ_cont.comp_continuousOn hrel₁
    exact hA.clm_comp (hJ₁cont z)
  have hG₂cont : ContinuousOn (fun q : ℝ => G₂ q z) (Set.Icc (0 : ℝ) h) := by
    have hA : ContinuousOn (fun q : ℝ => A' q z) (Set.Icc (0 : ℝ) h) :=
      hdfQ_cont.comp_continuousOn hrel₂
    exact hA.clm_comp (hJ₂cont z)
  have hGdiff_bound : ∀ q ∈ Set.Icc (0 : ℝ) h,
      ‖G₁ q z - G₂ q z‖ ≤ K := by
    intro q hq
    have hdecomp : G₁ q z - G₂ q z =
        (A q z - A' q z).comp (J₁ q z) + (A' q z).comp (J₁ q z - J₂ q z) := by
      calc G₁ q z - G₂ q z
          = (A q z).comp (J₁ q z) - (A' q z).comp (J₂ q z) := rfl
        _ = ((A q z).comp (J₁ q z) - (A' q z).comp (J₁ q z)) +
              ((A' q z).comp (J₁ q z) - (A' q z).comp (J₂ q z)) := by abel
        _ = (A q z - A' q z).comp (J₁ q z) + (A' q z).comp (J₁ q z - J₂ q z) := by
            rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]
    rw [hdecomp]
    have hA_diff : ‖A q z - A' q z‖ ≤ L2 * δp := by
      have hh := norm_fderiv_scaledPredictionQ_sub_le_global (α := α) (χ := χ)
        (row := row) (N := N) (lval := lval) hχ hd hN hl hlh hQ2
        (scaledRelativePath b h γ₁ (fun r _ => B r) q (z, w₂))
        (scaledRelativePath b h γ₂ (fun r _ => B r) q (z, w₂))
      have hrel_eq : scaledRelativePath b h γ₁ (fun r _ => B r) q (z, w₂) -
          scaledRelativePath b h γ₂ (fun r _ => B r) q (z, w₂) =
          scaledPath b h γ₁ q z - scaledPath b h γ₂ q z := by
        simp [scaledRelativePath]
      have hnorm : ‖scaledRelativePath b h γ₁ (fun r _ => B r) q (z, w₂) -
          scaledRelativePath b h γ₂ (fun r _ => B r) q (z, w₂)‖ ≤ δp := by
        rw [hrel_eq]
        exact hδp q hq z
      calc ‖A q z - A' q z‖
          ≤ L2 * ‖scaledRelativePath b h γ₁ (fun r _ => B r) q (z, w₂) -
              scaledRelativePath b h γ₂ (fun r _ => B r) q (z, w₂)‖ := by
            simpa [A, A', L2, b, h] using hh
        _ ≤ L2 * δp := mul_le_mul_of_nonneg_left hnorm hL2_nonneg
    have hA'_bound : ‖A' q z‖ ≤ L1 := by
      have hh := norm_fderiv_scaledPredictionQ_global_le (α := α) (χ := χ)
        (row := row) (N := N) (lval := lval) hχ hd hN hl hlh hQ1
        (scaledRelativePath b h γ₂ (fun r _ => B r) q (z, w₂))
      simpa [A', L1, b, h] using hh
    have hJ₁_bound : ‖J₁ q z‖ ≤ D1 := hD₁ q hq z
    have hJ_diff : ‖J₁ q z - J₂ q z‖ ≤ δJ := hδJ q hq z
    have h1 : ‖(A q z - A' q z).comp (J₁ q z)‖ ≤ L2 * δp * D1 := by
      have hc := ContinuousLinearMap.opNorm_comp_le (A q z - A' q z) (J₁ q z)
      exact hc.trans (mul_le_mul hA_diff hJ₁_bound (norm_nonneg _) (mul_nonneg hL2_nonneg hδp0))
    have h2 : ‖(A' q z).comp (J₁ q z - J₂ q z)‖ ≤ L1 * δJ := by
      have hc := ContinuousLinearMap.opNorm_comp_le (A' q z) (J₁ q z - J₂ q z)
      exact hc.trans (mul_le_mul hA'_bound hJ_diff (norm_nonneg _) hL1_nonneg)
    calc ‖(A q z - A' q z).comp (J₁ q z) + (A' q z).comp (J₁ q z - J₂ q z)‖
        ≤ ‖(A q z - A' q z).comp (J₁ q z)‖ +
            ‖(A' q z).comp (J₁ q z - J₂ q z)‖ := norm_add_le _ _
      _ ≤ L2 * δp * D1 + L1 * δJ := add_le_add h1 h2
      _ = K := rfl
  have hGdiff_cont : ContinuousOn (fun q : ℝ => G₁ q z - G₂ q z) (Set.Icc (0 : ℝ) h) :=
    hG₁cont.sub hG₂cont
  have hGdiff_int : ∀ r ∈ Set.Icc (0 : ℝ) h,
      IntervalIntegrable (fun q : ℝ => G₁ q z - G₂ q z) volume (0 : ℝ) r := by
    intro r hr
    have h' : ContinuousOn (fun q : ℝ => G₁ q z - G₂ q z) (Set.uIcc (0 : ℝ) r) := by
      rw [Set.uIcc_of_le hr.1]
      exact hGdiff_cont.mono (fun q hq => ⟨hq.1, le_trans hq.2 hr.2⟩)
    exact h'.intervalIntegrable
  have hG1_int : ∀ r ∈ Set.Icc (0 : ℝ) h,
      IntervalIntegrable (fun q : ℝ => G₁ q z) volume (0 : ℝ) r := by
    intro r hr
    have h' : ContinuousOn (fun q : ℝ => G₁ q z) (Set.uIcc (0 : ℝ) r) := by
      rw [Set.uIcc_of_le hr.1]
      exact hG₁cont.mono (fun q hq => ⟨hq.1, le_trans hq.2 hr.2⟩)
    exact h'.intervalIntegrable
  have hG2_int : ∀ r ∈ Set.Icc (0 : ℝ) h,
      IntervalIntegrable (fun q : ℝ => G₂ q z) volume (0 : ℝ) r := by
    intro r hr
    have h' : ContinuousOn (fun q : ℝ => G₂ q z) (Set.uIcc (0 : ℝ) r) := by
      rw [Set.uIcc_of_le hr.1]
      exact hG₂cont.mono (fun q hq => ⟨hq.1, le_trans hq.2 hr.2⟩)
    exact h'.intervalIntegrable
  -- bounded primitive of the difference
  have hprim_bound : ∀ r ∈ Set.Icc (0 : ℝ) h,
      ‖∫ q in (0 : ℝ)..r, (G₁ q z - G₂ q z)‖ ≤ r * K := by
    intro r hr
    have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
      (f := fun q => G₁ q z - G₂ q z) hr.1
    have h2 : ∫ q in (0 : ℝ)..r, ‖G₁ q z - G₂ q z‖ ≤ ∫ _q in (0 : ℝ)..r, K := by
      refine intervalIntegral.integral_mono_on hr.1 (hGdiff_int r hr).norm intervalIntegrable_const ?_
      intro q hq
      exact hGdiff_bound q ⟨hq.1, le_trans hq.2 hr.2⟩
    have h3 : ∫ _q in (0 : ℝ)..r, K = r * K := by
      rw [intervalIntegral.integral_const]; simp
    exact h1.trans (h2.trans_eq h3)
  let H₁ : ℝ → (Phase →L[ℝ] Pos) := fun r => (N : ℝ)⁻¹ • ∫ q in (0 : ℝ)..r, G₁ q z
  let H₂ : ℝ → (Phase →L[ℝ] Pos) := fun r => (N : ℝ)⁻¹ • ∫ q in (0 : ℝ)..r, G₂ q z
  let Hv : ℝ → (Phase →L[ℝ] Pos) := fun r =>
    (N : ℝ)⁻¹ • ∫ q in (0 : ℝ)..r, (G₁ q z - G₂ q z)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hN)
  have hH₁_cont : ContinuousOn H₁ (Set.Icc (0 : ℝ) h) := by
    have hp : ContinuousOn (fun r : ℝ => ∫ q in (0 : ℝ)..r, G₁ q z) (Set.Icc (0 : ℝ) h) :=
      continuousOn_intervalIntegral_primitive hhpos.le hG₁cont
    exact continuousOn_const_smul_fun_gen hp ((N : ℝ)⁻¹)
  have hH₂_cont : ContinuousOn H₂ (Set.Icc (0 : ℝ) h) := by
    have hp : ContinuousOn (fun r : ℝ => ∫ q in (0 : ℝ)..r, G₂ q z) (Set.Icc (0 : ℝ) h) :=
      continuousOn_intervalIntegral_primitive hhpos.le hG₂cont
    exact continuousOn_const_smul_fun_gen hp ((N : ℝ)⁻¹)
  have hHv_cont : ContinuousOn Hv (Set.Icc (0 : ℝ) h) := by
    have hp : ContinuousOn (fun r : ℝ => ∫ q in (0 : ℝ)..r, (G₁ q z - G₂ q z))
        (Set.Icc (0 : ℝ) h) :=
      continuousOn_intervalIntegral_primitive hhpos.le hGdiff_cont
    exact continuousOn_const_smul_fun_gen hp ((N : ℝ)⁻¹)
  have hHv_eq : ∀ r ∈ Set.Icc (0 : ℝ) u, H₁ r - H₂ r = Hv r := by
    intro r hr
    have hr_h : r ∈ Set.Icc (0 : ℝ) h := ⟨hr.1, le_trans hr.2 hu.2⟩
    have hi1 := hG1_int r hr_h
    have hi2 := hG2_int r hr_h
    dsimp [H₁, H₂, Hv]
    calc ((N : ℝ)⁻¹ • ∫ q in (0 : ℝ)..r, G₁ q z) -
          ((N : ℝ)⁻¹ • ∫ q in (0 : ℝ)..r, G₂ q z)
        = (N : ℝ)⁻¹ • ((∫ q in (0 : ℝ)..r, G₁ q z) -
            (∫ q in (0 : ℝ)..r, G₂ q z)) := by
          rw [smul_sub]
      _ = (N : ℝ)⁻¹ • ∫ q in (0 : ℝ)..r, (G₁ q z - G₂ q z) := by
          rw [intervalIntegral.integral_sub hi1 hi2]
  have hH₁_int : IntervalIntegrable H₁ volume (0 : ℝ) u := by
    have hsub : Set.Icc (0 : ℝ) u ⊆ Set.Icc (0 : ℝ) h :=
      fun q hq => ⟨hq.1, le_trans hq.2 hu.2⟩
    have hcu : ContinuousOn H₁ (Set.Icc (0 : ℝ) u) := hH₁_cont.mono hsub
    have h' : ContinuousOn H₁ (Set.uIcc (0 : ℝ) u) := by rwa [Set.uIcc_of_le hu.1]
    exact h'.intervalIntegrable
  have hH₂_int : IntervalIntegrable H₂ volume (0 : ℝ) u := by
    have hsub : Set.Icc (0 : ℝ) u ⊆ Set.Icc (0 : ℝ) h :=
      fun q hq => ⟨hq.1, le_trans hq.2 hu.2⟩
    have hcu : ContinuousOn H₂ (Set.Icc (0 : ℝ) u) := hH₂_cont.mono hsub
    have h' : ContinuousOn H₂ (Set.uIcc (0 : ℝ) u) := by rwa [Set.uIcc_of_le hu.1]
    exact h'.intervalIntegrable
  have hHv_int : IntervalIntegrable Hv volume (0 : ℝ) u := by
    have hsub : Set.Icc (0 : ℝ) u ⊆ Set.Icc (0 : ℝ) h :=
      fun q hq => ⟨hq.1, le_trans hq.2 hu.2⟩
    have hcu : ContinuousOn Hv (Set.Icc (0 : ℝ) u) := hHv_cont.mono hsub
    have h' : ContinuousOn Hv (Set.uIcc (0 : ℝ) u) := by rwa [Set.uIcc_of_le hu.1]
    exact h'.intervalIntegrable
  have hpos_eq : (h⁻¹ : ℝ) • ((∫ r in (0 : ℝ)..u, H₁ r) - (∫ r in (0 : ℝ)..u, H₂ r)) =
      (h⁻¹ : ℝ) • ∫ r in (0 : ℝ)..u, Hv r := by
    rw [← intervalIntegral.integral_sub hH₁_int hH₂_int]
    congr 1
    refine intervalIntegral.integral_congr ?_
    intro r hr
    rw [Set.uIcc_of_le hu.1] at hr
    exact hHv_eq r hr
  have hvel_eq : (N : ℝ)⁻¹ • ((∫ q in (0 : ℝ)..u, G₁ q z) - (∫ q in (0 : ℝ)..u, G₂ q z)) =
      (N : ℝ)⁻¹ • ∫ q in (0 : ℝ)..u, (G₁ q z - G₂ q z) := by
    rw [intervalIntegral.integral_sub (hG1_int u ⟨hu.1, hu.2⟩) (hG2_int u ⟨hu.1, hu.2⟩)]
  -- bound the difference of the two components
  have hvel_bound : ‖(N : ℝ)⁻¹ • ∫ q in (0 : ℝ)..u, (G₁ q z - G₂ q z)‖ ≤
      (N : ℝ)⁻¹ * h * K := by
    have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
      (f := fun q => G₁ q z - G₂ q z) hu.1
    have h2 : ∫ q in (0 : ℝ)..u, ‖G₁ q z - G₂ q z‖ ≤ ∫ _q in (0 : ℝ)..u, K := by
      refine intervalIntegral.integral_mono_on hu.1 (hGdiff_int u ⟨hu.1, hu.2⟩).norm
        intervalIntegrable_const ?_
      intro q hq
      exact hGdiff_bound q ⟨hq.1, le_trans hq.2 hu.2⟩
    have h3 : ∫ _q in (0 : ℝ)..u, K = u * K := by
      rw [intervalIntegral.integral_const]; simp
    have hInt_u : ‖∫ q in (0 : ℝ)..u, (G₁ q z - G₂ q z)‖ ≤ u * K :=
      h1.trans (h2.trans_eq h3)
    calc ‖(N : ℝ)⁻¹ • ∫ q in (0 : ℝ)..u, (G₁ q z - G₂ q z)‖
        ≤ (N : ℝ)⁻¹ * (u * K) := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hNpos)]
          exact mul_le_mul_of_nonneg_left hInt_u (inv_nonneg.mpr hNpos.le)
      _ ≤ (N : ℝ)⁻¹ * (h * K) := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hNpos.le)
          exact mul_le_mul_of_nonneg_right hu.2 hK_nonneg
      _ = (N : ℝ)⁻¹ * h * K := by ring
  have hHv_bound : ∀ r ∈ Set.Icc (0 : ℝ) h, ‖Hv r‖ ≤ (N : ℝ)⁻¹ * h * K := by
    intro r hr
    have hb := hprim_bound r hr
    calc ‖Hv r‖ = ‖(N : ℝ)⁻¹ • ∫ q in (0 : ℝ)..r, (G₁ q z - G₂ q z)‖ := rfl
      _ ≤ (N : ℝ)⁻¹ * (r * K) := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hNpos)]
          exact mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hNpos.le)
      _ ≤ (N : ℝ)⁻¹ * (h * K) := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hNpos.le)
          exact mul_le_mul_of_nonneg_right hr.2 hK_nonneg
      _ = (N : ℝ)⁻¹ * h * K := by ring
  have hpos_bound : ‖(h⁻¹ : ℝ) • ∫ r in (0 : ℝ)..u, Hv r‖ ≤ (N : ℝ)⁻¹ * h * K := by
    have hHnormInt : IntervalIntegrable (fun r : ℝ => ‖Hv r‖) volume (0 : ℝ) u := by
      have hsub : Set.Icc (0 : ℝ) u ⊆ Set.Icc (0 : ℝ) h :=
        fun q hq => ⟨hq.1, le_trans hq.2 hu.2⟩
      have hcontu : ContinuousOn (fun r : ℝ => ‖Hv r‖) (Set.Icc (0 : ℝ) u) :=
        (hHv_cont.mono hsub).norm
      have h' : ContinuousOn (fun r : ℝ => ‖Hv r‖) (Set.uIcc (0 : ℝ) u) := by
        rwa [Set.uIcc_of_le hu.1]
      exact h'.intervalIntegrable
    have h1 : ‖∫ r in (0 : ℝ)..u, Hv r‖ ≤ u * ((N : ℝ)⁻¹ * h * K) := by
      have hnorm := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
        (f := Hv) hu.1
      have hmono : ∫ r in (0 : ℝ)..u, ‖Hv r‖ ≤ ∫ _r in (0 : ℝ)..u, ((N : ℝ)⁻¹ * h * K) := by
        refine intervalIntegral.integral_mono_on hu.1 hHnormInt intervalIntegrable_const ?_
        intro r hr
        exact hHv_bound r ⟨hr.1, le_trans hr.2 hu.2⟩
      have hconst : ∫ _r in (0 : ℝ)..u, ((N : ℝ)⁻¹ * h * K) =
          u * ((N : ℝ)⁻¹ * h * K) := by
        rw [intervalIntegral.integral_const]; simp
      exact hnorm.trans (hmono.trans_eq hconst)
    have h2 : h⁻¹ * (u * ((N : ℝ)⁻¹ * h * K)) ≤
        h⁻¹ * (h * ((N : ℝ)⁻¹ * h * K)) := by
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hhpos.le)
      have hNK : 0 ≤ (N : ℝ)⁻¹ * h * K := by positivity
      exact mul_le_mul_of_nonneg_right hu.2 hNK
    calc ‖(h⁻¹ : ℝ) • ∫ r in (0 : ℝ)..u, Hv r‖
        ≤ h⁻¹ * (u * ((N : ℝ)⁻¹ * h * K)) := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hhpos)]
          exact mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hhpos.le)
      _ ≤ h⁻¹ * (h * ((N : ℝ)⁻¹ * h * K)) := h2
      _ = (N : ℝ)⁻¹ * h * K := by field_simp [hhpos.ne']
  -- write the two derivatives and compare components
  have hFDS₁ : fderivScaledSummandUpdate (α := α) (χ := χ) (row := row) (N := N)
      (lval := lval) (b := b) (h := h) (γ := γ₁) (B := B) (w₂ := w₂) u z =
      (h⁻¹ • ∫ r in (0 : ℝ)..u, H₁ r).prod
        ((N : ℝ)⁻¹ • ∫ q in (0 : ℝ)..u, G₁ q z) := by
    unfold fderivScaledSummandUpdate
    dsimp [Q, G₁, A, J₁, H₁]
  have hFDS₂ : fderivScaledSummandUpdate (α := α) (χ := χ) (row := row) (N := N)
      (lval := lval) (b := b) (h := h) (γ := γ₂) (B := B) (w₂ := w₂) u z =
      (h⁻¹ • ∫ r in (0 : ℝ)..u, H₂ r).prod
        ((N : ℝ)⁻¹ • ∫ q in (0 : ℝ)..u, G₂ q z) := by
    unfold fderivScaledSummandUpdate
    dsimp [Q, G₂, A', J₂, H₂]
  rw [hFDS₁, hFDS₂]
  have hprod_general : ∀ (A A₁ B B₁ : Phase →L[ℝ] Pos),
      (A.prod B) - (A₁.prod B₁) = (A - A₁).prod (B - B₁) := by
    intro A A₁ B B₁
    apply ContinuousLinearMap.ext
    intro v
    change ((A.prod B) v) - ((A₁.prod B₁) v) = ((A - A₁).prod (B - B₁)) v
    simp [ContinuousLinearMap.prod_apply]
  have hprod_diff :
      (h⁻¹ • ∫ r in (0 : ℝ)..u, H₁ r).prod
          ((N : ℝ)⁻¹ • ∫ q in (0 : ℝ)..u, G₁ q z) -
        (h⁻¹ • ∫ r in (0 : ℝ)..u, H₂ r).prod
          ((N : ℝ)⁻¹ • ∫ q in (0 : ℝ)..u, G₂ q z) =
      ((h⁻¹ • ((∫ r in (0 : ℝ)..u, H₁ r) - (∫ r in (0 : ℝ)..u, H₂ r))).prod
        ((N : ℝ)⁻¹ • ((∫ q in (0 : ℝ)..u, G₁ q z) - (∫ q in (0 : ℝ)..u, G₂ q z)))) := by
    rw [smul_sub, smul_sub]
    exact hprod_general _ _ _ _
  rw [hprod_diff, hpos_eq, hvel_eq, ContinuousLinearMap.opNorm_prod, Prod.norm_def]
  exact max_le hpos_bound hvel_bound


end RieszChaos
