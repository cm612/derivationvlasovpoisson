module

public import RieszChaos.ProofsB.S5.Local.S5LocalDiffSummand

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

namespace RieszChaos

set_option maxHeartbeats 790000 in
/-- Local difference of the derivative of one scaled summand update for two
input path families with the same constant background.  Compared with the
global estimate, the uniform majorant `predMbar` is replaced by a variable
majorant `M` satisfying the pointwise / segment bounds. -/
lemma norm_fderivScaledSummandUpdate_diff_le_local
    {α : ℝ} {χ : ℝ → ℝ} {row : ScalesRow} {N : ℕ} {lval : ℝ}
    {γ₁ γ₂ : ℝ → Phase → Phase} {B : ℝ → Phase} {w₂ : Phase}
    (hχ : SmoothCutoff χ) (hN : 1 ≤ N) (hl : 0 < lval)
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
    {z : Phase}
    (hD₁ : ∀ q ∈ Set.Icc (0 : ℝ) (signH row N),
      ‖fderiv ℝ (scaledPath (signBPrime row N) (signH row N) γ₁ q) z‖ ≤ D1)
    (hδp : ∀ q ∈ Set.Icc (0 : ℝ) (signH row N),
      ‖scaledPath (signBPrime row N) (signH row N) γ₁ q z -
        scaledPath (signBPrime row N) (signH row N) γ₂ q z‖ ≤ δp)
    (hδJ : ∀ q ∈ Set.Icc (0 : ℝ) (signH row N),
      ‖fderiv ℝ (scaledPath (signBPrime row N) (signH row N) γ₁ q) z -
        fderiv ℝ (scaledPath (signBPrime row N) (signH row N) γ₂ q) z‖ ≤ δJ)
    {M : ℝ → ℝ}
    (hM₂ : ∀ q ∈ Set.Icc (0 : ℝ) (signH row N),
      predictionMScaled row N lval (signBPrime row N) (signH row N)
        (scaledRelativePath (signBPrime row N) (signH row N) γ₂ (fun r _ => B r)
          q (z, w₂)) ≤ M q)
    (hMseg : ∀ q ∈ Set.Icc (0 : ℝ) (signH row N),
      ∀ x ∈ segment ℝ
        (scaledRelativePath (signBPrime row N) (signH row N) γ₁ (fun r _ => B r)
          q (z, w₂))
        (scaledRelativePath (signBPrime row N) (signH row N) γ₂ (fun r _ => B r)
          q (z, w₂)),
        predictionMScaled row N lval (signBPrime row N) (signH row N) x ≤ M q)
    (hMint : IntervalIntegrable M volume (0 : ℝ) (signH row N))
    (hMnonneg : ∀ q ∈ Set.Icc (0 : ℝ) (signH row N), 0 ≤ M q)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) (signH row N)) :
    ‖fderivScaledSummandUpdate (α := α) (χ := χ) (row := row) (N := N)
        (lval := lval) (b := signBPrime row N) (h := signH row N)
        (γ := γ₁) (B := B) (w₂ := w₂) u z -
      fderivScaledSummandUpdate (α := α) (χ := χ) (row := row) (N := N)
        (lval := lval) (b := signBPrime row N) (h := signH row N)
        (γ := γ₂) (B := B) (w₂ := w₂) u z‖ ≤
      (N : ℝ)⁻¹ * signH row N *
        (hQ2.C 2 * (signBPrime row N / lval) * δp * D1 + hQ1.C 1 * δJ) *
        (∫ q in (0 : ℝ)..(signH row N), M q) := by
  let b : ℝ := signBPrime row N
  let h : ℝ := signH row N
  have hbpos : 0 < b := signBPrime_pos' row hN
  have hhpos : 0 < h := signH_pos'' row hN
  let Q : Phase → Pos := fun p => scaledPredictionQ α χ row N lval b h p
  have hQcd : ContDiff ℝ (⊤ : ℕ∞) Q :=
    contDiff_scaledPredictionQ hχ row hN hl b h
  have hdfQ_cont : Continuous (fderiv ℝ Q) := hQcd.continuous_fderiv (by simp)
  let c0 : ℝ := hQ2.C 2 * (b / lval) * δp * D1 + hQ1.C 1 * δJ
  have hc0_nonneg : 0 ≤ c0 := by
    have hC1 := hQ1.C_nonneg 1
    have hC2 := hQ2.C_nonneg 2
    have hdiv : 0 ≤ b / lval := div_nonneg hbpos.le hl.le
    dsimp [c0]
    positivity
  let rel₁ : ℝ → Phase := fun q =>
    scaledRelativePath b h γ₁ (fun r _ => B r) q (z, w₂)
  let rel₂ : ℝ → Phase := fun q =>
    scaledRelativePath b h γ₂ (fun r _ => B r) q (z, w₂)
  have hrel_cont : ∀ (γ : ℝ → Phase → Phase),
      (∀ x : Phase, ContinuousOn (fun r : ℝ => scaledPath b h γ r x)
        (Set.Icc (0 : ℝ) h)) →
      ContinuousOn (fun q : ℝ =>
        scaledRelativePath b h γ (fun r _ => B r) q (z, w₂))
        (Set.Icc (0 : ℝ) h) := by
    intro γ hγ
    have h2 : ContinuousOn (fun q : ℝ => scalePhase b h (B q)) (Set.Icc (0 : ℝ) h) :=
      (continuous_scalePhase b h).comp_continuousOn (by simpa [b, h] using hBcont)
    have hsub := (hγ z).sub h2
    refine hsub.congr ?_
    intro q hq
    simp [b, h, scaledRelativePath, scaledPath]
  have hrel₁ : ContinuousOn rel₁ (Set.Icc (0 : ℝ) h) :=
    hrel_cont γ₁ (by simpa [b, h] using hγ₁cont)
  have hrel₂ : ContinuousOn rel₂ (Set.Icc (0 : ℝ) h) :=
    hrel_cont γ₂ (by simpa [b, h] using hγ₂cont)
  let J₁ : ℝ → (Phase →L[ℝ] Phase) := fun q =>
    fderiv ℝ (scaledPath b h γ₁ q) z
  let J₂ : ℝ → (Phase →L[ℝ] Phase) := fun q =>
    fderiv ℝ (scaledPath b h γ₂ q) z
  have hJ₁cont : ContinuousOn J₁ (Set.Icc (0 : ℝ) h) := by
    simpa [J₁, b, h] using hJ₁cont z
  have hJ₂cont : ContinuousOn J₂ (Set.Icc (0 : ℝ) h) := by
    simpa [J₂, b, h] using hJ₂cont z
  let G₁ : ℝ → (Phase →L[ℝ] Pos) := fun q =>
    (fderiv ℝ Q (rel₁ q)).comp (J₁ q)
  let G₂ : ℝ → (Phase →L[ℝ] Pos) := fun q =>
    (fderiv ℝ Q (rel₂ q)).comp (J₂ q)
  have hG₁cont : ContinuousOn G₁ (Set.Icc (0 : ℝ) h) := by
    have hA : ContinuousOn (fun q : ℝ => fderiv ℝ Q (rel₁ q)) (Set.Icc (0 : ℝ) h) :=
      hdfQ_cont.comp_continuousOn hrel₁
    exact hA.clm_comp hJ₁cont
  have hG₂cont : ContinuousOn G₂ (Set.Icc (0 : ℝ) h) := by
    have hA : ContinuousOn (fun q : ℝ => fderiv ℝ Q (rel₂ q)) (Set.Icc (0 : ℝ) h) :=
      hdfQ_cont.comp_continuousOn hrel₂
    exact hA.clm_comp hJ₂cont
  have hrel_eq : ∀ q : ℝ, rel₁ q - rel₂ q =
      scaledPath b h γ₁ q z - scaledPath b h γ₂ q z := by
    intro q
    simp [rel₁, rel₂, scaledRelativePath]
  have hGdiff_bound : ∀ q ∈ Set.Icc (0 : ℝ) h,
      ‖G₁ q - G₂ q‖ ≤ h * M q * c0 := by
    intro q hq
    have hMnn : 0 ≤ M q := hMnonneg q hq
    have hA_diff : ‖fderiv ℝ Q (rel₁ q) - fderiv ℝ Q (rel₂ q)‖ ≤
        hQ2.C 2 * (b / lval) * h * M q * δp := by
      have hlip := norm_fderiv_scaledPredictionQ_sub_le_of_majorant
        (α := α) (χ := χ) (row := row) (N := N) (lval := lval)
        hχ hN hl hQ2 (p := rel₁ q) (q := rel₂ q) (M := M q) (hMseg q hq)
      have hdnorm : ‖rel₁ q - rel₂ q‖ ≤ δp := by
        rw [hrel_eq q]
        exact hδp q hq
      have hC2 := hQ2.C_nonneg 2
      have hdiv : 0 ≤ b / lval := div_nonneg hbpos.le hl.le
      have hcoef : 0 ≤ hQ2.C 2 * (b / lval) * h * M q := by positivity
      calc ‖fderiv ℝ Q (rel₁ q) - fderiv ℝ Q (rel₂ q)‖
          ≤ (hQ2.C 2 * (b / lval) * h * M q) * ‖rel₁ q - rel₂ q‖ := hlip
        _ ≤ (hQ2.C 2 * (b / lval) * h * M q) * δp :=
            mul_le_mul_of_nonneg_left hdnorm hcoef
        _ = hQ2.C 2 * (b / lval) * h * M q * δp := by ring
    have hA'_bound : ‖fderiv ℝ Q (rel₂ q)‖ ≤ hQ1.C 1 * h * M q := by
      have h1 := norm_fderiv_scaledPredictionQ_le_majorant
        (α := α) (χ := χ) (row := row) (N := N) (lval := lval)
        hχ hN hl hQ1 (rel₂ q)
      have hC1 := hQ1.C_nonneg 1
      have hcoef : 0 ≤ hQ1.C 1 * h := by positivity
      exact h1.trans (mul_le_mul_of_nonneg_left (hM₂ q hq) hcoef)
    have hJ₁_bound : ‖J₁ q‖ ≤ D1 := hD₁ q hq
    have hJ_diff : ‖J₁ q - J₂ q‖ ≤ δJ := hδJ q hq
    have hfix_δp : 0 ≤ hQ2.C 2 * (b / lval) * h * M q * δp := by
      have hC2 := hQ2.C_nonneg 2
      have hdiv : 0 ≤ b / lval := div_nonneg hbpos.le hl.le
      positivity
    have hfix_J : 0 ≤ hQ1.C 1 * h * M q := by
      have hC1 := hQ1.C_nonneg 1
      positivity
    have h1 : ‖(fderiv ℝ Q (rel₁ q) - fderiv ℝ Q (rel₂ q)).comp (J₁ q)‖ ≤
        (hQ2.C 2 * (b / lval) * h * M q * δp) * D1 := by
      have hc := ContinuousLinearMap.opNorm_comp_le
        (fderiv ℝ Q (rel₁ q) - fderiv ℝ Q (rel₂ q)) (J₁ q)
      exact hc.trans (mul_le_mul hA_diff hJ₁_bound (norm_nonneg _) hfix_δp)
    have h2 : ‖(fderiv ℝ Q (rel₂ q)).comp (J₁ q - J₂ q)‖ ≤
        (hQ1.C 1 * h * M q) * δJ := by
      have hc := ContinuousLinearMap.opNorm_comp_le
        (fderiv ℝ Q (rel₂ q)) (J₁ q - J₂ q)
      exact hc.trans (mul_le_mul hA'_bound hJ_diff (norm_nonneg _) hfix_J)
    have hdecomp : G₁ q - G₂ q =
        (fderiv ℝ Q (rel₁ q) - fderiv ℝ Q (rel₂ q)).comp (J₁ q) +
          (fderiv ℝ Q (rel₂ q)).comp (J₁ q - J₂ q) := by
      calc G₁ q - G₂ q
          = (fderiv ℝ Q (rel₁ q)).comp (J₁ q) -
              (fderiv ℝ Q (rel₂ q)).comp (J₂ q) := rfl
        _ = ((fderiv ℝ Q (rel₁ q)).comp (J₁ q) -
              (fderiv ℝ Q (rel₂ q)).comp (J₁ q)) +
              ((fderiv ℝ Q (rel₂ q)).comp (J₁ q) -
              (fderiv ℝ Q (rel₂ q)).comp (J₂ q)) := by abel
        _ = (fderiv ℝ Q (rel₁ q) - fderiv ℝ Q (rel₂ q)).comp (J₁ q) +
              (fderiv ℝ Q (rel₂ q)).comp (J₁ q - J₂ q) := by
            rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]
    rw [hdecomp]
    calc ‖(fderiv ℝ Q (rel₁ q) - fderiv ℝ Q (rel₂ q)).comp (J₁ q) +
            (fderiv ℝ Q (rel₂ q)).comp (J₁ q - J₂ q)‖
        ≤ ‖(fderiv ℝ Q (rel₁ q) - fderiv ℝ Q (rel₂ q)).comp (J₁ q)‖ +
            ‖(fderiv ℝ Q (rel₂ q)).comp (J₁ q - J₂ q)‖ := norm_add_le _ _
      _ ≤ (hQ2.C 2 * (b / lval) * h * M q * δp) * D1 +
            (hQ1.C 1 * h * M q) * δJ := add_le_add h1 h2
      _ = h * M q * c0 := by dsimp [c0]; ring
  have hGdiff_cont : ContinuousOn (fun q : ℝ => G₁ q - G₂ q) (Set.Icc (0 : ℝ) h) :=
    hG₁cont.sub hG₂cont
  have hint_G : ∀ (r : ℝ), r ∈ Set.Icc (0 : ℝ) h →
      IntervalIntegrable (fun q : ℝ => G₁ q - G₂ q) volume (0 : ℝ) r := by
    intro r hr
    have h' : ContinuousOn (fun q : ℝ => G₁ q - G₂ q) (Set.uIcc (0 : ℝ) r) := by
      rw [Set.uIcc_of_le hr.1]
      exact hGdiff_cont.mono (fun q hq => ⟨hq.1, le_trans hq.2 hr.2⟩)
    exact h'.intervalIntegrable
  have hG1_int : ∀ r ∈ Set.Icc (0 : ℝ) h,
      IntervalIntegrable G₁ volume (0 : ℝ) r := by
    intro r hr
    have h' : ContinuousOn G₁ (Set.uIcc (0 : ℝ) r) := by
      rw [Set.uIcc_of_le hr.1]
      exact hG₁cont.mono (fun q hq => ⟨hq.1, le_trans hq.2 hr.2⟩)
    exact h'.intervalIntegrable
  have hG2_int : ∀ r ∈ Set.Icc (0 : ℝ) h,
      IntervalIntegrable G₂ volume (0 : ℝ) r := by
    intro r hr
    have h' : ContinuousOn G₂ (Set.uIcc (0 : ℝ) r) := by
      rw [Set.uIcc_of_le hr.1]
      exact hG₂cont.mono (fun q hq => ⟨hq.1, le_trans hq.2 hr.2⟩)
    exact h'.intervalIntegrable
  have hMint_u : IntervalIntegrable M volume (0 : ℝ) u := by
    refine hMint.mono_set ?_
    rw [Set.uIcc_of_le hu.1, Set.uIcc_of_le hhpos.le]
    intro x hx
    exact ⟨hx.1, le_trans hx.2 hu.2⟩
  have hMint_r : ∀ r ∈ Set.Icc (0 : ℝ) h, IntervalIntegrable M volume (0 : ℝ) r := by
    intro r hr
    refine hMint.mono_set ?_
    rw [Set.uIcc_of_le hr.1, Set.uIcc_of_le hhpos.le]
    intro x hx
    exact ⟨hx.1, le_trans hx.2 hr.2⟩
  have hKint : ∀ r ∈ Set.Icc (0 : ℝ) h,
      IntervalIntegrable (fun q : ℝ => h * M q * c0) volume (0 : ℝ) r := by
    intro r hr
    have h := (hMint_r r hr).mul_const (h * c0)
    refine h.congr ?_
    intro q _hq
    ring
  have hInt_bound : ∀ r ∈ Set.Icc (0 : ℝ) h,
      ‖∫ q in (0 : ℝ)..r, (G₁ q - G₂ q)‖ ≤ ∫ q in (0 : ℝ)..r, (h * M q * c0) := by
    intro r hr
    calc ‖∫ q in (0 : ℝ)..r, (G₁ q - G₂ q)‖
        ≤ ∫ q in (0 : ℝ)..r, ‖G₁ q - G₂ q‖ :=
          intervalIntegral.norm_integral_le_integral_norm (μ := volume) hr.1
      _ ≤ ∫ q in (0 : ℝ)..r, (h * M q * c0) := by
          refine intervalIntegral.integral_mono_on hr.1 (hint_G r hr).norm (hKint r hr) ?_
          intro q hq
          exact hGdiff_bound q ⟨hq.1, le_trans hq.2 hr.2⟩
  have hInt_le_h : ∀ r ∈ Set.Icc (0 : ℝ) h,
      ∫ q in (0 : ℝ)..r, (h * M q * c0) ≤ ∫ q in (0 : ℝ)..h, (h * M q * c0) := by
    intro r hr
    refine intervalIntegral.integral_mono_interval (le_refl (0 : ℝ)) hr.1 hr.2 ?_
      (hKint h ⟨hhpos.le, le_rfl⟩)
    refine (ae_restrict_mem measurableSet_Ioc).mono fun q hq => ?_
    have hMnn : 0 ≤ M q := hMnonneg q ⟨hq.1.le, hq.2⟩
    positivity
  have hvel_bound : ‖(N : ℝ)⁻¹ • ∫ q in (0 : ℝ)..u, (G₁ q - G₂ q)‖ ≤
      (N : ℝ)⁻¹ * ∫ q in (0 : ℝ)..h, (h * M q * c0) := by
    have h1 := hInt_bound u ⟨hu.1, hu.2⟩
    have h2 := hInt_le_h u ⟨hu.1, hu.2⟩
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hN)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hNpos)]
    exact mul_le_mul_of_nonneg_left (h1.trans h2) (inv_nonneg.mpr hNpos.le)
  let H₁ : ℝ → (Phase →L[ℝ] Pos) := fun r => (N : ℝ)⁻¹ • ∫ q in (0 : ℝ)..r, G₁ q
  let H₂ : ℝ → (Phase →L[ℝ] Pos) := fun r => (N : ℝ)⁻¹ • ∫ q in (0 : ℝ)..r, G₂ q
  let Hv : ℝ → (Phase →L[ℝ] Pos) := fun r =>
    (N : ℝ)⁻¹ • ∫ q in (0 : ℝ)..r, (G₁ q - G₂ q)
  have hHv_cont : ContinuousOn Hv (Set.Icc (0 : ℝ) h) := by
    have hp : ContinuousOn (fun r : ℝ => ∫ q in (0 : ℝ)..r, (G₁ q - G₂ q))
        (Set.Icc (0 : ℝ) h) :=
      continuousOn_intervalIntegral_primitive hhpos.le hGdiff_cont
    exact continuousOn_const_smul_fun_gen hp ((N : ℝ)⁻¹)
  have hHv_bound : ∀ r ∈ Set.Icc (0 : ℝ) h,
      ‖Hv r‖ ≤ (N : ℝ)⁻¹ * ∫ q in (0 : ℝ)..h, (h * M q * c0) := by
    intro r hr
    have h1 := hInt_bound r hr
    have h2 := hInt_le_h r hr
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hN)
    calc ‖Hv r‖ = ‖(N : ℝ)⁻¹ • ∫ q in (0 : ℝ)..r, (G₁ q - G₂ q)‖ := rfl
      _ = (N : ℝ)⁻¹ * ‖∫ q in (0 : ℝ)..r, (G₁ q - G₂ q)‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hNpos)]
      _ ≤ (N : ℝ)⁻¹ * ∫ q in (0 : ℝ)..h, (h * M q * c0) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) (inv_nonneg.mpr hNpos.le)
  have hHv_int : IntervalIntegrable Hv volume (0 : ℝ) u := by
    refine (hHv_cont.mono ?_).intervalIntegrable
    rw [Set.uIcc_of_le hu.1]
    intro r hr
    exact ⟨hr.1, le_trans hr.2 hu.2⟩
  have hHv_norm_int : IntervalIntegrable (fun r : ℝ => ‖Hv r‖) volume (0 : ℝ) u :=
    hHv_int.norm
  have hpos_bound : ‖(h⁻¹ : ℝ) • ∫ r in (0 : ℝ)..u, Hv r‖ ≤
      (N : ℝ)⁻¹ * ∫ q in (0 : ℝ)..h, (h * M q * c0) := by
    let Bv : ℝ := (N : ℝ)⁻¹ * ∫ q in (0 : ℝ)..h, (h * M q * c0)
    have hBv_nonneg : 0 ≤ Bv := by
      have hNinv : 0 ≤ (N : ℝ)⁻¹ := by positivity
      have hKnonneg : 0 ≤ ∫ q in (0 : ℝ)..h, (h * M q * c0) := by
        have hnonneg : 0 ≤ᵐ[volume.restrict (Set.Ioc (0 : ℝ) h)] (fun q : ℝ => h * M q * c0) :=
          (ae_restrict_mem measurableSet_Ioc).mono fun q hq => by
            have hMnn : 0 ≤ M q := hMnonneg q ⟨hq.1.le, hq.2⟩
            positivity
        have h1 := intervalIntegral.integral_mono_interval (c := (0 : ℝ)) (a := (0 : ℝ))
          (b := (0 : ℝ)) (d := h) le_rfl le_rfl hhpos.le hnonneg
          (hKint h ⟨hhpos.le, le_rfl⟩)
        simpa using h1
      dsimp [Bv]
      positivity
    have h1 : ‖∫ r in (0 : ℝ)..u, Hv r‖ ≤ u * Bv := by
      calc ‖∫ r in (0 : ℝ)..u, Hv r‖
          ≤ ∫ r in (0 : ℝ)..u, ‖Hv r‖ :=
            intervalIntegral.norm_integral_le_integral_norm (μ := volume) hu.1
        _ ≤ ∫ _r in (0 : ℝ)..u, Bv := by
            refine intervalIntegral.integral_mono_on hu.1 hHv_norm_int
              intervalIntegrable_const ?_
            intro r hr
            exact hHv_bound r ⟨hr.1, le_trans hr.2 hu.2⟩
        _ = u * Bv := by rw [intervalIntegral.integral_const]; simp
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hhpos)]
    have h2 : h⁻¹ * (u * Bv) ≤ Bv := by
      have hratio : u / h ≤ 1 := (div_le_one hhpos).mpr hu.2
      have hEq : h⁻¹ * (u * Bv) = (u / h) * Bv := by field_simp [hhpos.ne']
      rw [hEq]
      nlinarith [hBv_nonneg, hratio]
    exact (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hhpos.le)).trans h2
  have hH₁_int : IntervalIntegrable H₁ volume (0 : ℝ) u := by
    have hp : ContinuousOn (fun r : ℝ => ∫ q in (0 : ℝ)..r, G₁ q) (Set.Icc (0 : ℝ) h) :=
      continuousOn_intervalIntegral_primitive hhpos.le hG₁cont
    have hcont : ContinuousOn H₁ (Set.Icc (0 : ℝ) h) :=
      continuousOn_const_smul_fun_gen hp ((N : ℝ)⁻¹)
    refine (hcont.mono ?_).intervalIntegrable
    rw [Set.uIcc_of_le hu.1]
    intro r hr
    exact ⟨hr.1, le_trans hr.2 hu.2⟩
  have hH₂_int : IntervalIntegrable H₂ volume (0 : ℝ) u := by
    have hp : ContinuousOn (fun r : ℝ => ∫ q in (0 : ℝ)..r, G₂ q) (Set.Icc (0 : ℝ) h) :=
      continuousOn_intervalIntegral_primitive hhpos.le hG₂cont
    have hcont : ContinuousOn H₂ (Set.Icc (0 : ℝ) h) :=
      continuousOn_const_smul_fun_gen hp ((N : ℝ)⁻¹)
    refine (hcont.mono ?_).intervalIntegrable
    rw [Set.uIcc_of_le hu.1]
    intro r hr
    exact ⟨hr.1, le_trans hr.2 hu.2⟩
  have hHv_eq : ∀ r ∈ Set.Icc (0 : ℝ) u, H₁ r - H₂ r = Hv r := by
    intro r hr
    have hr_h : r ∈ Set.Icc (0 : ℝ) h := ⟨hr.1, le_trans hr.2 hu.2⟩
    have hi1 := hG1_int r hr_h
    have hi2 := hG2_int r hr_h
    dsimp [H₁, H₂, Hv]
    calc ((N : ℝ)⁻¹ • ∫ q in (0 : ℝ)..r, G₁ q) -
          ((N : ℝ)⁻¹ • ∫ q in (0 : ℝ)..r, G₂ q)
        = (N : ℝ)⁻¹ • ((∫ q in (0 : ℝ)..r, G₁ q) -
            (∫ q in (0 : ℝ)..r, G₂ q)) :=
          (smul_sub ((N : ℝ)⁻¹) (∫ q in (0 : ℝ)..r, G₁ q)
            (∫ q in (0 : ℝ)..r, G₂ q)).symm
      _ = (N : ℝ)⁻¹ • ∫ q in (0 : ℝ)..r, (G₁ q - G₂ q) := by
          rw [intervalIntegral.integral_sub hi1 hi2]
  have hpos_eq : (h⁻¹ : ℝ) • ((∫ r in (0 : ℝ)..u, H₁ r) -
      (∫ r in (0 : ℝ)..u, H₂ r)) =
      (h⁻¹ : ℝ) • ∫ r in (0 : ℝ)..u, Hv r := by
    rw [← intervalIntegral.integral_sub hH₁_int hH₂_int]
    congr 1
    refine intervalIntegral.integral_congr ?_
    intro r hr
    rw [Set.uIcc_of_le hu.1] at hr
    exact hHv_eq r hr
  have hvel_eq : (N : ℝ)⁻¹ • ((∫ q in (0 : ℝ)..u, G₁ q) -
      (∫ q in (0 : ℝ)..u, G₂ q)) =
      (N : ℝ)⁻¹ • ∫ q in (0 : ℝ)..u, (G₁ q - G₂ q) := by
    rw [intervalIntegral.integral_sub (hG1_int u ⟨hu.1, hu.2⟩) (hG2_int u ⟨hu.1, hu.2⟩)]
  have hFDS₁ : fderivScaledSummandUpdate (α := α) (χ := χ) (row := row) (N := N)
      (lval := lval) (b := b) (h := h) (γ := γ₁) (B := B) (w₂ := w₂) u z =
      ((h⁻¹ : ℝ) • ∫ r in (0 : ℝ)..u, H₁ r).prod
        ((N : ℝ)⁻¹ • ∫ q in (0 : ℝ)..u, G₁ q) := by
    unfold fderivScaledSummandUpdate
    dsimp [Q, G₁, H₁, J₁]
  have hFDS₂ : fderivScaledSummandUpdate (α := α) (χ := χ) (row := row) (N := N)
      (lval := lval) (b := b) (h := h) (γ := γ₂) (B := B) (w₂ := w₂) u z =
      ((h⁻¹ : ℝ) • ∫ r in (0 : ℝ)..u, H₂ r).prod
        ((N : ℝ)⁻¹ • ∫ q in (0 : ℝ)..u, G₂ q) := by
    unfold fderivScaledSummandUpdate
    dsimp [Q, G₂, H₂, J₂]
  rw [hFDS₁, hFDS₂]
  have hprod_general : ∀ (A A₁ B B₁ : Phase →L[ℝ] Pos),
      (A.prod B) - (A₁.prod B₁) = (A - A₁).prod (B - B₁) := by
    intro A A₁ B B₁
    apply ContinuousLinearMap.ext
    intro v
    change ((A.prod B) v) - ((A₁.prod B₁) v) = ((A - A₁).prod (B - B₁)) v
    simp [ContinuousLinearMap.prod_apply]
  have hprod_diff :
      ((h⁻¹ : ℝ) • ∫ r in (0 : ℝ)..u, H₁ r).prod
          ((N : ℝ)⁻¹ • ∫ q in (0 : ℝ)..u, G₁ q) -
        ((h⁻¹ : ℝ) • ∫ r in (0 : ℝ)..u, H₂ r).prod
          ((N : ℝ)⁻¹ • ∫ q in (0 : ℝ)..u, G₂ q) =
      ((h⁻¹ : ℝ) • ((∫ r in (0 : ℝ)..u, H₁ r) - (∫ r in (0 : ℝ)..u, H₂ r))).prod
        ((N : ℝ)⁻¹ • ((∫ q in (0 : ℝ)..u, G₁ q) - (∫ q in (0 : ℝ)..u, G₂ q))) := by
    rw [smul_sub, smul_sub]
    exact hprod_general _ _ _ _
  have hIntK_eq : ∫ q in (0 : ℝ)..h, (h * M q * c0) =
      h * c0 * ∫ q in (0 : ℝ)..h, M q := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext q
    ring
  rw [hIntK_eq] at hpos_bound hvel_bound
  rw [hprod_diff, hpos_eq, hvel_eq, ContinuousLinearMap.opNorm_prod, Prod.norm_def]
  refine max_le ?_ ?_
  · simpa [Prod.fst, c0, mul_assoc] using hpos_bound
  · simpa [Prod.snd, c0, mul_assoc] using hvel_bound

end RieszChaos
