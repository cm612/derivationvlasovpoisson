module

public import RieszChaos.ProofsB.S5.Perturb.RadiusOneCompose
public import RieszChaos.ProofsB.S5.TwoPreimage.S5TwoPreimageScalingAdapter

/-!
# The position-row sharpening of the S5 one-step perturbation

The full scaled perturbation `‖fderiv scaledPath - freeScaledCLM‖` does not
decay like `q / h`: a close pair produces an `N^{-a_0}` spike in the
velocity-output row of the scaled derivative at `q ≍ B_l`.  However the
`fiberX` sections depend only on the *position-output row* of the scaled
derivative difference.  The position row carries an extra factor `q / h`
because of the double time integral in the position update.

This file proves the position-row summand estimate, upgrades the one-step
perturbation and its closed-unit-ball version to the position row, and
records the resulting eventual perturbation on the radius-one good zone.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

namespace RieszChaos.ProofsB.S5Uniform

open RieszChaos
open RieszChaos.ProofsB.M2RadiusOne

set_option maxHeartbeats 600000 in
/-- Position-row version of `norm_fderivScaledSummandUpdate_le_local`: the
first component of the derivative of one scaled summand update is bounded by
`(u / h) * 9 * C₁ * D * H^l_{ik}` instead of `9 * C₁ * D * H^l_{ik}`. -/
lemma norm_fst_comp_fderivScaledSummandUpdate_le_local
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow} {N : ℕ} {lval : ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {γ : ℝ → Phase → Phase} {B : ℝ → Phase} {w₂ : Phase}
    {s : ℝ} (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (_hd : (row.d : ℝ) < 1) (hN : 1 ≤ N)
    (hl : 0 < lval) (_hlh : lval ≤ signH row N)
    (hQ : PredictionScaledForceDerivInput α χ row N lval 1)
    (hγcont : ∀ x : Phase, ContinuousOn (fun r : ℝ =>
      scaledPath (signBPrime row N) (signH row N) γ r x)
      (Set.Icc (0 : ℝ) (signH row N)))
    (hJcont : ∀ x : Phase, ContinuousOn (fun r : ℝ =>
      fderiv ℝ (scaledPath (signBPrime row N) (signH row N) γ r) x)
      (Set.Icc (0 : ℝ) (signH row N)))
    (hBcont : ContinuousOn B (Set.Icc (0 : ℝ) (signH row N)))
    {D : ℝ} (hD0 : 0 ≤ D) {z : Phase}
    (hD : ∀ r ∈ Set.Icc (0 : ℝ) (signH row N),
      ‖fderiv ℝ (scaledPath (signBPrime row N) (signH row N) γ r) z‖ ≤ D)
    (hMcomp : MajorantComparable row N lval (signBPrime row N) (signH row N) 9
      Φ γ (fun r _ => B r) s (z, w₂))
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) (signH row N)) :
    ‖(ContinuousLinearMap.fst ℝ Pos Pos).comp
        (fderivScaledSummandUpdate (α := α) (χ := χ) (row := row) (N := N)
          (lval := lval) (b := signBPrime row N) (h := signH row N)
          (γ := γ) (B := B) (w₂ := w₂) u z)‖ ≤
      (u / signH row N) *
        (9 * (hQ.C 1) * D * predictionHAt row N lval Φ s
          (unscalePhase (signBPrime row N) (signH row N) z)
          (unscalePhase (signBPrime row N) (signH row N) w₂)) := by
  let b : ℝ := signBPrime row N
  let h : ℝ := signH row N
  have hbpos : 0 < b := signBPrime_pos' row hN
  have hhpos : 0 < h := signH_pos'' row hN
  have hhle : h ≤ 1 := signH_le_one'' row hrow hN
  have hCnonneg : 0 ≤ hQ.C 1 := hQ.C_nonneg 1
  let Q : Phase → Pos := fun p => scaledPredictionQ α χ row N lval b h p
  have hQcd : ContDiff ℝ (⊤ : ℕ∞) Q := by
    dsimp [Q]; exact contDiff_scaledPredictionQ hχ row hN hl b h
  have hdfQ_cont : Continuous (fderiv ℝ Q) := hQcd.continuous_fderiv (by simp)
  have hQderiv : ∀ p : Phase, ‖fderiv ℝ Q p‖ ≤ hQ.C 1 * h * predictionMScaled row N lval b h p := by
    intro p
    have h := hQ.deriv 1 le_rfl le_rfl p
    rw [norm_iteratedFDeriv_one] at h
    simpa [Q, b, h, Nat.sub_self, pow_zero, mul_one] using h
  let Mfun : ℝ → ℝ := fun q => predictionMAt row N lval Φ s q
    (unscalePhase b h z) (unscalePhase b h w₂)
  have hMcont : ContinuousOn Mfun (Set.Icc (0 : ℝ) h) := by
    dsimp [Mfun]
    exact continuousOn_predictionMAt_all hΦ hs hT hhle row N lval hN hl _ _
  have hMnonneg : ∀ q : ℝ, 0 ≤ Mfun q := by
    intro q
    dsimp [Mfun]
    unfold predictionMAt
    exact predictionM_nonneg row hN hl _ _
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
  let Cc : ℝ := 9 * (hQ.C 1) * D * h
  have hCc0 : 0 ≤ Cc := by
    dsimp [Cc]
    positivity
  have hGbound : ∀ q ∈ Set.Icc (0 : ℝ) h, ‖G q z‖ ≤ Cc * Mfun q := by
    intro q hq
    have hA : ‖fderiv ℝ Q (scaledRelativePath b h γ (fun r _ => B r) q (z, w₂))‖ ≤
        hQ.C 1 * h * predictionMScaled row N lval b h
          (scaledRelativePath b h γ (fun r _ => B r) q (z, w₂)) := hQderiv _
    have hM := hMcomp q hq
    have hM' : predictionMScaled row N lval b h
          (scaledRelativePath b h γ (fun r _ => B r) q (z, w₂)) ≤ 9 * Mfun q := hM
    have hA' : ‖fderiv ℝ Q (scaledRelativePath b h γ (fun r _ => B r) q (z, w₂))‖ ≤
        hQ.C 1 * h * (9 * Mfun q) := by
      refine hA.trans ?_
      exact mul_le_mul_of_nonneg_left hM' (mul_nonneg hCnonneg hhpos.le)
    have hJ := hD q hq
    calc ‖(fderiv ℝ Q (scaledRelativePath b h γ (fun r _ => B r) q (z, w₂))).comp
            (fderiv ℝ (scaledPath b h γ q) z)‖
        ≤ ‖fderiv ℝ Q (scaledRelativePath b h γ (fun r _ => B r) q (z, w₂))‖ *
            ‖fderiv ℝ (scaledPath b h γ q) z‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (hQ.C 1 * h * (9 * Mfun q)) * D := by
          exact mul_le_mul hA' hJ (norm_nonneg _)
            (mul_nonneg (mul_nonneg hCnonneg hhpos.le)
              (mul_nonneg (by norm_num) (hMnonneg q)))
      _ = Cc * Mfun q := by dsimp [Cc]; ring
  have hGint : ∀ r ∈ Set.Icc (0 : ℝ) h,
      IntervalIntegrable (fun q : ℝ => G q z) volume (0 : ℝ) r := by
    intro r hr
    have h' : ContinuousOn (fun q : ℝ => G q z) (Set.uIcc (0 : ℝ) r) := by
      rw [Set.uIcc_of_le hr.1]
      exact hGcont.mono (fun q hq => ⟨hq.1, le_trans hq.2 hr.2⟩)
    exact h'.intervalIntegrable
  have hGnormInt : ∀ r ∈ Set.Icc (0 : ℝ) h,
      IntervalIntegrable (fun q : ℝ => ‖G q z‖) volume (0 : ℝ) r := by
    intro r hr
    have h' : ContinuousOn (fun q : ℝ => ‖G q z‖) (Set.uIcc (0 : ℝ) r) := by
      have hsub : Set.Icc (0 : ℝ) r ⊆ Set.Icc (0 : ℝ) h :=
        fun q hq => ⟨hq.1, le_trans hq.2 hr.2⟩
      rw [Set.uIcc_of_le hr.1]
      exact (hGcont.mono hsub).norm
    exact h'.intervalIntegrable
  have hMint : ∀ r ∈ Set.Icc (0 : ℝ) h,
      IntervalIntegrable Mfun volume (0 : ℝ) r := by
    intro r hr
    have h' : ContinuousOn Mfun (Set.uIcc (0 : ℝ) r) := by
      rw [Set.uIcc_of_le hr.1]
      exact hMcont.mono (fun q hq => ⟨hq.1, le_trans hq.2 hr.2⟩)
    exact h'.intervalIntegrable
  have hIint_bound : ∀ r ∈ Set.Icc (0 : ℝ) h,
      ‖∫ q in (0 : ℝ)..r, G q z‖ ≤ Cc * ∫ q in (0 : ℝ)..h, Mfun q := by
    intro r hr
    have hInt1 := intervalIntegral.norm_integral_le_integral_norm
      (μ := volume) (f := fun q : ℝ => G q z) hr.1
    have hmono : ∫ q in (0 : ℝ)..r, ‖G q z‖ ≤ ∫ q in (0 : ℝ)..r, Cc * Mfun q :=
      intervalIntegral.integral_mono_on hr.1 (hGnormInt r hr)
        ((hMint r hr).const_mul Cc) (fun q hq => hGbound q ⟨hq.1, le_trans hq.2 hr.2⟩)
    have hmono2 : ∫ q in (0 : ℝ)..r, Cc * Mfun q ≤
        ∫ q in (0 : ℝ)..h, Cc * Mfun q :=
      intervalIntegral.integral_mono_interval (le_refl (0 : ℝ)) hr.1 hr.2
        (Filter.Eventually.of_forall fun q => mul_nonneg hCc0 (hMnonneg q))
        ((hMint h ⟨hhpos.le, le_rfl⟩).const_mul Cc)
    have hconst : ∫ q in (0 : ℝ)..h, Cc * Mfun q =
        Cc * ∫ q in (0 : ℝ)..h, Mfun q :=
      intervalIntegral.integral_const_mul Cc Mfun
    calc ‖∫ q in (0 : ℝ)..r, G q z‖
        ≤ ∫ q in (0 : ℝ)..r, ‖G q z‖ := hInt1
      _ ≤ ∫ q in (0 : ℝ)..r, Cc * Mfun q := hmono
      _ ≤ ∫ q in (0 : ℝ)..h, Cc * Mfun q := hmono2
      _ = Cc * ∫ q in (0 : ℝ)..h, Mfun q := hconst
  let H : ℝ := predictionHAt row N lval Φ s
    (unscalePhase b h z) (unscalePhase b h w₂)
  have hH_eq : H = (h / (N : ℝ)) * ∫ q in (0 : ℝ)..h, Mfun q := by
    dsimp only [H, predictionHAt, Mfun, predictionMAt]
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have htarget_eq : Cc * (N : ℝ)⁻¹ * ∫ q in (0 : ℝ)..h, Mfun q =
      9 * hQ.C 1 * D * H := by
    rw [hH_eq]
    dsimp [Cc]
    field_simp [hhpos.ne', hNpos.ne']
  -- The position component: `h⁻¹` times the primitive of the velocity increment.
  let Hvel : ℝ → (Phase →L[ℝ] Pos) := fun r => (N : ℝ)⁻¹ • ∫ q in (0 : ℝ)..r, G q z
  have hHvelcont : ContinuousOn Hvel (Set.Icc (0 : ℝ) h) := by
    have hprim : ContinuousOn (fun r : ℝ => ∫ q in (0 : ℝ)..r, G q z) (Set.Icc (0 : ℝ) h) :=
      continuousOn_intervalIntegral_primitive hhpos.le hGcont
    have hsm := hprim.const_smul ((N : ℝ)⁻¹)
    convert hsm using 1
  have hHvelbound : ∀ r ∈ Set.Icc (0 : ℝ) h,
      ‖Hvel r‖ ≤ Cc * (N : ℝ)⁻¹ * ∫ q in (0 : ℝ)..h, Mfun q := by
    intro r hr
    dsimp [Hvel]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hNpos)]
    have hInt := hIint_bound r hr
    calc (N : ℝ)⁻¹ * ‖∫ q in (0 : ℝ)..r, G q z‖
        ≤ (N : ℝ)⁻¹ * (Cc * ∫ q in (0 : ℝ)..h, Mfun q) :=
          mul_le_mul_of_nonneg_left hInt (inv_nonneg.mpr hNpos.le)
      _ = Cc * (N : ℝ)⁻¹ * ∫ q in (0 : ℝ)..h, Mfun q := by ring
  have hHint : IntervalIntegrable Hvel volume (0 : ℝ) u := by
    have h' : ContinuousOn Hvel (Set.uIcc (0 : ℝ) u) := by
      rw [Set.uIcc_of_le hu.1]
      exact hHvelcont.mono (fun q hq => ⟨hq.1, le_trans hq.2 hu.2⟩)
    exact h'.intervalIntegrable
  have hpos_bound : ‖(h⁻¹ : ℝ) • ∫ r in (0 : ℝ)..u, Hvel r‖ ≤
      (u / h) * (9 * hQ.C 1 * D * H) := by
    have hnorm := intervalIntegral.norm_integral_le_integral_norm
      (μ := volume) (f := Hvel) hu.1
    have hHvelnormInt : IntervalIntegrable (fun r : ℝ => ‖Hvel r‖) volume (0 : ℝ) u := by
      have h' : ContinuousOn (fun r : ℝ => ‖Hvel r‖) (Set.uIcc (0 : ℝ) u) := by
        have hsub : Set.Icc (0 : ℝ) u ⊆ Set.Icc (0 : ℝ) h :=
          fun q hq => ⟨hq.1, le_trans hq.2 hu.2⟩
        rw [Set.uIcc_of_le hu.1]
        exact (hHvelcont.mono hsub).norm
      exact h'.intervalIntegrable
    have hmono : ∫ r in (0 : ℝ)..u, ‖Hvel r‖ ≤
        ∫ _r in (0 : ℝ)..u, (Cc * (N : ℝ)⁻¹ * ∫ q in (0 : ℝ)..h, Mfun q) := by
      refine intervalIntegral.integral_mono_on hu.1 hHvelnormInt intervalIntegrable_const ?_
      intro r hr
      exact hHvelbound r ⟨hr.1, le_trans hr.2 hu.2⟩
    have hconst : ∫ _r in (0 : ℝ)..u, (Cc * (N : ℝ)⁻¹ * ∫ q in (0 : ℝ)..h, Mfun q)
        = u * (Cc * (N : ℝ)⁻¹ * ∫ q in (0 : ℝ)..h, Mfun q) := by
      rw [intervalIntegral.integral_const]
      simp
    have h1 : ‖∫ r in (0 : ℝ)..u, Hvel r‖ ≤
        u * (Cc * (N : ℝ)⁻¹ * ∫ q in (0 : ℝ)..h, Mfun q) :=
      hnorm.trans (hmono.trans_eq hconst)
    have hV0 : 0 ≤ Cc * (N : ℝ)⁻¹ * ∫ q in (0 : ℝ)..h, Mfun q := by
      have hInt_nn : 0 ≤ ∫ q in (0 : ℝ)..h, Mfun q :=
        intervalIntegral.integral_nonneg hhpos.le (fun q _ => hMnonneg q)
      exact mul_nonneg (mul_nonneg hCc0 (inv_nonneg.mpr hNpos.le)) hInt_nn
    calc ‖(h⁻¹ : ℝ) • ∫ r in (0 : ℝ)..u, Hvel r‖
        ≤ h⁻¹ * (u * (Cc * (N : ℝ)⁻¹ * ∫ q in (0 : ℝ)..h, Mfun q)) := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hhpos)]
          exact mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hhpos.le)
      _ = (u / h) * (Cc * (N : ℝ)⁻¹ * ∫ q in (0 : ℝ)..h, Mfun q) := by
          field_simp [hhpos.ne']
      _ = (u / h) * (9 * hQ.C 1 * D * H) := by rw [htarget_eq]
  have hFDS_eq : (ContinuousLinearMap.fst ℝ Pos Pos).comp
      (fderivScaledSummandUpdate (α := α) (χ := χ) (row := row) (N := N)
        (lval := lval) (b := b) (h := h) (γ := γ) (B := B) (w₂ := w₂) u z) =
      (h⁻¹ : ℝ) • ∫ r in (0 : ℝ)..u, Hvel r := by
    unfold fderivScaledSummandUpdate
    dsimp [Q, G, Hvel]
    ext w <;> simp
  rw [hFDS_eq]
  simpa [b, h] using hpos_bound

end RieszChaos.ProofsB.S5Uniform
