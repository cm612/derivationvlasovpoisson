module

public import RieszChaos.ProofsB.S5.Local.S5LocalDiffBase

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

namespace RieszChaos

set_option maxHeartbeats 400000 in
/-- Local order-one summand difference bound with a variable majorant `M`.
The two path families share the same constant background, so the background
cancels from the relative path difference. -/
lemma norm_scaledVelocitySummand_diff_sameBg_le_local
    {α : ℝ} {χ : ℝ → ℝ} {row : ScalesRow} {N : ℕ} {lval : ℝ}
    {γ₁ γ₂ : ℝ → Phase → Phase} {B : ℝ → Phase} {w₀ : Phase × Phase}
    {u δ : ℝ} {M : ℝ → ℝ}
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1)
    (hN : 1 ≤ N) (hl : 0 < lval) (hlh : lval ≤ signH row N)
    (hQ : PredictionScaledForceDerivInput α χ row N lval 1)
    (hu : u ∈ Set.Icc (0 : ℝ) (signH row N))
    (hcont₁ : ContinuousOn (fun r : ℝ =>
      scaledRelativePath (signBPrime row N) (signH row N) γ₁ (fun r _ => B r) r w₀)
      (Set.Icc (0 : ℝ) (signH row N)))
    (hcont₂ : ContinuousOn (fun r : ℝ =>
      scaledRelativePath (signBPrime row N) (signH row N) γ₂ (fun r _ => B r) r w₀)
      (Set.Icc (0 : ℝ) (signH row N)))
    (hMseg : ∀ r ∈ Set.Icc (0 : ℝ) (signH row N),
      ∀ x ∈ segment ℝ
        (scaledRelativePath (signBPrime row N) (signH row N) γ₁ (fun r _ => B r) r w₀)
        (scaledRelativePath (signBPrime row N) (signH row N) γ₂ (fun r _ => B r) r w₀),
        predictionMScaled row N lval (signBPrime row N) (signH row N) x ≤ M r)
    (hMint : IntervalIntegrable M volume (0 : ℝ) (signH row N))
    (hMnonneg : ∀ r ∈ Set.Icc (0 : ℝ) (signH row N), 0 ≤ M r)
    (hδ : ∀ r ∈ Set.Icc (0 : ℝ) (signH row N),
      ‖scaledPath (signBPrime row N) (signH row N) γ₁ r w₀.1 -
        scaledPath (signBPrime row N) (signH row N) γ₂ r w₀.1‖ ≤ δ) :
    ‖scaledVelocitySummand α χ row N lval (signBPrime row N) (signH row N)
        γ₁ (fun r _ => B r) u w₀ -
      scaledVelocitySummand α χ row N lval (signBPrime row N) (signH row N)
        γ₂ (fun r _ => B r) u w₀‖ ≤
      (N : ℝ)⁻¹ * hQ.C 1 * signH row N * δ *
        (∫ r in (0 : ℝ)..(signH row N), M r) := by
  let b : ℝ := signBPrime row N
  let h : ℝ := signH row N
  have hbpos : 0 < b := signBPrime_pos' row hN
  have hhpos : 0 < h := signH_pos'' row hN
  have hδ0 : 0 ≤ δ := le_trans (norm_nonneg _) (hδ 0 ⟨le_rfl, hhpos.le⟩)
  have hC1 : 0 ≤ hQ.C 1 := hQ.C_nonneg 1
  have hMnn : ∀ r ∈ Set.Icc (0 : ℝ) h, 0 ≤ M r := hMnonneg
  let F : Phase → Pos := fun p =>
    scaledPredictionQ α χ row N lval b h p
  let rel₁ : ℝ → Phase := fun r =>
    scaledRelativePath b h γ₁ (fun r _ => B r) r w₀
  let rel₂ : ℝ → Phase := fun r =>
    scaledRelativePath b h γ₂ (fun r _ => B r) r w₀
  have hrel₁ : ContinuousOn rel₁ (Set.Icc (0 : ℝ) h) := hcont₁
  have hrel₂ : ContinuousOn rel₂ (Set.Icc (0 : ℝ) h) := hcont₂
  have hFcont : Continuous F := by
    have hFcd : ContDiff ℝ (⊤ : ℕ∞) F :=
      contDiff_scaledPredictionQ hχ row hN hl b h
    exact hFcd.continuous
  have hF1cont : ContinuousOn (fun r : ℝ => F (rel₁ r)) (Set.Icc (0 : ℝ) h) :=
    hFcont.comp_continuousOn hrel₁
  have hF2cont : ContinuousOn (fun r : ℝ => F (rel₂ r)) (Set.Icc (0 : ℝ) h) :=
    hFcont.comp_continuousOn hrel₂
  have hdiff_cont : ContinuousOn (fun r : ℝ => F (rel₁ r) - F (rel₂ r))
      (Set.Icc (0 : ℝ) h) := hF1cont.sub hF2cont
  have hrel_eq : ∀ r : ℝ, rel₁ r - rel₂ r =
      scaledPath b h γ₁ r w₀.1 - scaledPath b h γ₂ r w₀.1 := by
    intro r
    simp [rel₁, rel₂, scaledRelativePath]
  have hpoint : ∀ r ∈ Set.Icc (0 : ℝ) h,
      ‖F (rel₁ r) - F (rel₂ r)‖ ≤ hQ.C 1 * h * M r * δ := by
    intro r hr
    have hlip := norm_scaledPredictionQ_sub_le_of_majorant
      (α := α) (χ := χ) (row := row) (N := N) (lval := lval)
      hχ hN hl hQ (p := rel₁ r) (q := rel₂ r) (M := M r) (hMseg r hr)
    have hdnorm : ‖rel₁ r - rel₂ r‖ ≤ δ := by
      rw [hrel_eq r]
      exact hδ r hr
    have hcoef : 0 ≤ hQ.C 1 * h * M r := by
      have := hMnn r hr
      positivity
    exact hlip.trans (mul_le_mul_of_nonneg_left hdnorm hcoef)
  have hInt_diff : IntervalIntegrable (fun r : ℝ => F (rel₁ r) - F (rel₂ r))
      volume (0 : ℝ) u := by
    refine (hdiff_cont.mono ?_).intervalIntegrable
    rw [Set.uIcc_of_le hu.1]
    intro r hr
    exact ⟨hr.1, le_trans hr.2 hu.2⟩
  have hMint_u : IntervalIntegrable M volume (0 : ℝ) u := by
    refine hMint.mono_set ?_
    rw [Set.uIcc_of_le hu.1, Set.uIcc_of_le hhpos.le]
    intro x hx
    exact ⟨hx.1, le_trans hx.2 hu.2⟩
  have hBoundInt_u : IntervalIntegrable (fun r : ℝ => hQ.C 1 * h * M r * δ)
      volume (0 : ℝ) u := by
    have h := hMint_u.mul_const (hQ.C 1 * h * δ)
    refine h.congr ?_
    intro r _hr
    ring
  have hInt_le : ∫ r in (0 : ℝ)..u, ‖F (rel₁ r) - F (rel₂ r)‖ ≤
      ∫ r in (0 : ℝ)..u, (hQ.C 1 * h * M r * δ) := by
    refine intervalIntegral.integral_mono_on hu.1 (hInt_diff.norm) hBoundInt_u ?_
    intro r hr
    exact hpoint r ⟨hr.1, le_trans hr.2 hu.2⟩
  have hInt_const : ∫ r in (0 : ℝ)..u, (hQ.C 1 * h * M r * δ) =
      (hQ.C 1 * h * δ) * ∫ r in (0 : ℝ)..u, M r := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext r
    ring
  have hInt_mono : ∫ r in (0 : ℝ)..u, M r ≤ ∫ r in (0 : ℝ)..(signH row N), M r := by
    refine intervalIntegral.integral_mono_interval (le_refl (0 : ℝ)) hu.1 hu.2 ?_ hMint
    refine (ae_restrict_mem measurableSet_Ioc).mono fun r hr => ?_
    exact hMnn r ⟨hr.1.le, hr.2⟩
  have hcoef0 : 0 ≤ hQ.C 1 * h * δ := by positivity
  have hnorm_le : ‖∫ r in (0 : ℝ)..u, (F (rel₁ r) - F (rel₂ r))‖ ≤
      hQ.C 1 * h * δ * (∫ r in (0 : ℝ)..(signH row N), M r) := by
    calc ‖∫ r in (0 : ℝ)..u, (F (rel₁ r) - F (rel₂ r))‖
        ≤ ∫ r in (0 : ℝ)..u, ‖F (rel₁ r) - F (rel₂ r)‖ :=
          intervalIntegral.norm_integral_le_integral_norm (μ := volume) hu.1
      _ ≤ ∫ r in (0 : ℝ)..u, (hQ.C 1 * h * M r * δ) := hInt_le
      _ = (hQ.C 1 * h * δ) * ∫ r in (0 : ℝ)..u, M r := hInt_const
      _ ≤ (hQ.C 1 * h * δ) * ∫ r in (0 : ℝ)..(signH row N), M r :=
          mul_le_mul_of_nonneg_left hInt_mono hcoef0
  have hF1int : IntervalIntegrable (fun r : ℝ => F (rel₁ r)) volume (0 : ℝ) u := by
    refine (hF1cont.mono ?_).intervalIntegrable
    rw [Set.uIcc_of_le hu.1]
    intro r hr
    exact ⟨hr.1, le_trans hr.2 hu.2⟩
  have hF2int : IntervalIntegrable (fun r : ℝ => F (rel₂ r)) volume (0 : ℝ) u := by
    refine (hF2cont.mono ?_).intervalIntegrable
    rw [Set.uIcc_of_le hu.1]
    intro r hr
    exact ⟨hr.1, le_trans hr.2 hu.2⟩
  have hdiff_eq : scaledVelocitySummand α χ row N lval b h
        γ₁ (fun r _ => B r) u w₀ -
      scaledVelocitySummand α χ row N lval b h
        γ₂ (fun r _ => B r) u w₀ =
      (N : ℝ)⁻¹ • ∫ r in (0 : ℝ)..u, (F (rel₁ r) - F (rel₂ r)) := by
    simp only [scaledVelocitySummand, F, rel₁, rel₂]
    rw [← smul_sub, ← intervalIntegral.integral_sub hF1int hF2int]
  rw [hdiff_eq]
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hN)
  calc ‖(N : ℝ)⁻¹ • ∫ r in (0 : ℝ)..u, (F (rel₁ r) - F (rel₂ r))‖
      = (N : ℝ)⁻¹ * ‖∫ r in (0 : ℝ)..u, (F (rel₁ r) - F (rel₂ r))‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hNpos)]
    _ ≤ (N : ℝ)⁻¹ * (hQ.C 1 * h * δ *
          ∫ r in (0 : ℝ)..(signH row N), M r) :=
        mul_le_mul_of_nonneg_left hnorm_le (inv_nonneg.mpr hNpos.le)
    _ = (N : ℝ)⁻¹ * hQ.C 1 * h * δ *
          ∫ r in (0 : ℝ)..(signH row N), M r := by ring

set_option maxHeartbeats 400000 in
/-- Full local order-one summand update difference bound. -/
lemma norm_scaledSummandUpdate_diff_sameBg_le_local
    {α : ℝ} {χ : ℝ → ℝ} {row : ScalesRow} {N : ℕ} {lval : ℝ}
    {γ₁ γ₂ : ℝ → Phase → Phase} {B : ℝ → Phase} {w₀ : Phase × Phase}
    {u δ : ℝ} {M : ℝ → ℝ}
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1)
    (hN : 1 ≤ N) (hl : 0 < lval) (hlh : lval ≤ signH row N)
    (hQ : PredictionScaledForceDerivInput α χ row N lval 1)
    (hu : u ∈ Set.Icc (0 : ℝ) (signH row N))
    (hcont₁ : ContinuousOn (fun r : ℝ =>
      scaledRelativePath (signBPrime row N) (signH row N) γ₁ (fun r _ => B r) r w₀)
      (Set.Icc (0 : ℝ) (signH row N)))
    (hcont₂ : ContinuousOn (fun r : ℝ =>
      scaledRelativePath (signBPrime row N) (signH row N) γ₂ (fun r _ => B r) r w₀)
      (Set.Icc (0 : ℝ) (signH row N)))
    (hMseg : ∀ r ∈ Set.Icc (0 : ℝ) (signH row N),
      ∀ x ∈ segment ℝ
        (scaledRelativePath (signBPrime row N) (signH row N) γ₁ (fun r _ => B r) r w₀)
        (scaledRelativePath (signBPrime row N) (signH row N) γ₂ (fun r _ => B r) r w₀),
        predictionMScaled row N lval (signBPrime row N) (signH row N) x ≤ M r)
    (hMint : IntervalIntegrable M volume (0 : ℝ) (signH row N))
    (hMnonneg : ∀ r ∈ Set.Icc (0 : ℝ) (signH row N), 0 ≤ M r)
    (hδ : ∀ r ∈ Set.Icc (0 : ℝ) (signH row N),
      ‖scaledPath (signBPrime row N) (signH row N) γ₁ r w₀.1 -
        scaledPath (signBPrime row N) (signH row N) γ₂ r w₀.1‖ ≤ δ) :
    ‖scaledSummandUpdate α χ row N lval (signBPrime row N) (signH row N)
        γ₁ (fun r _ => B r) u w₀ -
      scaledSummandUpdate α χ row N lval (signBPrime row N) (signH row N)
        γ₂ (fun r _ => B r) u w₀‖ ≤
      (N : ℝ)⁻¹ * hQ.C 1 * signH row N * δ *
        (∫ r in (0 : ℝ)..(signH row N), M r) := by
  let b : ℝ := signBPrime row N
  let h : ℝ := signH row N
  have hbpos : 0 < b := signBPrime_pos' row hN
  have hhpos : 0 < h := signH_pos'' row hN
  have hδ0 : 0 ≤ δ := le_trans (norm_nonneg _) (hδ 0 ⟨le_rfl, hhpos.le⟩)
  have hM0 : 0 ≤ ∫ r in (0 : ℝ)..(signH row N), M r := by
    have hnonneg : 0 ≤ᵐ[volume.restrict (Set.Ioc (0 : ℝ) (signH row N))] M :=
      (ae_restrict_mem measurableSet_Ioc).mono fun r hr => hMnonneg r ⟨hr.1.le, hr.2⟩
    have h1 := intervalIntegral.integral_mono_interval (c := (0 : ℝ)) (a := (0 : ℝ))
      (b := (0 : ℝ)) (d := signH row N) le_rfl le_rfl hhpos.le hnonneg hMint
    simpa using h1
  let V : ℝ := (N : ℝ)⁻¹ * hQ.C 1 * h * δ *
    (∫ r in (0 : ℝ)..(signH row N), M r)
  have hVnonneg : 0 ≤ V := by
    have hC := hQ.C_nonneg 1
    have hNinv : 0 ≤ (N : ℝ)⁻¹ := by positivity
    dsimp [V]
    positivity
  have hvel_bound : ∀ r ∈ Set.Icc (0 : ℝ) h,
      ‖scaledVelocitySummand α χ row N lval b h γ₁ (fun r _ => B r) r w₀ -
        scaledVelocitySummand α χ row N lval b h γ₂ (fun r _ => B r) r w₀‖ ≤ V := by
    intro r hr
    exact norm_scaledVelocitySummand_diff_sameBg_le_local
      (α := α) (χ := χ) (row := row) (N := N) (lval := lval)
      (γ₁ := γ₁) (γ₂ := γ₂) (B := B) (w₀ := w₀) (u := r) (δ := δ) (M := M)
      hχ hrow hd hN hl hlh hQ ⟨hr.1, hr.2⟩
      (by simpa [b, h] using hcont₁) (by simpa [b, h] using hcont₂)
      (by simpa [b, h] using hMseg) (by simpa [b, h] using hMint)
      (by simpa [b, h] using hMnonneg) (by simpa [b, h] using hδ)
  have hvel₁_cont : ContinuousOn (fun r : ℝ =>
      scaledVelocitySummand α χ row N lval b h γ₁ (fun r _ => B r) r w₀)
      (Set.Icc (0 : ℝ) h) :=
    continuousOn_scaledVelocitySummand hχ hN hbpos hhpos (by simpa [b, h] using hcont₁)
  have hvel₂_cont : ContinuousOn (fun r : ℝ =>
      scaledVelocitySummand α χ row N lval b h γ₂ (fun r _ => B r) r w₀)
      (Set.Icc (0 : ℝ) h) :=
    continuousOn_scaledVelocitySummand hχ hN hbpos hhpos (by simpa [b, h] using hcont₂)
  have hvelDiff_cont : ContinuousOn (fun r : ℝ =>
      scaledVelocitySummand α χ row N lval b h γ₁ (fun r _ => B r) r w₀ -
        scaledVelocitySummand α χ row N lval b h γ₂ (fun r _ => B r) r w₀)
      (Set.Icc (0 : ℝ) h) := hvel₁_cont.sub hvel₂_cont
  have hvel₁_int : IntervalIntegrable (fun r : ℝ =>
      scaledVelocitySummand α χ row N lval b h γ₁ (fun r _ => B r) r w₀)
      volume (0 : ℝ) u := by
    refine (hvel₁_cont.mono ?_).intervalIntegrable
    rw [Set.uIcc_of_le hu.1]
    intro r hr
    exact ⟨hr.1, le_trans hr.2 hu.2⟩
  have hvel₂_int : IntervalIntegrable (fun r : ℝ =>
      scaledVelocitySummand α χ row N lval b h γ₂ (fun r _ => B r) r w₀)
      volume (0 : ℝ) u := by
    refine (hvel₂_cont.mono ?_).intervalIntegrable
    rw [Set.uIcc_of_le hu.1]
    intro r hr
    exact ⟨hr.1, le_trans hr.2 hu.2⟩
  have hvelDiff_int : IntervalIntegrable (fun r : ℝ =>
      scaledVelocitySummand α χ row N lval b h γ₁ (fun r _ => B r) r w₀ -
        scaledVelocitySummand α χ row N lval b h γ₂ (fun r _ => B r) r w₀)
      volume (0 : ℝ) u := hvel₁_int.sub hvel₂_int
  have hInt_le : ∫ r in (0 : ℝ)..u,
        ‖scaledVelocitySummand α χ row N lval b h γ₁ (fun r _ => B r) r w₀ -
          scaledVelocitySummand α χ row N lval b h γ₂ (fun r _ => B r) r w₀‖ ≤
      ∫ _r in (0 : ℝ)..u, V := by
    refine intervalIntegral.integral_mono_on hu.1 hvelDiff_int.norm intervalIntegrable_const ?_
    intro r hr
    exact hvel_bound r ⟨hr.1, le_trans hr.2 hu.2⟩
  have hInt_const : ∫ _r in (0 : ℝ)..u, V = u * V := by
    rw [intervalIntegral.integral_const]
    simp
  have hpos_component :
      ‖(h⁻¹ : ℝ) • (((∫ r in (0 : ℝ)..u,
            scaledVelocitySummand α χ row N lval b h γ₁ (fun r _ => B r) r w₀) -
          (∫ r in (0 : ℝ)..u,
            scaledVelocitySummand α χ row N lval b h γ₂ (fun r _ => B r) r w₀)))‖ ≤ V := by
    rw [← intervalIntegral.integral_sub hvel₁_int hvel₂_int]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hhpos)]
    have h1 : ‖∫ r in (0 : ℝ)..u,
        (scaledVelocitySummand α χ row N lval b h γ₁ (fun r _ => B r) r w₀ -
          scaledVelocitySummand α χ row N lval b h γ₂ (fun r _ => B r) r w₀)‖ ≤
        u * V := by
      calc ‖∫ r in (0 : ℝ)..u,
            (scaledVelocitySummand α χ row N lval b h γ₁ (fun r _ => B r) r w₀ -
              scaledVelocitySummand α χ row N lval b h γ₂ (fun r _ => B r) r w₀)‖
          ≤ ∫ r in (0 : ℝ)..u,
              ‖scaledVelocitySummand α χ row N lval b h γ₁ (fun r _ => B r) r w₀ -
                scaledVelocitySummand α χ row N lval b h γ₂ (fun r _ => B r) r w₀‖ :=
            intervalIntegral.norm_integral_le_integral_norm (μ := volume) hu.1
        _ ≤ ∫ _r in (0 : ℝ)..u, V := hInt_le
        _ = u * V := hInt_const
    have h2 : h⁻¹ * (u * V) ≤ V := by
      have hratio : u / h ≤ 1 := (div_le_one hhpos).mpr hu.2
      have hEq : h⁻¹ * (u * V) = (u / h) * V := by field_simp [hhpos.ne']
      rw [hEq]
      nlinarith [hVnonneg, hratio]
    exact (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hhpos.le)).trans h2
  have hprod : scaledSummandUpdate α χ row N lval b h γ₁ (fun r _ => B r) u w₀ -
        scaledSummandUpdate α χ row N lval b h γ₂ (fun r _ => B r) u w₀ =
      ( (h⁻¹ : ℝ) • ((∫ r in (0 : ℝ)..u,
            scaledVelocitySummand α χ row N lval b h γ₁ (fun r _ => B r) r w₀) -
          (∫ r in (0 : ℝ)..u,
            scaledVelocitySummand α χ row N lval b h γ₂ (fun r _ => B r) r w₀)),
        scaledVelocitySummand α χ row N lval b h γ₁ (fun r _ => B r) u w₀ -
          scaledVelocitySummand α χ row N lval b h γ₂ (fun r _ => B r) u w₀ ) := by
    apply Prod.ext
    · simp only [scaledSummandUpdate, Prod.fst_sub, smul_sub]
    · simp only [scaledSummandUpdate, Prod.snd_sub]
  rw [hprod, Prod.norm_def, max_le_iff]
  exact ⟨hpos_component, hvel_bound u ⟨hu.1, hu.2⟩⟩

end RieszChaos
