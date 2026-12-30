module

public import RieszChaos.ProofsB.S5.Limit.S5LimitDetBound
public import RieszChaos.ProofsB.S5.Base.S5BaseUpdate
public import RieszChaos.ProofsB.S4.S4S1First
public import RieszChaos.ProofsB.S5.Regularity.S5CharacteristicRegularity
public import RieszChaos.ProofsB.S5.FiniteStep.S5FiniteStepDeriv

public import RieszChaos.ProofsB.S5.FiniteStep.S5FiniteStepGeom01

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

namespace RieszChaos
/-- Global Lipschitz bound for `scaledPredictionQ` in the phase variable. -/
lemma norm_scaledPredictionQ_sub_le_global
    {α : ℝ} {χ : ℝ → ℝ} {row : ScalesRow} {N : ℕ} {lval : ℝ}
    (hχ : SmoothCutoff χ) (_hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1)
    (hN : 1 ≤ N) (hl : 0 < lval) (hlh : lval ≤ signH row N)
    (hQ : PredictionScaledForceDerivInput α χ row N lval 1) (p q : Phase) :
    ‖scaledPredictionQ α χ row N lval (signBPrime row N) (signH row N) p -
        scaledPredictionQ α χ row N lval (signBPrime row N) (signH row N) q‖ ≤
      (hQ.C 1 * signH row N * predMbar row N lval) * ‖p - q‖ := by
  let F : Phase → Pos := fun x =>
    scaledPredictionQ α χ row N lval (signBPrime row N) (signH row N) x
  have hFcd : ContDiff ℝ (⊤ : ℕ∞) F :=
    contDiff_scaledPredictionQ hχ row hN hl (signBPrime row N) (signH row N)
  have hFdiff : ∀ x : Phase, DifferentiableAt ℝ F x :=
    fun x => hFcd.differentiable (by simp) x
  have hbound : ∀ x : Phase,
      ‖fderiv ℝ F x‖ ≤ hQ.C 1 * signH row N * predMbar row N lval :=
    fun x => norm_fderiv_scaledPredictionQ_global_le hχ hd hN hl hlh hQ x
  have hmain := Convex.norm_image_sub_le_of_norm_fderiv_le
    (f := F) (C := hQ.C 1 * signH row N * predMbar row N lval)
    (s := Set.univ) (fun x _ => hFdiff x) (fun x _ => hbound x)
    convex_univ (mem_univ p) (mem_univ q)
  simpa [F, norm_sub_rev] using hmain

/-- Upper bound for the scaled velocity summand difference between two path
families with the same constant background. -/
lemma norm_scaledVelocitySummand_diff_sameBg_le
    {α : ℝ} {χ : ℝ → ℝ} {row : ScalesRow} {N : ℕ} {lval : ℝ}
    {γ₁ γ₂ : ℝ → Phase → Phase} {B : ℝ → Phase} {w₀ : Phase × Phase}
    {u δ : ℝ}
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
    (hδ : ∀ r ∈ Set.Icc (0 : ℝ) (signH row N),
      ‖scaledPath (signBPrime row N) (signH row N) γ₁ r w₀.1 -
        scaledPath (signBPrime row N) (signH row N) γ₂ r w₀.1‖ ≤ δ) :
    ‖scaledVelocitySummand α χ row N lval (signBPrime row N) (signH row N)
        γ₁ (fun r _ => B r) u w₀ -
      scaledVelocitySummand α χ row N lval (signBPrime row N) (signH row N)
        γ₂ (fun r _ => B r) u w₀‖ ≤
      (N : ℝ)⁻¹ * signH row N * (hQ.C 1 * signH row N * predMbar row N lval) * δ := by
  let b : ℝ := signBPrime row N
  let h : ℝ := signH row N
  have hbpos : 0 < b := signBPrime_pos' row hN
  have hhpos : 0 < h := signH_pos'' row hN
  have hδ0 : 0 ≤ δ := le_trans (norm_nonneg _) (hδ 0 ⟨le_rfl, hhpos.le⟩)
  have hCnonneg : 0 ≤ hQ.C 1 * h * predMbar row N lval := by
    have hC := hQ.C_nonneg 1
    have hM := predMbar_nonneg (N := N) row hl
    positivity
  have hcoef_nonneg : 0 ≤ hQ.C 1 * h * predMbar row N lval * δ :=
    mul_nonneg hCnonneg hδ0
  let F : Phase → Pos := fun p =>
    scaledPredictionQ α χ row N lval b h p
  let rel₁ : ℝ → Phase := fun r =>
    scaledRelativePath b h γ₁ (fun r _ => B r) r w₀
  let rel₂ : ℝ → Phase := fun r =>
    scaledRelativePath b h γ₂ (fun r _ => B r) r w₀
  have hFcont : Continuous F := by
    have hFcd : ContDiff ℝ (⊤ : ℕ∞) F :=
      contDiff_scaledPredictionQ hχ row hN hl b h
    exact hFcd.continuous
  have hF1cont : ContinuousOn (fun r : ℝ => F (rel₁ r)) (Set.Icc (0 : ℝ) h) :=
    hFcont.comp_continuousOn hcont₁
  have hF2cont : ContinuousOn (fun r : ℝ => F (rel₂ r)) (Set.Icc (0 : ℝ) h) :=
    hFcont.comp_continuousOn hcont₂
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
  have hrel_eq : ∀ r : ℝ, rel₁ r - rel₂ r =
      scaledPath b h γ₁ r w₀.1 - scaledPath b h γ₂ r w₀.1 := by
    intro r
    simp [rel₁, rel₂, scaledRelativePath]
  have hpoint : ∀ r ∈ Set.Icc (0 : ℝ) h,
      ‖F (rel₁ r) - F (rel₂ r)‖ ≤
        hQ.C 1 * h * predMbar row N lval * δ := by
    intro r hr
    have hlip := norm_scaledPredictionQ_sub_le_global (α := α) (χ := χ)
      (row := row) (N := N) (lval := lval) hχ hrow hd hN hl hlh hQ (rel₁ r) (rel₂ r)
    have hd_norm : ‖rel₁ r - rel₂ r‖ ≤ δ := by
      rw [hrel_eq r]
      exact hδ r ⟨hr.1, hr.2⟩
    calc ‖F (rel₁ r) - F (rel₂ r)‖
        ≤ (hQ.C 1 * h * predMbar row N lval) * ‖rel₁ r - rel₂ r‖ := hlip
      _ ≤ (hQ.C 1 * h * predMbar row N lval) * δ := by gcongr
  have hcontDiff : ContinuousOn (fun r : ℝ => F (rel₁ r) - F (rel₂ r))
      (Set.Icc (0 : ℝ) h) := hF1cont.sub hF2cont
  have hInt : IntervalIntegrable (fun r : ℝ => F (rel₁ r) - F (rel₂ r))
      volume (0 : ℝ) u := hF1int.sub hF2int
  have hnormInt : IntervalIntegrable (fun r : ℝ => ‖F (rel₁ r) - F (rel₂ r)‖)
      volume (0 : ℝ) u := hInt.norm
  have hInt_le : ∫ r in (0 : ℝ)..u, ‖F (rel₁ r) - F (rel₂ r)‖ ≤
      ∫ _r in (0 : ℝ)..u, (hQ.C 1 * h * predMbar row N lval * δ) := by
    refine intervalIntegral.integral_mono_on hu.1 hnormInt intervalIntegrable_const ?_
    intro r hr
    exact hpoint r ⟨hr.1, le_trans hr.2 hu.2⟩
  have hInt_const : ∫ _r in (0 : ℝ)..u,
      (hQ.C 1 * h * predMbar row N lval * δ) =
      u * (hQ.C 1 * h * predMbar row N lval * δ) := by
    rw [intervalIntegral.integral_const]
    simp
  have hnorm_le : ‖∫ r in (0 : ℝ)..u, (F (rel₁ r) - F (rel₂ r))‖ ≤
      u * (hQ.C 1 * h * predMbar row N lval * δ) := by
    calc ‖∫ r in (0 : ℝ)..u, (F (rel₁ r) - F (rel₂ r))‖
        ≤ ∫ r in (0 : ℝ)..u, ‖F (rel₁ r) - F (rel₂ r)‖ :=
          intervalIntegral.norm_integral_le_integral_norm (μ := volume) hu.1
      _ ≤ ∫ _r in (0 : ℝ)..u, (hQ.C 1 * h * predMbar row N lval * δ) := hInt_le
      _ = u * (hQ.C 1 * h * predMbar row N lval * δ) := hInt_const
  have hdiff_eq : scaledVelocitySummand α χ row N lval b h
        γ₁ (fun r _ => B r) u w₀ -
      scaledVelocitySummand α χ row N lval b h γ₂ (fun r _ => B r) u w₀ =
      (N : ℝ)⁻¹ • ∫ r in (0 : ℝ)..u, (F (rel₁ r) - F (rel₂ r)) := by
    simp only [scaledVelocitySummand, F, rel₁, rel₂, b, h]
    rw [← smul_sub, ← intervalIntegral.integral_sub hF1int hF2int]
  rw [hdiff_eq]
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hN)
  have hu_le : u * (hQ.C 1 * h * predMbar row N lval * δ) ≤
      h * (hQ.C 1 * h * predMbar row N lval * δ) :=
    mul_le_mul_of_nonneg_right hu.2 hcoef_nonneg
  calc ‖(N : ℝ)⁻¹ • ∫ r in (0 : ℝ)..u, (F (rel₁ r) - F (rel₂ r))‖
      ≤ (N : ℝ)⁻¹ * ‖∫ r in (0 : ℝ)..u, (F (rel₁ r) - F (rel₂ r))‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hNpos)]
    _ ≤ (N : ℝ)⁻¹ * (u * (hQ.C 1 * h * predMbar row N lval * δ)) := by
        gcongr
    _ ≤ (N : ℝ)⁻¹ * (h * (hQ.C 1 * h * predMbar row N lval * δ)) := by
        exact mul_le_mul_of_nonneg_left hu_le (inv_nonneg.mpr hNpos.le)
    _ = (N : ℝ)⁻¹ * h * (hQ.C 1 * h * predMbar row N lval) * δ := by ring

/-- Full scaled summand update difference for two path families with the same
constant background. -/
lemma norm_scaledSummandUpdate_diff_sameBg_le
    {α : ℝ} {χ : ℝ → ℝ} {row : ScalesRow} {N : ℕ} {lval : ℝ}
    {γ₁ γ₂ : ℝ → Phase → Phase} {B : ℝ → Phase} {w₀ : Phase × Phase}
    {u δ : ℝ}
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
    (hδ : ∀ r ∈ Set.Icc (0 : ℝ) (signH row N),
      ‖scaledPath (signBPrime row N) (signH row N) γ₁ r w₀.1 -
        scaledPath (signBPrime row N) (signH row N) γ₂ r w₀.1‖ ≤ δ) :
    ‖scaledSummandUpdate α χ row N lval (signBPrime row N) (signH row N)
        γ₁ (fun r _ => B r) u w₀ -
      scaledSummandUpdate α χ row N lval (signBPrime row N) (signH row N)
        γ₂ (fun r _ => B r) u w₀‖ ≤
      (N : ℝ)⁻¹ * signH row N * (hQ.C 1 * signH row N * predMbar row N lval) * δ := by
  let b : ℝ := signBPrime row N
  let h : ℝ := signH row N
  have hbpos : 0 < b := signBPrime_pos' row hN
  have hhpos : 0 < h := signH_pos'' row hN
  have hδ0 : 0 ≤ δ := le_trans (norm_nonneg _) (hδ 0 ⟨le_rfl, hhpos.le⟩)
  let V : ℝ := (N : ℝ)⁻¹ * h * (hQ.C 1 * h * predMbar row N lval) * δ
  have hVnonneg : 0 ≤ V := by
    have hC := hQ.C_nonneg 1
    have hM := predMbar_nonneg (N := N) row hl
    dsimp [V]
    positivity
  have hvel_bound : ∀ r ∈ Set.Icc (0 : ℝ) h,
      ‖scaledVelocitySummand α χ row N lval b h γ₁ (fun r _ => B r) r w₀ -
        scaledVelocitySummand α χ row N lval b h γ₂ (fun r _ => B r) r w₀‖ ≤ V := by
    intro r hr
    exact norm_scaledVelocitySummand_diff_sameBg_le hχ hrow hd hN hl hlh hQ
      (u := r) ⟨hr.1, hr.2⟩ hcont₁ hcont₂ hδ
  have hvel₁_cont : ContinuousOn (fun r : ℝ =>
      scaledVelocitySummand α χ row N lval b h γ₁ (fun r _ => B r) r w₀)
      (Set.Icc (0 : ℝ) h) :=
    continuousOn_scaledVelocitySummand hχ hN hbpos hhpos hcont₁
  have hvel₂_cont : ContinuousOn (fun r : ℝ =>
      scaledVelocitySummand α χ row N lval b h γ₂ (fun r _ => B r) r w₀)
      (Set.Icc (0 : ℝ) h) :=
    continuousOn_scaledVelocitySummand hχ hN hbpos hhpos hcont₂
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
  have hnormInt : IntervalIntegrable (fun r : ℝ =>
      ‖scaledVelocitySummand α χ row N lval b h γ₁ (fun r _ => B r) r w₀ -
        scaledVelocitySummand α χ row N lval b h γ₂ (fun r _ => B r) r w₀‖)
      volume (0 : ℝ) u := hvelDiff_int.norm
  have hInt_le : ∫ r in (0 : ℝ)..u,
        ‖scaledVelocitySummand α χ row N lval b h γ₁ (fun r _ => B r) r w₀ -
          scaledVelocitySummand α χ row N lval b h γ₂ (fun r _ => B r) r w₀‖ ≤
      ∫ _r in (0 : ℝ)..u, V := by
    refine intervalIntegral.integral_mono_on hu.1 hnormInt intervalIntegrable_const ?_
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
