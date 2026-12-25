module

public import RieszChaos.ProofsB.S5.S5DerivAux
public import RieszChaos.ProofsB.S4.S4Integral
public import RieszChaos.ProofsB.S4.S4VelocityGlobal
public import RieszChaos.ProofsB.S5.Base.S5PersistenceCore

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

namespace RieszChaos

/-- The integrand `G` for the velocity summand. -/
noncomputable def velocitySummandIntegrand
    (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow) (N : ℕ) (lval b h : ℝ)
    (γ₁ γ₂ : ℝ → Phase → Phase) (w : Phase × Phase) (r : ℝ) : Pos :=
  ((N : ℝ)⁻¹) • scaledPredictionQ α χ row N lval b h
    (scaledRelativePath b h γ₁ γ₂ r w)

set_option linter.unusedVariables false in
/-- The global derivative bounds for the integrand `G` from the S4 layer. -/
lemma velocitySummandIntegrand_bounds
    {α : ℝ} {χ : ℝ → ℝ} {row : ScalesRow} {N : ℕ} {lval : ℝ}
    {j : ℕ} (hj : 1 ≤ j)
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) < 1) (hN : 1 ≤ N)
    (hlval : lval = signB row N ∨ lval = signBPrime row N)
    (hlh : lval ≤ signH row N)
    {γ₁ γ₂ : ℝ → Phase → Phase}
    (hQ : PredictionScaledForceDerivInput α χ row N lval j)
    (h₁ : ScaledPathDerivInput (signBPrime row N) (signH row N) lval γ₁ j)
    (h₂ : ScaledPathDerivInput (signBPrime row N) (signH row N) lval γ₂ j)
    (hQsmooth : ContDiff ℝ (j : ℕ∞)
      (fun q : Phase =>
        scaledPredictionQ α χ row N lval (signBPrime row N) (signH row N) q))
    (hQmeas : ∀ i, i ≤ j → ∀ w : Phase × Phase,
      ContinuousOn (fun r : ℝ =>
        iteratedFDeriv ℝ i
          (fun w' : Phase × Phase =>
            scaledPredictionQ α χ row N lval (signBPrime row N) (signH row N)
              (scaledRelativePath (signBPrime row N) (signH row N) γ₁ γ₂ r w')) w)
        (Set.Icc (0 : ℝ) (signH row N))) :
    ∃ B : ℕ → ℝ,
      (∀ i, 0 ≤ B i) ∧
      (∀ i, i ≤ j → ∀ r ∈ Set.Icc (0 : ℝ) (signH row N), ∀ w : Phase × Phase,
        ‖iteratedFDeriv ℝ i
          (fun w' : Phase × Phase =>
            velocitySummandIntegrand α χ row N lval (signBPrime row N) (signH row N)
              γ₁ γ₂ w' r) w‖ ≤ B i) ∧
      (∀ i, i ≤ j → IntegrableOn (fun _ : ℝ => B i)
        (Set.Ioc (0 : ℝ) (signH row N))) := by
  let b : ℝ := signBPrime row N
  let h : ℝ := signH row N
  let c : ℝ := b / lval
  have hbpos : 0 < b := signBPrime_pos' row hN
  have hhpos : 0 < h := signH_pos' row hN
  have hlpos : 0 < lval := by
    rcases hlval with hv | hv <;> rw [hv]
    · exact signB_pos' row hN
    · exact signBPrime_pos' row hN
  have hcnonneg : 0 ≤ c := div_nonneg hbpos.le hlpos.le
  let D : ℕ → ℝ := fun m => h₁.D m + h₂.D m
  let Sconst : ℕ → ℝ := fun i =>
    ∑ part : OrderedFinpartition i,
      hQ.C part.length * ∏ m : Fin part.length, D (part.partSize m)
  have hSnonneg : ∀ i, 0 ≤ Sconst i := by
    intro i
    refine Finset.sum_nonneg ?_
    intro part _
    refine mul_nonneg (hQ.C_nonneg _) ?_
    refine Finset.prod_nonneg ?_
    intro m _
    exact add_nonneg (h₁.D_nonneg (part.partSize m)) (h₂.D_nonneg (part.partSize m))
  let Mbar : ℝ := 1 + max 1 (lval ^ (-(3 - (row.d : ℝ))))
  have hMbar0 : 0 ≤ Mbar := by
    dsimp [Mbar]
    positivity
  obtain ⟨Cq, hCq0, hCq⟩ :=
    scaledPredictionQ_norm_le_global (α := α) (χ := χ) hα hχ row hd hN hlpos hlh hbpos hhpos
  let B : ℕ → ℝ := fun i =>
    if i = 0 then (N : ℝ)⁻¹ * Cq
    else (N : ℝ)⁻¹ * Sconst i * h * Mbar * c ^ (i - 1)
  have hBnonneg : ∀ i, 0 ≤ B i := by
    intro i
    dsimp [B]
    split_ifs with hi0
    · positivity
    · have hNin : 0 ≤ (N : ℝ)⁻¹ := by positivity
      have hSi := hSnonneg i
      positivity
  refine ⟨B, hBnonneg, ?_, ?_⟩
  · intro i hij r hr w
    have hr' : r ∈ Set.Icc (0 : ℝ) h := hr
    by_cases hi0 : i = 0
    · subst hi0
      simp only [B, ↓reduceIte]
      have hGfun : (fun w' : Phase × Phase =>
          velocitySummandIntegrand α χ row N lval (signBPrime row N) (signH row N)
            γ₁ γ₂ w' r) =
          fun w' : Phase × Phase => (N : ℝ)⁻¹ •
            scaledPredictionQ α χ row N lval b h
              (scaledRelativePath b h γ₁ γ₂ r w') := rfl
      rw [hGfun, norm_iteratedFDeriv_zero]
      change ‖(N : ℝ)⁻¹ • scaledPredictionQ α χ row N lval b h
          (scaledRelativePath b h γ₁ γ₂ r w)‖ ≤ (N : ℝ)⁻¹ * Cq
      rw [norm_smul, norm_inv]
      have hNnorm : ‖(N : ℝ)‖ = (N : ℝ) := by
        rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg N)]
      rw [hNnorm]
      have hq := hCq (scaledRelativePath b h γ₁ γ₂ r w)
      gcongr
    · have hi1 : 1 ≤ i := Nat.one_le_iff_ne_zero.mpr hi0
      dsimp [B]
      rw [ite_eq_right hi0]
      have hmle : (i : WithTop ℕ∞) ≤ (j : WithTop ℕ∞) := by exact_mod_cast hij
      let hQi : PredictionScaledForceDerivInput α χ row N lval i :=
        { C := hQ.C
          C_nonneg := hQ.C_nonneg
          deriv := fun k hk1 hki => hQ.deriv k hk1 (le_trans hki hij) }
      let h₁i : ScaledPathDerivInput b h lval γ₁ i :=
        { D := h₁.D
          D_nonneg := h₁.D_nonneg
          contDiff := fun r hr => (h₁.contDiff r hr).of_le (by exact_mod_cast hij)
          deriv := fun r hr m hm1 hmi => h₁.deriv r hr m hm1 (le_trans hmi hij) }
      let h₂i : ScaledPathDerivInput b h lval γ₂ i :=
        { D := h₂.D
          D_nonneg := h₂.D_nonneg
          contDiff := fun r hr => (h₂.contDiff r hr).of_le (by exact_mod_cast hij)
          deriv := fun r hr m hm1 hmi => h₂.deriv r hr m hm1 (le_trans hmi hij) }
      have hQsm_i : ContDiff ℝ (i : ℕ∞) (fun q : Phase =>
          scaledPredictionQ α χ row N lval b h q) :=
        hQsmooth.of_le hmle
      have hcomp := scaledRelative_comp_deriv_bound (j := i) hi1 hQi h₁i h₂i hQsm_i hr' w
      have hcomp' : ‖iteratedFDeriv ℝ i
          (fun w' : Phase × Phase =>
            scaledPredictionQ α χ row N lval b h
              (scaledRelativePath b h γ₁ γ₂ r w')) w‖ ≤
          Sconst i * (h * predictionMScaled row N lval b h
            (scaledRelativePath b h γ₁ γ₂ r w)) * c ^ (i - 1) := by
        have hS : predictionLinkConstant hQi h₁i h₂i = Sconst i := rfl
        rw [← hS]
        simpa [b, h, c] using hcomp
      have hrel : ContDiff ℝ (j : WithTop ℕ∞) (scaledRelativePath b h γ₁ γ₂ r) :=
        contDiff_scaledRelativePath h₁ h₂ hr'
      have hq : ContDiff ℝ (j : WithTop ℕ∞)
          (fun w : Phase × Phase =>
            scaledPredictionQ α χ row N lval b h
              (scaledRelativePath b h γ₁ γ₂ r w)) :=
        hQsmooth.comp hrel
      have hCDi : ContDiffAt ℝ (i : WithTop ℕ∞)
          (fun w' : Phase × Phase =>
            scaledPredictionQ α χ row N lval b h
              (scaledRelativePath b h γ₁ γ₂ r w')) w :=
        (hq.of_le hmle).contDiffAt
      have hGfun : (fun w' : Phase × Phase =>
          velocitySummandIntegrand α χ row N lval (signBPrime row N) (signH row N)
            γ₁ γ₂ w' r) =
          fun w' : Phase × Phase => (N : ℝ)⁻¹ •
            scaledPredictionQ α χ row N lval b h
              (scaledRelativePath b h γ₁ γ₂ r w') := rfl
      rw [hGfun, iteratedFDeriv_const_smul_apply' hCDi]
      rw [norm_smul, norm_inv]
      have hNnorm : ‖(N : ℝ)‖ = (N : ℝ) := by
        rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg N)]
      rw [hNnorm]
      have hMle : predictionMScaled row N lval b h
          (scaledRelativePath b h γ₁ γ₂ r w) ≤ Mbar :=
        predictionMScaled_le_Mbar row hd hN hlpos hlh b h _
      have hstep : ‖iteratedFDeriv ℝ i
          (fun w' : Phase × Phase =>
            scaledPredictionQ α χ row N lval b h
              (scaledRelativePath b h γ₁ γ₂ r w')) w‖ ≤
          Sconst i * (h * Mbar) * c ^ (i - 1) := by
        calc ‖iteratedFDeriv ℝ i
              (fun w' : Phase × Phase =>
                scaledPredictionQ α χ row N lval b h
                  (scaledRelativePath b h γ₁ γ₂ r w')) w‖
            ≤ Sconst i * (h * predictionMScaled row N lval b h
                (scaledRelativePath b h γ₁ γ₂ r w)) * c ^ (i - 1) := hcomp'
          _ ≤ Sconst i * (h * Mbar) * c ^ (i - 1) := by
            gcongr
            exact hSnonneg i
      calc (N : ℝ)⁻¹ * ‖iteratedFDeriv ℝ i
              (fun w' : Phase × Phase =>
                scaledPredictionQ α χ row N lval b h
                  (scaledRelativePath b h γ₁ γ₂ r w')) w‖
          ≤ (N : ℝ)⁻¹ * (Sconst i * (h * Mbar) * c ^ (i - 1)) := by gcongr
        _ = (N : ℝ)⁻¹ * Sconst i * h * Mbar * c ^ (i - 1) := by ring
  · intro i _
    exact integrableOn_const (C := B i) (s := Set.Ioc (0 : ℝ) h)

/-- Smoothness in `w` of the scaled velocity summand at a fixed time `u`. -/
lemma contDiff_scaledVelocitySummand
    {α : ℝ} {χ : ℝ → ℝ} {row : ScalesRow} {N : ℕ} {lval : ℝ}
    {j : ℕ} (hj : 1 ≤ j)
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) < 1) (hN : 1 ≤ N)
    (hlval : lval = signB row N ∨ lval = signBPrime row N)
    (hlh : lval ≤ signH row N)
    {γ₁ γ₂ : ℝ → Phase → Phase}
    (hQ : PredictionScaledForceDerivInput α χ row N lval j)
    (h₁ : ScaledPathDerivInput (signBPrime row N) (signH row N) lval γ₁ j)
    (h₂ : ScaledPathDerivInput (signBPrime row N) (signH row N) lval γ₂ j)
    (hQsmooth : ContDiff ℝ (j : ℕ∞)
      (fun q : Phase =>
        scaledPredictionQ α χ row N lval (signBPrime row N) (signH row N) q))
    (hQmeas : ∀ i, i ≤ j → ∀ w : Phase × Phase,
      ContinuousOn (fun r : ℝ =>
        iteratedFDeriv ℝ i
          (fun w' : Phase × Phase =>
            scaledPredictionQ α χ row N lval (signBPrime row N) (signH row N)
              (scaledRelativePath (signBPrime row N) (signH row N) γ₁ γ₂ r w')) w)
        (Set.Icc (0 : ℝ) (signH row N)))
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) (signH row N)) :
    ContDiff ℝ (j : ℕ∞)
      (fun w : Phase × Phase =>
        scaledVelocitySummand α χ row N lval (signBPrime row N) (signH row N)
          γ₁ γ₂ u w) := by
  let b : ℝ := signBPrime row N
  let h : ℝ := signH row N
  obtain ⟨B, _, hB, hBint⟩ :=
    velocitySummandIntegrand_bounds hj hα hχ hrow hd hN hlval hlh hQ h₁ h₂ hQsmooth hQmeas
  have hu0 : 0 ≤ u := hu.1
  have hrew : (fun w : Phase × Phase =>
      scaledVelocitySummand α χ row N lval (signBPrime row N) (signH row N)
        γ₁ γ₂ u w) =
      fun w : Phase × Phase => ∫ r in (0 : ℝ)..u,
        velocitySummandIntegrand α χ row N lval (signBPrime row N) (signH row N)
          γ₁ γ₂ w r := by
    funext w
    unfold scaledVelocitySummand velocitySummandIntegrand
    rw [← intervalIntegral.integral_smul]
  rw [hrew]
  refine contDiff_intervalIntegral (B := fun i _ => B i) (j := j) hu0 ?_ ?_ ?_ ?_
  · intro r hr
    have hr' : r ∈ Set.Icc (0 : ℝ) h := ⟨hr.1, le_trans hr.2 hu.2⟩
    have hrel : ContDiff ℝ (j : WithTop ℕ∞) (scaledRelativePath b h γ₁ γ₂ r) :=
      contDiff_scaledRelativePath h₁ h₂ hr'
    have hq : ContDiff ℝ (j : WithTop ℕ∞)
        (fun w : Phase × Phase =>
          scaledPredictionQ α χ row N lval b h
            (scaledRelativePath b h γ₁ γ₂ r w)) :=
      hQsmooth.comp hrel
    exact ContDiff.const_smul (c := (N : ℝ)⁻¹) hq
  · intro i hij w
    have hmle : (i : WithTop ℕ∞) ≤ (j : WithTop ℕ∞) := by exact_mod_cast hij
    have hcontF : ContinuousOn (fun r : ℝ =>
        iteratedFDeriv ℝ i
          (fun w' : Phase × Phase =>
            scaledPredictionQ α χ row N lval b h
              (scaledRelativePath b h γ₁ γ₂ r w')) w)
        (Set.Icc (0 : ℝ) u) :=
      (hQmeas i hij w).mono (fun r hr => ⟨hr.1, le_trans hr.2 hu.2⟩)
    have hcontSMul : ContinuousOn (fun r : ℝ =>
        (N : ℝ)⁻¹ • iteratedFDeriv ℝ i
          (fun w' : Phase × Phase =>
            scaledPredictionQ α χ row N lval b h
              (scaledRelativePath b h γ₁ γ₂ r w')) w)
        (Set.Icc (0 : ℝ) u) := hcontF.const_smul ((N : ℝ)⁻¹)
    refine hcontSMul.congr ?_
    intro r hr
    have hr' : r ∈ Set.Icc (0 : ℝ) h := ⟨hr.1, le_trans hr.2 hu.2⟩
    have hrel : ContDiff ℝ (j : WithTop ℕ∞) (scaledRelativePath b h γ₁ γ₂ r) :=
      contDiff_scaledRelativePath h₁ h₂ hr'
    have hq : ContDiff ℝ (j : WithTop ℕ∞)
        (fun w : Phase × Phase =>
          scaledPredictionQ α χ row N lval b h
            (scaledRelativePath b h γ₁ γ₂ r w)) :=
      hQsmooth.comp hrel
    have hCDi : ContDiffAt ℝ (i : WithTop ℕ∞)
        (fun w' : Phase × Phase =>
          scaledPredictionQ α χ row N lval b h
            (scaledRelativePath b h γ₁ γ₂ r w')) w :=
      (hq.of_le hmle).contDiffAt
    exact iteratedFDeriv_const_smul_apply' hCDi
  · intro i hij r hr w
    exact hB i hij r ⟨hr.1, le_trans hr.2 hu.2⟩ w
  · intro i hij
    exact (hBint i hij).mono_set (Set.Ioc_subset_Ioc_right hu.2)

/-- Continuity in `r` of the `i`-th derivative of the scaled velocity summand
in `w`, for `i ≤ j`, by the parameter-integral formula. -/
lemma continuousOn_iteratedFDeriv_scaledVelocitySummand
    {α : ℝ} {χ : ℝ → ℝ} {row : ScalesRow} {N : ℕ} {lval : ℝ}
    {j : ℕ} (hj : 1 ≤ j)
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) < 1) (hN : 1 ≤ N)
    (hlval : lval = signB row N ∨ lval = signBPrime row N)
    (hlh : lval ≤ signH row N)
    {γ₁ γ₂ : ℝ → Phase → Phase}
    (hQ : PredictionScaledForceDerivInput α χ row N lval j)
    (h₁ : ScaledPathDerivInput (signBPrime row N) (signH row N) lval γ₁ j)
    (h₂ : ScaledPathDerivInput (signBPrime row N) (signH row N) lval γ₂ j)
    (hQsmooth : ContDiff ℝ (j : ℕ∞)
      (fun q : Phase =>
        scaledPredictionQ α χ row N lval (signBPrime row N) (signH row N) q))
    (hQmeas : ∀ i, i ≤ j → ∀ w : Phase × Phase,
      ContinuousOn (fun r : ℝ =>
        iteratedFDeriv ℝ i
          (fun w' : Phase × Phase =>
            scaledPredictionQ α χ row N lval (signBPrime row N) (signH row N)
              (scaledRelativePath (signBPrime row N) (signH row N) γ₁ γ₂ r w')) w)
        (Set.Icc (0 : ℝ) (signH row N)))
    {i : ℕ} (hij : i ≤ j) (w : Phase × Phase) :
    ContinuousOn (fun r : ℝ =>
      iteratedFDeriv ℝ i
        (fun w' : Phase × Phase =>
          scaledVelocitySummand α χ row N lval (signBPrime row N) (signH row N)
            γ₁ γ₂ r w') w)
      (Set.Icc (0 : ℝ) (signH row N)) := by
  let b : ℝ := signBPrime row N
  let h : ℝ := signH row N
  have hhpos : 0 < h := signH_pos' row hN
  obtain ⟨B, _, hB, hBint⟩ :=
    velocitySummandIntegrand_bounds hj hα hχ hrow hd hN hlval hlh hQ h₁ h₂ hQsmooth hQmeas
  let G : (Phase × Phase) → ℝ → Pos := fun w' r =>
    velocitySummandIntegrand α χ row N lval (signBPrime row N) (signH row N)
      γ₁ γ₂ w' r
  have hV_eq_int : ∀ r ∈ Set.Icc (0 : ℝ) h, ∀ w : Phase × Phase,
      scaledVelocitySummand α χ row N lval (signBPrime row N) (signH row N)
        γ₁ γ₂ r w = ∫ q in (0 : ℝ)..r, G w q := by
    intro r _ w
    unfold scaledVelocitySummand
    rw [← intervalIntegral.integral_smul]
    rfl
  have hGmeas : ∀ k, k ≤ j → ∀ w : Phase × Phase,
      ContinuousOn (fun r : ℝ =>
        iteratedFDeriv ℝ k (fun w' : Phase × Phase => G w' r) w)
        (Set.Icc (0 : ℝ) h) := by
    intro k hk w
    have hmle : (k : WithTop ℕ∞) ≤ (j : WithTop ℕ∞) := by exact_mod_cast hk
    have hcontF : ContinuousOn (fun r : ℝ =>
        iteratedFDeriv ℝ k
          (fun w' : Phase × Phase =>
            scaledPredictionQ α χ row N lval b h
              (scaledRelativePath b h γ₁ γ₂ r w')) w)
        (Set.Icc (0 : ℝ) h) := hQmeas k hk w
    have hcontSMul : ContinuousOn (fun r : ℝ =>
        (N : ℝ)⁻¹ • iteratedFDeriv ℝ k
          (fun w' : Phase × Phase =>
            scaledPredictionQ α χ row N lval b h
              (scaledRelativePath b h γ₁ γ₂ r w')) w)
        (Set.Icc (0 : ℝ) h) := hcontF.const_smul ((N : ℝ)⁻¹)
    refine hcontSMul.congr ?_
    intro r hr
    have hrel : ContDiff ℝ (j : WithTop ℕ∞) (scaledRelativePath b h γ₁ γ₂ r) :=
      contDiff_scaledRelativePath h₁ h₂ hr
    have hq : ContDiff ℝ (j : WithTop ℕ∞)
        (fun w' : Phase × Phase =>
          scaledPredictionQ α χ row N lval b h
            (scaledRelativePath b h γ₁ γ₂ r w')) :=
      hQsmooth.comp hrel
    have hCDi : ContDiffAt ℝ (k : WithTop ℕ∞)
        (fun w' : Phase × Phase =>
          scaledPredictionQ α χ row N lval b h
            (scaledRelativePath b h γ₁ γ₂ r w')) w :=
      (hq.of_le hmle).contDiffAt
    exact iteratedFDeriv_const_smul_apply' hCDi
  let E_i := ContinuousMultilinearMap ℝ (fun _ : Fin i => Phase × Phase) Pos
  let φ : ℝ → E_i := fun q =>
    iteratedFDeriv ℝ i (fun w' : Phase × Phase => G w' q) w
  have hφcont : ContinuousOn φ (Set.Icc (0 : ℝ) h) := hGmeas i hij w
  have hφint : IntegrableOn φ (Set.uIcc (0 : ℝ) h) volume := by
    rw [Set.uIcc_of_le hhpos.le]
    exact hφcont.integrableOn_Icc
  have hprim : ContinuousOn (fun r : ℝ => ∫ q in (0 : ℝ)..r, φ q)
      (Set.uIcc (0 : ℝ) h) :=
    intervalIntegral.continuousOn_primitive_interval hφint
  rw [Set.uIcc_of_le hhpos.le] at hprim
  refine hprim.congr ?_
  intro r hr
  have hrew : (fun w' : Phase × Phase =>
      scaledVelocitySummand α χ row N lval (signBPrime row N) (signH row N)
        γ₁ γ₂ r w') =
      fun w' : Phase × Phase => ∫ q in (0 : ℝ)..r, G w' q := by
    funext w'
    exact hV_eq_int r hr w'
  have hmle : (i : WithTop ℕ∞) ≤ (j : WithTop ℕ∞) := by exact_mod_cast hij
  have hcontG : ∀ q ∈ Set.Icc (0 : ℝ) r, ContDiff ℝ (i : WithTop ℕ∞)
      (fun w' : Phase × Phase => G w' q) := by
    intro q hq
    have hq' : q ∈ Set.Icc (0 : ℝ) h := ⟨hq.1, le_trans hq.2 hr.2⟩
    have hrel : ContDiff ℝ (i : WithTop ℕ∞) (scaledRelativePath b h γ₁ γ₂ q) :=
      (contDiff_scaledRelativePath h₁ h₂ hq').of_le hmle
    have hQs : ContDiff ℝ (i : WithTop ℕ∞)
        (fun q : Phase => scaledPredictionQ α χ row N lval b h q) :=
      hQsmooth.of_le hmle
    have hqcd : ContDiff ℝ (i : WithTop ℕ∞)
        (fun w' : Phase × Phase =>
          scaledPredictionQ α χ row N lval b h
            (scaledRelativePath b h γ₁ γ₂ q w')) :=
      hQs.comp hrel
    exact ContDiff.const_smul (c := (N : ℝ)⁻¹) hqcd
  have hformula := iteratedFDeriv_intervalIntegral_eq_integral
    (x₀ := w) (j := i) hr.1 hcontG
    (fun k hk w' => (hGmeas k (le_trans hk hij) w').mono
      (fun q hq => ⟨hq.1, le_trans hq.2 hr.2⟩))
    (fun k hk q hq w' => hB k (le_trans hk hij) q ⟨hq.1, le_trans hq.2 hr.2⟩ w')
    (fun k hk => (hBint k (le_trans hk hij)).mono_set (Set.Ioc_subset_Ioc_right hr.2))
  calc
    iteratedFDeriv ℝ i (fun w' : Phase × Phase =>
        scaledVelocitySummand α χ row N lval (signBPrime row N) (signH row N)
          γ₁ γ₂ r w') w
      = iteratedFDeriv ℝ i (fun w' : Phase × Phase =>
          ∫ q in (0 : ℝ)..r, G w' q) w := by rw [hrew]
    _ = ∫ q in Set.Ioc (0 : ℝ) r,
          iteratedFDeriv ℝ i (fun w' : Phase × Phase => G w' q) w := hformula
    _ = ∫ q in (0 : ℝ)..r, φ q := by
        rw [intervalIntegral.intervalIntegral_eq_integral_uIoc, Set.uIoc_of_le hr.1]
        simp [hr.1, φ]

end RieszChaos
