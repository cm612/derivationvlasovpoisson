module

public import RieszChaos.ProofsB.S4.S4Velocity

/-!
# Global bounds for the velocity summand iterates

Uniform-in-`w` bounds for the iterated derivatives of
`scaledVelocitySummand`, obtained from the global `Q̃` and `M^l` bounds
(`S4Aux`) and the parameter-integral formula (`S4Integral`).  These crude
bounds are used in `S4Step` to justify differentiating the position integral;
the sharp `eq:links` bound at `w₀` is supplied by `S4Velocity`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff

namespace RieszChaos

theorem scaledVelocitySummand_global
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow} {lval : ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {j : ℕ} (hj : 1 ≤ j)
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) < 1)
    {N : ℕ} (hN : 1 ≤ N)
    (hlval : lval = signB row N ∨ lval = signBPrime row N)
    (hlh : lval ≤ signH row N)
    {γ₁ γ₂ : ℝ → Phase → Phase}
    (hQ : PredictionScaledForceDerivInput α χ row N lval j)
    (h₁ : ScaledPathDerivInput (signBPrime row N) (signH row N) lval γ₁ j)
    (h₂ : ScaledPathDerivInput (signBPrime row N) (signH row N) lval γ₂ j)
    {s u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) (signH row N))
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
    ∃ BV : ℕ → ℝ,
      (∀ i, i ≤ j → ∀ r ∈ Set.Icc (0 : ℝ) u, ∀ w : Phase × Phase,
        ‖iteratedFDeriv ℝ i
          (fun w' : Phase × Phase =>
            scaledVelocitySummand α χ row N lval (signBPrime row N) (signH row N)
              γ₁ γ₂ r w') w‖ ≤ BV i) ∧
      (∀ i, i ≤ j →
        IntegrableOn (fun _ : ℝ => BV i) (Set.Ioc (0 : ℝ) u)) := by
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
  have hule : u ≤ h := hu.2
  -- global bounds for the velocity iterates and formula for the position integral
  let G : (Phase × Phase) → ℝ → Pos :=
    fun w r => (N : ℝ)⁻¹ • scaledPredictionQ α χ row N lval b h
      (scaledRelativePath b h γ₁ γ₂ r w)
  have hGcd : ∀ r ∈ Set.Icc (0 : ℝ) u, ContDiff ℝ (j : WithTop ℕ∞)
      (fun w : Phase × Phase => G w r) := by
    intro r hr
    have hr' : r ∈ Set.Icc (0 : ℝ) h := ⟨hr.1, le_trans hr.2 hule⟩
    have hrel : ContDiff ℝ (j : WithTop ℕ∞) (scaledRelativePath b h γ₁ γ₂ r) :=
      contDiff_scaledRelativePath h₁ h₂ hr'
    have hq : ContDiff ℝ (j : WithTop ℕ∞)
        (fun w : Phase × Phase =>
          scaledPredictionQ α χ row N lval b h (scaledRelativePath b h γ₁ γ₂ r w)) :=
      hQsmooth.comp hrel
    exact ContDiff.const_smul (c := (N : ℝ)⁻¹) hq
  have hGmeas : ∀ i, i ≤ j → ∀ w : Phase × Phase,
      ContinuousOn (fun r : ℝ =>
        iteratedFDeriv ℝ i (fun w' : Phase × Phase => G w' r) w)
        (Set.Icc (0 : ℝ) u) := by
    intro i hij w
    have hmle : (i : WithTop ℕ∞) ≤ (j : WithTop ℕ∞) := by exact_mod_cast hij
    have hcontF : ContinuousOn (fun r : ℝ =>
        iteratedFDeriv ℝ i
          (fun w' : Phase × Phase =>
            scaledPredictionQ α χ row N lval (signBPrime row N) (signH row N)
              (scaledRelativePath (signBPrime row N) (signH row N) γ₁ γ₂ r w')) w)
        (Set.Icc (0 : ℝ) u) :=
      (hQmeas i hij w).mono (fun r hr => ⟨hr.1, le_trans hr.2 hule⟩)
    have hcontSMul : ContinuousOn (fun r : ℝ =>
        (N : ℝ)⁻¹ • iteratedFDeriv ℝ i
          (fun w' : Phase × Phase =>
            scaledPredictionQ α χ row N lval (signBPrime row N) (signH row N)
              (scaledRelativePath (signBPrime row N) (signH row N) γ₁ γ₂ r w')) w)
        (Set.Icc (0 : ℝ) u) := hcontF.const_smul ((N : ℝ)⁻¹)
    refine hcontSMul.congr ?_
    intro r hr
    have hr' : r ∈ Set.Icc (0 : ℝ) h := ⟨hr.1, le_trans hr.2 hule⟩
    have hrel : ContDiff ℝ (j : WithTop ℕ∞) (scaledRelativePath b h γ₁ γ₂ r) :=
      contDiff_scaledRelativePath h₁ h₂ hr'
    have hq : ContDiff ℝ (j : WithTop ℕ∞)
        (fun w : Phase × Phase =>
          scaledPredictionQ α χ row N lval b h (scaledRelativePath b h γ₁ γ₂ r w)) :=
      hQsmooth.comp hrel
    have hCDi : ContDiffAt ℝ (i : WithTop ℕ∞)
        (fun w' : Phase × Phase =>
          scaledPredictionQ α χ row N lval b h (scaledRelativePath b h γ₁ γ₂ r w')) w :=
      (hq.of_le hmle).contDiffAt
    exact iteratedFDeriv_const_smul_apply' hCDi
  -- global constants for the derivatives of G
  obtain ⟨Cq, hCq0, hCq⟩ :=
    scaledPredictionQ_norm_le_global (α := α) (χ := χ) hα hχ row hd hN hlpos hlh hbpos hhpos
  let D : ℕ → ℝ := fun m => h₁.D m + h₂.D m
  let S : ℕ → ℝ := fun i =>
    ∑ part : OrderedFinpartition i,
      hQ.C part.length * ∏ m : Fin part.length, D (part.partSize m)
  have hSnonneg : ∀ i, 0 ≤ S i := by
    intro i
    refine Finset.sum_nonneg ?_
    intro part _
    refine mul_nonneg (hQ.C_nonneg _) ?_
    refine Finset.prod_nonneg ?_
    intro m _
    exact add_nonneg (h₁.D_nonneg (part.partSize m)) (h₂.D_nonneg (part.partSize m))
  have hlink_eq : predictionLinkConstant hQ h₁ h₂ = S j := rfl
  let Mbar : ℝ := 1 + max 1 (lval ^ (-(3 - (row.d : ℝ))))
  let Bglobal : ℕ → ℝ := fun i =>
    if i = 0 then (N : ℝ)⁻¹ * Cq
    else (N : ℝ)⁻¹ * S i * h * Mbar * c ^ (i - 1)
  have hBglobal_nonneg : ∀ i, 0 ≤ Bglobal i := by
    intro i
    unfold Bglobal
    split_ifs with hi0
    · positivity
    · refine mul_nonneg ?_ (pow_nonneg hcnonneg _)
      have hNinv : 0 ≤ (N : ℝ)⁻¹ := by positivity
      have hMbar0 : 0 ≤ Mbar := by positivity
      have := hSnonneg i
      positivity
  have hBglobal : ∀ i, i ≤ j → ∀ r ∈ Set.Icc (0 : ℝ) u, ∀ w : Phase × Phase,
      ‖iteratedFDeriv ℝ i (fun w' : Phase × Phase => G w' r) w‖ ≤ Bglobal i := by
    intro i hij r hr w
    have hr' : r ∈ Set.Icc (0 : ℝ) h := ⟨hr.1, le_trans hr.2 hule⟩
    by_cases hi0 : i = 0
    · subst hi0
      simp only [Bglobal, if_pos rfl]
      rw [norm_iteratedFDeriv_zero]
      change ‖(N : ℝ)⁻¹ •
          scaledPredictionQ α χ row N lval b h (scaledRelativePath b h γ₁ γ₂ r w)‖ ≤
        (N : ℝ)⁻¹ * Cq
      rw [norm_smul, norm_inv]
      have hNnorm : ‖(N : ℝ)‖ = (N : ℝ) := by
        rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg N)]
      rw [hNnorm]
      have hq := hCq (scaledRelativePath b h γ₁ γ₂ r w)
      gcongr
    · have hi1 : 1 ≤ i := Nat.one_le_iff_ne_zero.mpr hi0
      simp only [Bglobal, if_neg hi0]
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
          scaledPredictionQ α χ row N lval (signBPrime row N) (signH row N) q) :=
        hQsmooth.of_le hmle
      have hcomp := scaledRelative_comp_deriv_bound (j := i) hi1 hQi h₁i h₂i hQsm_i hr' w
      have hcomp' : ‖iteratedFDeriv ℝ i
          (fun w' : Phase × Phase =>
            scaledPredictionQ α χ row N lval b h
              (scaledRelativePath b h γ₁ γ₂ r w')) w‖ ≤
          S i * (h * predictionMScaled row N lval b h
            (scaledRelativePath b h γ₁ γ₂ r w)) * c ^ (i - 1) := by
        have hS : predictionLinkConstant hQi h₁i h₂i = S i := rfl
        rw [← hS]
        simpa [b, h, c] using hcomp
      have hrel : ContDiff ℝ (j : WithTop ℕ∞) (scaledRelativePath b h γ₁ γ₂ r) :=
        contDiff_scaledRelativePath h₁ h₂ hr'
      have hq : ContDiff ℝ (j : WithTop ℕ∞)
          (fun w : Phase × Phase =>
            scaledPredictionQ α χ row N lval b h (scaledRelativePath b h γ₁ γ₂ r w)) :=
        hQsmooth.comp hrel
      have hCDi : ContDiffAt ℝ (i : WithTop ℕ∞)
          (fun w' : Phase × Phase =>
            scaledPredictionQ α χ row N lval b h
              (scaledRelativePath b h γ₁ γ₂ r w')) w :=
        (hq.of_le hmle).contDiffAt
      have hGs : (fun w' : Phase × Phase => G w' r) =
          (fun w' : Phase × Phase =>
            (N : ℝ)⁻¹ •
              scaledPredictionQ α χ row N lval b h
                (scaledRelativePath b h γ₁ γ₂ r w')) := rfl
      rw [hGs, iteratedFDeriv_const_smul_apply' hCDi]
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
          S i * (h * Mbar) * c ^ (i - 1) := by
        calc ‖iteratedFDeriv ℝ i
              (fun w' : Phase × Phase =>
                scaledPredictionQ α χ row N lval b h
                  (scaledRelativePath b h γ₁ γ₂ r w')) w‖
            ≤ S i * (h * predictionMScaled row N lval b h
                (scaledRelativePath b h γ₁ γ₂ r w)) * c ^ (i - 1) := hcomp'
          _ ≤ S i * (h * Mbar) * c ^ (i - 1) := by
            gcongr
            exact hSnonneg i
      calc (N : ℝ)⁻¹ * ‖iteratedFDeriv ℝ i
              (fun w' : Phase × Phase =>
                scaledPredictionQ α χ row N lval b h
                  (scaledRelativePath b h γ₁ γ₂ r w')) w‖
          ≤ (N : ℝ)⁻¹ * (S i * (h * Mbar) * c ^ (i - 1)) := by gcongr
        _ = (N : ℝ)⁻¹ * S i * h * Mbar * c ^ (i - 1) := by ring
  have hBint : ∀ i, i ≤ j → IntegrableOn (fun _ : ℝ => Bglobal i) (Set.Ioc (0 : ℝ) u) := by
    intro i _
    exact integrableOn_const (C := Bglobal i) (s := Set.Ioc (0 : ℝ) u)
  -- formula for V_r w = ∫_0^r G w q dq
  have hV_integral : ∀ r ∈ Set.Icc (0 : ℝ) u, ∀ w : Phase × Phase,
      scaledVelocitySummand α χ row N lval (signBPrime row N) (signH row N)
        γ₁ γ₂ r w = ∫ q in (0 : ℝ)..r, G w q := by
    intro r hr w
    unfold scaledVelocitySummand
    rw [← intervalIntegral.integral_smul]
  -- global bound for the derivatives of V_r
  let BV : ℕ → ℝ := fun i => h * Bglobal i
  have hVglobal : ∀ i, i ≤ j → ∀ r ∈ Set.Icc (0 : ℝ) u, ∀ w : Phase × Phase,
      ‖iteratedFDeriv ℝ i
        (fun w' : Phase × Phase =>
          scaledVelocitySummand α χ row N lval (signBPrime row N) (signH row N)
            γ₁ γ₂ r w') w‖ ≤ BV i := by
    intro i hij r hr w
    have hr0 : 0 ≤ r := hr.1
    have hselfun : (fun w' : Phase × Phase =>
        scaledVelocitySummand α χ row N lval (signBPrime row N) (signH row N)
          γ₁ γ₂ r w') = fun w' => ∫ q in (0 : ℝ)..r, G w' q := by
      funext w'
      exact hV_integral r hr w'
    have hmle : (i : WithTop ℕ∞) ≤ (j : WithTop ℕ∞) := by exact_mod_cast hij
    have hcont_i : ∀ q ∈ Set.Icc (0 : ℝ) r, ContDiff ℝ (i : WithTop ℕ∞)
        (fun w : Phase × Phase => G w q) :=
      fun q hq => (hGcd q ⟨hq.1, le_trans hq.2 hr.2⟩).of_le hmle
    have hmeas_i : ∀ k, k ≤ i → ∀ w : Phase × Phase,
        ContinuousOn (fun q : ℝ =>
          iteratedFDeriv ℝ k (fun w' : Phase × Phase => G w' q) w)
          (Set.Icc (0 : ℝ) r) :=
      fun k hk w =>
        (hGmeas k (le_trans hk hij) w).mono (fun q hq => ⟨hq.1, le_trans hq.2 hr.2⟩)
    have hB_i : ∀ k, k ≤ i → ∀ q ∈ Set.Icc (0 : ℝ) r, ∀ w : Phase × Phase,
        ‖iteratedFDeriv ℝ k (fun w' : Phase × Phase => G w' q) w‖ ≤ Bglobal k :=
      fun k hk q hq w =>
        hBglobal k (le_trans hk hij) q ⟨hq.1, le_trans hq.2 hr.2⟩ w
    have hBint_i : ∀ k, k ≤ i →
        IntegrableOn (fun _ : ℝ => Bglobal k) (Set.Ioc (0 : ℝ) r) := by
      intro k _
      exact integrableOn_const (C := Bglobal k) (s := Set.Ioc (0 : ℝ) r)
    have hformula_i := iteratedFDeriv_intervalIntegral_eq_integral (x₀ := w) (j := i)
      hr0 hcont_i hmeas_i hB_i hBint_i
    rw [hselfun, hformula_i]
    have hnorm_int : ‖∫ q in Set.Ioc (0 : ℝ) r,
          iteratedFDeriv ℝ i (fun w' : Phase × Phase => G w' q) w‖ ≤
        ∫ q in Set.Ioc (0 : ℝ) r, Bglobal i := by
      refine norm_integral_le_of_norm_le (hBint_i i le_rfl) ?_
      refine ae_restrict_of_forall_mem measurableSet_Ioc ?_
      intro q hq
      exact hBglobal i hij q ⟨le_of_lt hq.1, le_trans hq.2 hr.2⟩ w
    refine hnorm_int.trans ?_
    have hconst : ∫ q in Set.Ioc (0 : ℝ) r, Bglobal i = (r : ℝ) * Bglobal i := by
      rw [setIntegral_const, Measure.real_def, Real.volume_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hr0)]
      simp [smul_eq_mul, sub_eq_add_neg]
    rw [hconst]
    have hBnn := hBglobal_nonneg i
    have hrle : r ≤ h := le_trans hr.2 hule
    show r * Bglobal i ≤ h * Bglobal i
    exact mul_le_mul_of_nonneg_right hrle hBnn
  refine ⟨BV, hVglobal, ?_⟩
  intro i _
  exact integrableOn_const (C := BV i) (s := Set.Ioc (0 : ℝ) u)

end RieszChaos
