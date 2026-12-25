module

public import RieszChaos.ProofsB.S4.S4Aux

/-!
# Proof of `eq:links` for the velocity component of one summand

`prediction_eq_links_velocity` is the velocity half of `eq:links`
(TeX 1426–1432): the `j`-th scaled derivative of the integrated update due
to one summand is bounded by `K_M * predictionLinkConstant * (b'/l)^{j-1} H^l`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff

namespace RieszChaos

theorem prediction_eq_links_velocity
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
    {K_M : ℝ} (hKM : 0 ≤ K_M)
    {s u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) (signH row N))
    (w₀ : Phase × Phase)
    (hMcomp : MajorantComparable row N lval (signBPrime row N) (signH row N) K_M
      Φ γ₁ γ₂ s w₀)
    (hMcont : ContinuousOn
      (fun r : ℝ => predictionMAt row N lval Φ s r
        (unscalePhase (signBPrime row N) (signH row N) w₀.1)
        (unscalePhase (signBPrime row N) (signH row N) w₀.2))
      (Set.Icc (0 : ℝ) (signH row N)))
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
    ‖iteratedFDeriv ℝ j
        (fun w : Phase × Phase =>
          scaledVelocitySummand α χ row N lval (signBPrime row N) (signH row N)
            γ₁ γ₂ u w) w₀‖ ≤
      K_M * predictionLinkConstant hQ h₁ h₂ *
        (signBPrime row N / lval) ^ (j - 1) *
        predictionHAt row N lval Φ s
          (unscalePhase (signBPrime row N) (signH row N) w₀.1)
          (unscalePhase (signBPrime row N) (signH row N) w₀.2) := by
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
  have hu0 : 0 ≤ u := hu.1
  have hule : u ≤ h := hu.2
  let rel : ℝ → Phase × Phase → Phase :=
    fun r w => scaledRelativePath b h γ₁ γ₂ r w
  let F : (Phase × Phase) → ℝ → Pos :=
    fun w r => scaledPredictionQ α χ row N lval b h (rel r w)
  let G : (Phase × Phase) → ℝ → Pos :=
    fun w r => (N : ℝ)⁻¹ • F w r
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
  -- ContDiff of the integrand in the scaled pair
  have hFcd : ∀ r ∈ Set.Icc (0 : ℝ) h, ContDiff ℝ (j : WithTop ℕ∞)
      (fun w : Phase × Phase =>
        scaledPredictionQ α χ row N lval b h (rel r w)) := by
    intro r hr
    have hrel : ContDiff ℝ (j : WithTop ℕ∞) (rel r) := by
      simpa [rel, b, h] using contDiff_scaledRelativePath h₁ h₂ hr
    exact hQsmooth.comp hrel
  have hGcd : ∀ r ∈ Set.Icc (0 : ℝ) u, ContDiff ℝ (j : WithTop ℕ∞)
      (fun w : Phase × Phase => G w r) := by
    intro r hr
    have hr' : r ∈ Set.Icc (0 : ℝ) h := ⟨hr.1, le_trans hr.2 hule⟩
    exact ContDiff.const_smul (c := (N : ℝ)⁻¹) (hFcd r hr')
  -- global bounds for the constants
  obtain ⟨Cq, hCq0, hCq⟩ := scaledPredictionQ_norm_le_global hα hχ row hd hN hlpos hlh hbpos hhpos
  let Mbar : ℝ := 1 + max 1 (lval ^ (-(3 - (row.d : ℝ))))
  let Bglobal : ℕ → ℝ := fun i =>
    if i = 0 then (N : ℝ)⁻¹ * Cq
    else (N : ℝ)⁻¹ * S i * h * Mbar * c ^ (i - 1)
  -- pointwise global bound
  have hBglobal : ∀ i, i ≤ j → ∀ r ∈ Set.Icc (0 : ℝ) u, ∀ w : Phase × Phase,
      ‖iteratedFDeriv ℝ i (fun w' : Phase × Phase => G w' r) w‖ ≤ Bglobal i := by
    intro i hij r hr w
    have hr' : r ∈ Set.Icc (0 : ℝ) h := ⟨hr.1, le_trans hr.2 hule⟩
    by_cases hi0 : i = 0
    · subst hi0
      simp only [Bglobal, if_pos rfl]
      rw [norm_iteratedFDeriv_zero]
      change ‖(N : ℝ)⁻¹ • scaledPredictionQ α χ row N lval b h (rel r w)‖ ≤
        (N : ℝ)⁻¹ * Cq
      rw [norm_smul, norm_inv]
      have hNnorm : ‖(N : ℝ)‖ = (N : ℝ) := by
        rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg N)]
      rw [hNnorm]
      have hq := hCq (rel r w)
      calc (N : ℝ)⁻¹ * ‖scaledPredictionQ α χ row N lval b h (rel r w)‖
          ≤ (N : ℝ)⁻¹ * Cq := by
            gcongr
        _ = (N : ℝ)⁻¹ * Cq := rfl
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
      have hcomp' : ‖iteratedFDeriv ℝ i (fun w' : Phase × Phase => F w' r) w‖ ≤
          S i * (h * predictionMScaled row N lval b h (rel r w)) * c ^ (i - 1) := by
        have hS : predictionLinkConstant hQi h₁i h₂i = S i := rfl
        rw [← hS]
        simpa [F, rel, b, h, c] using hcomp
      have hCDi : ContDiffAt ℝ (i : WithTop ℕ∞) (fun w' : Phase × Phase => F w' r) w :=
        (hFcd r hr').of_le hmle |>.contDiffAt
      have hGs : (fun w' : Phase × Phase => G w' r) =
          (fun w' : Phase × Phase => (N : ℝ)⁻¹ • F w' r) := rfl
      rw [hGs, iteratedFDeriv_const_smul_apply' hCDi]
      rw [norm_smul, norm_inv]
      have hNnorm : ‖(N : ℝ)‖ = (N : ℝ) := by
        rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg N)]
      rw [hNnorm]
      have hMle : predictionMScaled row N lval b h (rel r w) ≤ Mbar :=
        predictionMScaled_le_Mbar row hd hN hlpos hlh b h (rel r w)
      have hMnn : 0 ≤ predictionMScaled row N lval b h (rel r w) := by
        have := predictionM_ge_one row hN hlpos (b • (rel r w).1) (((b / h : ℝ)) • (rel r w).2)
        unfold predictionMScaled
        linarith
      have hstep : ‖iteratedFDeriv ℝ i (fun w' : Phase × Phase => F w' r) w‖ ≤
          S i * (h * Mbar) * c ^ (i - 1) := by
        calc ‖iteratedFDeriv ℝ i (fun w' : Phase × Phase => F w' r) w‖
            ≤ S i * (h * predictionMScaled row N lval b h (rel r w)) * c ^ (i - 1) := hcomp'
          _ ≤ S i * (h * Mbar) * c ^ (i - 1) := by
            gcongr
            exact hSnonneg i
      calc (N : ℝ)⁻¹ * ‖iteratedFDeriv ℝ i (fun w' : Phase × Phase => F w' r) w‖
          ≤ (N : ℝ)⁻¹ * (S i * (h * Mbar) * c ^ (i - 1)) := by
            gcongr
        _ = (N : ℝ)⁻¹ * S i * h * Mbar * c ^ (i - 1) := by ring
  -- continuity in r of the derivatives of G
  have hmeasG : ∀ i, i ≤ j → ∀ w : Phase × Phase,
      ContinuousOn (fun r : ℝ =>
        iteratedFDeriv ℝ i (fun w' : Phase × Phase => G w' r) w)
        (Set.Icc (0 : ℝ) u) := by
    intro i hij w
    have hmle : (i : WithTop ℕ∞) ≤ (j : WithTop ℕ∞) := by exact_mod_cast hij
    have hcontF : ContinuousOn (fun r : ℝ =>
        iteratedFDeriv ℝ i (fun w' : Phase × Phase => F w' r) w)
        (Set.Icc (0 : ℝ) u) :=
      (hQmeas i hij w).mono (fun r hr => ⟨hr.1, le_trans hr.2 hule⟩)
    have hcontSMul : ContinuousOn (fun r : ℝ =>
        (N : ℝ)⁻¹ • iteratedFDeriv ℝ i (fun w' : Phase × Phase => F w' r) w)
        (Set.Icc (0 : ℝ) u) := hcontF.const_smul ((N : ℝ)⁻¹)
    refine hcontSMul.congr ?_
    intro r hr
    have hr' : r ∈ Set.Icc (0 : ℝ) h := ⟨hr.1, le_trans hr.2 hule⟩
    have hCDi : ContDiffAt ℝ (i : WithTop ℕ∞) (fun w' : Phase × Phase => F w' r) w :=
      (hFcd r hr').of_le hmle |>.contDiffAt
    exact iteratedFDeriv_const_smul_apply' hCDi
  -- integrability of Bglobal in r
  have hBint : ∀ i, i ≤ j → IntegrableOn (fun _ : ℝ => Bglobal i) (Set.Ioc (0 : ℝ) u) := by
    intro i _
    exact integrableOn_const (C := Bglobal i) (s := Set.Ioc (0 : ℝ) u)
  -- identify the derivative of the velocity summand as an integral
  have hfun : (fun w : Phase × Phase =>
      scaledVelocitySummand α χ row N lval (signBPrime row N) (signH row N) γ₁ γ₂ u w) =
      (fun w : Phase × Phase => ∫ r in (0 : ℝ)..u, G w r) := by
    funext w
    unfold scaledVelocitySummand
    rw [← intervalIntegral.integral_smul]
  rw [hfun, iteratedFDeriv_intervalIntegral_eq_integral hu0 hGcd hmeasG hBglobal hBint]
  -- sharp pointwise bound at w₀
  let Mind : ℝ → ℝ := fun r => predictionMAt row N lval Φ s r
    (unscalePhase b h w₀.1) (unscalePhase b h w₀.2)
  let sharp : ℝ → ℝ := fun r =>
    K_M * S j * c ^ (j - 1) * ((N : ℝ)⁻¹ * h * Mind r)
  have hsharp_bound : ∀ r ∈ Set.Ioc (0 : ℝ) u,
      ‖iteratedFDeriv ℝ j (fun w' : Phase × Phase => G w' r) w₀‖ ≤ sharp r := by
    intro r hr
    have hrIcc : r ∈ Set.Icc (0 : ℝ) h := ⟨le_of_lt hr.1, le_trans hr.2 hule⟩
    have hCDj : ContDiffAt ℝ (j : WithTop ℕ∞) (fun w' : Phase × Phase => F w' r) w₀ :=
      (hFcd r hrIcc).contDiffAt
    have hGs : (fun w' : Phase × Phase => G w' r) =
        (fun w' : Phase × Phase => (N : ℝ)⁻¹ • F w' r) := rfl
    rw [hGs, iteratedFDeriv_const_smul_apply' hCDj]
    rw [norm_smul, norm_inv]
    have hNnorm : ‖(N : ℝ)‖ = (N : ℝ) := by
      rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg N)]
    rw [hNnorm]
    have hcomp := scaledRelative_comp_deriv_bound hj hQ h₁ h₂ hQsmooth hrIcc w₀
    have hcomp' : ‖iteratedFDeriv ℝ j (fun w' : Phase × Phase => F w' r) w₀‖ ≤
        S j * (h * predictionMScaled row N lval b h (rel r w₀)) * c ^ (j - 1) := by
      rw [← hlink_eq]
      simpa [F, rel, b, h, c] using hcomp
    have hM := hMcomp r hrIcc
    have hM' : predictionMScaled row N lval b h (rel r w₀) ≤ K_M * Mind r := by
      simpa [rel, Mind, b, h] using hM
    calc (N : ℝ)⁻¹ * ‖iteratedFDeriv ℝ j (fun w' : Phase × Phase => F w' r) w₀‖
        ≤ (N : ℝ)⁻¹ * (S j * (h * predictionMScaled row N lval b h (rel r w₀)) * c ^ (j - 1)) := by
          gcongr
      _ ≤ (N : ℝ)⁻¹ * (S j * (h * (K_M * Mind r)) * c ^ (j - 1)) := by
          gcongr
          exact hSnonneg j
      _ = sharp r := by
          simp only [sharp]
          ring
  -- integrability of Mind and sharp
  have hMind_int_Icc : IntegrableOn Mind (Set.Icc (0 : ℝ) h) :=
    hMcont.integrableOn_Icc
  have hMind_int_h : IntegrableOn Mind (Set.Ioc (0 : ℝ) h) :=
    hMind_int_Icc.mono_set (fun x hx => ⟨le_of_lt hx.1, hx.2⟩)
  have hMind_int_u : IntegrableOn Mind (Set.Ioc (0 : ℝ) u) :=
    hMind_int_h.mono_set (fun x hx => ⟨hx.1, le_trans hx.2 hule⟩)
  have hsharp_nn : ∀ r ∈ Set.Ioc (0 : ℝ) h, 0 ≤ sharp r := by
    intro r hr
    have hMind0 : 0 ≤ Mind r := by
      unfold Mind predictionMAt predictionM
      have hbase : 0 < predictionRadius row N lval
          (velocity (independentRel Φ s r (unscalePhase b h w₀.1) (unscalePhase b h w₀.2))) + ‖position
          (independentRel Φ s r (unscalePhase b h w₀.1) (unscalePhase b h w₀.2))‖ :=
        add_pos_of_pos_of_nonneg (predictionRadius_pos row hN hlpos _) (norm_nonneg _)
      have hnn : 0 ≤ (predictionRadius row N lval
          (velocity (independentRel Φ s r (unscalePhase b h w₀.1) (unscalePhase b h w₀.2))) + ‖position
          (independentRel Φ s r (unscalePhase b h w₀.1) (unscalePhase b h w₀.2))‖) ^
          (-3 + (row.d : ℝ)) := Real.rpow_nonneg hbase.le _
      linarith
    have hS := hSnonneg j
    have hc := pow_nonneg hcnonneg (j - 1)
    have hNinv : 0 ≤ (N : ℝ)⁻¹ := by positivity
    have hh := hhpos.le
    have hKM := hKM
    simp only [sharp]
    positivity
  have hsharp_int_h : IntegrableOn sharp (Set.Ioc (0 : ℝ) h) := by
    have hconst : sharp = fun r => (K_M * S j * c ^ (j - 1) * ((N : ℝ)⁻¹ * h)) * Mind r := by
      funext r
      simp only [sharp]
      ring
    rw [hconst]
    exact hMind_int_h.const_mul _
  have hsharp_int_u : IntegrableOn sharp (Set.Ioc (0 : ℝ) u) :=
    hsharp_int_h.mono_set (fun x hx => ⟨hx.1, le_trans hx.2 hule⟩)
  -- bound the integral of the sharp majorant
  have hint_bound : ‖∫ r in Set.Ioc (0 : ℝ) u,
        iteratedFDeriv ℝ j (fun w' : Phase × Phase => G w' r) w₀‖ ≤
      ∫ r in Set.Ioc (0 : ℝ) u, sharp r := by
    refine norm_integral_le_of_norm_le hsharp_int_u ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioc ?_
    intro r hr
    exact hsharp_bound r hr
  have hmono : ∫ r in Set.Ioc (0 : ℝ) u, sharp r ≤ ∫ r in Set.Ioc (0 : ℝ) h, sharp r :=
    setIntegral_mono_set hsharp_int_h
      (ae_restrict_of_forall_mem measurableSet_Ioc hsharp_nn)
      (Filter.Eventually.of_forall fun x hx => ⟨hx.1, le_trans hx.2 hule⟩)
  have hcompute : ∫ r in Set.Ioc (0 : ℝ) h, sharp r =
      K_M * S j * c ^ (j - 1) *
        ((N : ℝ)⁻¹ * h * ∫ r in Set.Ioc (0 : ℝ) h, Mind r) := by
    have hconst : sharp = fun r => (K_M * S j * c ^ (j - 1)) * ((N : ℝ)⁻¹ * h * Mind r) := by
      funext r; simp only [sharp]
    rw [hconst]
    rw [integral_const_mul]
    congr 1
    rw [integral_const_mul]
  have hH : (N : ℝ)⁻¹ * h * ∫ r in Set.Ioc (0 : ℝ) h, Mind r =
      predictionHAt row N lval Φ s
        (unscalePhase b h w₀.1) (unscalePhase b h w₀.2) := by
    unfold predictionHAt Mind predictionMAt
    rw [intervalIntegral.intervalIntegral_eq_integral_uIoc]
    have hhle : (0 : ℝ) ≤ h := hhpos.le
    rw [Set.uIoc_of_le hhle]
    rw [if_pos hhle, one_smul]
    rw [div_eq_mul_inv]
    ring
  calc ‖∫ r in Set.Ioc (0 : ℝ) u,
        iteratedFDeriv ℝ j (fun w' : Phase × Phase => G w' r) w₀‖
      ≤ ∫ r in Set.Ioc (0 : ℝ) u, sharp r := hint_bound
    _ ≤ ∫ r in Set.Ioc (0 : ℝ) h, sharp r := hmono
    _ = K_M * S j * c ^ (j - 1) *
          ((N : ℝ)⁻¹ * h * ∫ r in Set.Ioc (0 : ℝ) h, Mind r) := hcompute
    _ = K_M * S j * c ^ (j - 1) *
          predictionHAt row N lval Φ s
            (unscalePhase b h w₀.1) (unscalePhase b h w₀.2) := by rw [hH]
    _ = K_M * predictionLinkConstant hQ h₁ h₂ * c ^ (j - 1) *
          predictionHAt row N lval Φ s
            (unscalePhase b h w₀.1) (unscalePhase b h w₀.2) := by
      rw [hlink_eq]

end RieszChaos
