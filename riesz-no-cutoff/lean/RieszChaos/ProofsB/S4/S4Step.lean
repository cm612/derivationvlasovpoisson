module

public import RieszChaos.ProofsB.S4.S4VelocityGlobal

/-!
# Proof of `eq:links` for the full integrated update (velocity and position)

`prediction_eq_links_step` combines the velocity estimate
`prediction_eq_links_velocity` with the parameter-integral formula for the
position component `h⁻¹ ∫_0^u V_r dr`, using the global bounds for the
velocity iterates.  The two components are recombined through
`iteratedFDeriv_prodMk`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff

namespace RieszChaos

lemma norm_prod_le_max
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {n : ℕ}
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin n => E) F)
    (B : ContinuousMultilinearMap ℝ (fun _ : Fin n => E) G) :
    ‖A.prod B‖ ≤ max ‖A‖ ‖B‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (f := A.prod B)
    (M := max ‖A‖ ‖B‖) (le_max_of_le_left (norm_nonneg A)) ?_
  intro m
  rw [ContinuousMultilinearMap.prod_apply, Prod.norm_def]
  have hA := ContinuousMultilinearMap.le_opNorm A m
  have hB := ContinuousMultilinearMap.le_opNorm B m
  have hprod : 0 ≤ ∏ i : Fin n, ‖m i‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
  calc max ‖A m‖ ‖B m‖
      ≤ max (‖A‖ * ∏ i : Fin n, ‖m i‖) (‖B‖ * ∏ i : Fin n, ‖m i‖) :=
        max_le_max hA hB
    _ = max ‖A‖ ‖B‖ * ∏ i : Fin n, ‖m i‖ := by
        rcases le_total ‖A‖ ‖B‖ with h | h
        · rw [max_eq_right (mul_le_mul_of_nonneg_right h hprod), max_eq_right h]
        · rw [max_eq_left (mul_le_mul_of_nonneg_right h hprod), max_eq_left h]

theorem prediction_eq_links_step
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
        (Set.Icc (0 : ℝ) (signH row N)))
    (hVcontDiff : ∀ r ∈ Set.Icc (0 : ℝ) u, ContDiff ℝ (j : ℕ∞)
      (fun w : Phase × Phase =>
        scaledVelocitySummand α χ row N lval (signBPrime row N) (signH row N)
          γ₁ γ₂ r w))
    (hVmeas : ∀ i, i ≤ j → ∀ w : Phase × Phase,
      ContinuousOn (fun r : ℝ =>
        iteratedFDeriv ℝ i
          (fun w' : Phase × Phase =>
            scaledVelocitySummand α χ row N lval (signBPrime row N) (signH row N)
              γ₁ γ₂ r w') w)
        (Set.Icc (0 : ℝ) u)) :
    ‖iteratedFDeriv ℝ j
        (fun w : Phase × Phase =>
          scaledSummandUpdate α χ row N lval (signBPrime row N) (signH row N)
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
  -- the velocity bound at every time r in [0,u]
  have hvel_bound : ∀ r ∈ Set.Icc (0 : ℝ) u,
      ‖iteratedFDeriv ℝ j
        (fun w : Phase × Phase =>
          scaledVelocitySummand α χ row N lval (signBPrime row N) (signH row N)
            γ₁ γ₂ r w) w₀‖ ≤
        K_M * predictionLinkConstant hQ h₁ h₂ * c ^ (j - 1) *
          predictionHAt row N lval Φ s
            (unscalePhase b h w₀.1) (unscalePhase b h w₀.2) := by
    intro r hr
    have hr' : r ∈ Set.Icc (0 : ℝ) h := ⟨hr.1, le_trans hr.2 hule⟩
    exact prediction_eq_links_velocity (T := T) (f := f) hj hα hχ hrow hd hN hlval hlh
      hQ h₁ h₂ hKM hr' w₀ hMcomp hMcont hQsmooth hQmeas
  -- global bounds for the velocity iterates
  obtain ⟨BV, hVglobal, hBVint⟩ := scaledVelocitySummand_global (T := T) (f := f) (Φ := Φ) (s := s) (j := j) hj
    hα hχ hrow hd hN hlval hlh hQ h₁ h₂ hu hQsmooth hQmeas
  -- target and its nonnegativity
  let T : ℝ := K_M * predictionLinkConstant hQ h₁ h₂ * c ^ (j - 1) *
    predictionHAt row N lval Φ s
      (unscalePhase b h w₀.1) (unscalePhase b h w₀.2)
  have hMind_nonneg : ∀ r : ℝ,
      0 ≤ predictionMAt row N lval Φ s r
        (unscalePhase b h w₀.1) (unscalePhase b h w₀.2) := by
    intro r
    unfold predictionMAt predictionM
    have hbase : 0 < predictionRadius row N lval
        (velocity (independentRel Φ s r (unscalePhase b h w₀.1) (unscalePhase b h w₀.2))) +
        ‖position (independentRel Φ s r (unscalePhase b h w₀.1) (unscalePhase b h w₀.2))‖ :=
      add_pos_of_pos_of_nonneg (predictionRadius_pos row hN hlpos _) (norm_nonneg _)
    have hnn : 0 ≤ (predictionRadius row N lval
        (velocity (independentRel Φ s r (unscalePhase b h w₀.1) (unscalePhase b h w₀.2))) +
        ‖position (independentRel Φ s r (unscalePhase b h w₀.1) (unscalePhase b h w₀.2))‖) ^
        (-3 + (row.d : ℝ)) := Real.rpow_nonneg hbase.le _
    linarith
  have hH_nonneg : 0 ≤ predictionHAt row N lval Φ s
      (unscalePhase b h w₀.1) (unscalePhase b h w₀.2) := by
    unfold predictionHAt
    have hint : 0 ≤ ∫ r in (0 : ℝ)..h,
        predictionM row N lval
          (position (independentRel Φ s r (unscalePhase b h w₀.1) (unscalePhase b h w₀.2)))
          (velocity (independentRel Φ s r (unscalePhase b h w₀.1) (unscalePhase b h w₀.2))) := by
      exact intervalIntegral.integral_nonneg hhpos.le (fun r _ =>
        le_trans zero_le_one (predictionM_ge_one row hN hlpos _ _))
    exact mul_nonneg (div_nonneg hhpos.le (Nat.cast_nonneg N)) hint
  have hT_nonneg : 0 ≤ T := by
    have hS := predictionLinkConstant_nonneg hQ h₁ h₂
    have hc := pow_nonneg hcnonneg (j - 1)
    simp only [T]
    positivity
  -- scaled position integral with the scalar moved inside
  let Vp : (Phase × Phase) → ℝ → Pos :=
    fun w r => (h : ℝ)⁻¹ • scaledVelocitySummand α χ row N lval
      (signBPrime row N) (signH row N) γ₁ γ₂ r w
  let P' : (Phase × Phase) → Pos := fun w => ∫ r in (0 : ℝ)..u, Vp w r
  have hVpcd : ∀ r ∈ Set.Icc (0 : ℝ) u, ContDiff ℝ (j : WithTop ℕ∞)
      (fun w : Phase × Phase => Vp w r) := by
    intro r hr
    have hcd := hVcontDiff r hr
    exact ContDiff.const_smul (c := (h : ℝ)⁻¹) (by simpa using hcd)
  have hVpmeas : ∀ i, i ≤ j → ∀ w : Phase × Phase,
      ContinuousOn (fun r : ℝ =>
        iteratedFDeriv ℝ i (fun w' : Phase × Phase => Vp w' r) w)
        (Set.Icc (0 : ℝ) u) := by
    intro i hij w
    have hmle : (i : WithTop ℕ∞) ≤ (j : WithTop ℕ∞) := by exact_mod_cast hij
    have hcontV : ContinuousOn (fun r : ℝ =>
        iteratedFDeriv ℝ i
          (fun w' : Phase × Phase =>
            scaledVelocitySummand α χ row N lval (signBPrime row N) (signH row N)
              γ₁ γ₂ r w') w)
        (Set.Icc (0 : ℝ) u) := hVmeas i hij w
    have hcontSMul : ContinuousOn (fun r : ℝ =>
        (h : ℝ)⁻¹ • iteratedFDeriv ℝ i
          (fun w' : Phase × Phase =>
            scaledVelocitySummand α χ row N lval (signBPrime row N) (signH row N)
              γ₁ γ₂ r w') w) (Set.Icc (0 : ℝ) u) :=
      hcontV.const_smul ((h : ℝ)⁻¹)
    refine hcontSMul.congr ?_
    intro r hr
    have hcd : ContDiff ℝ (j : WithTop ℕ∞)
        (fun w' : Phase × Phase =>
          scaledVelocitySummand α χ row N lval (signBPrime row N) (signH row N)
            γ₁ γ₂ r w') := by simpa using hVcontDiff r hr
    exact iteratedFDeriv_const_smul_apply' ((hcd.of_le hmle).contDiffAt)
  let BVp : ℕ → ℝ := fun i => (h : ℝ)⁻¹ * BV i
  have hVpglobal : ∀ i, i ≤ j → ∀ r ∈ Set.Icc (0 : ℝ) u, ∀ w : Phase × Phase,
      ‖iteratedFDeriv ℝ i (fun w' : Phase × Phase => Vp w' r) w‖ ≤ BVp i := by
    intro i hij r hr w
    have hmle : (i : WithTop ℕ∞) ≤ (j : WithTop ℕ∞) := by exact_mod_cast hij
    have hcd : ContDiff ℝ (j : WithTop ℕ∞)
        (fun w' : Phase × Phase =>
          scaledVelocitySummand α χ row N lval (signBPrime row N) (signH row N)
            γ₁ γ₂ r w') := by simpa using hVcontDiff r hr
    have hCDi : ContDiffAt ℝ (i : WithTop ℕ∞)
        (fun w' : Phase × Phase =>
          scaledVelocitySummand α χ row N lval (signBPrime row N) (signH row N)
            γ₁ γ₂ r w') w := (hcd.of_le hmle).contDiffAt
    have hVps : (fun w' : Phase × Phase => Vp w' r) =
        fun w' : Phase × Phase => (h : ℝ)⁻¹ •
          scaledVelocitySummand α χ row N lval (signBPrime row N) (signH row N)
            γ₁ γ₂ r w' := rfl
    rw [hVps, iteratedFDeriv_const_smul_apply' hCDi]
    rw [norm_smul]
    have hhnorm : ‖(h : ℝ)⁻¹‖ = (h : ℝ)⁻¹ := by
      rw [norm_inv, Real.norm_eq_abs, abs_of_pos hhpos]
    rw [hhnorm]
    have hVle := hVglobal i hij r hr w
    have hnn : 0 ≤ (h : ℝ)⁻¹ := inv_nonneg.mpr hhpos.le
    exact mul_le_mul_of_nonneg_left hVle hnn
  have hBVpint : ∀ i, i ≤ j →
      IntegrableOn (fun _ : ℝ => BVp i) (Set.Ioc (0 : ℝ) u) := by
    intro i _
    exact integrableOn_const (C := BVp i) (s := Set.Ioc (0 : ℝ) u)
  have hP'cd : ContDiff ℝ (j : WithTop ℕ∞) P' :=
    contDiff_intervalIntegral hu0 hVpcd hVpmeas hVpglobal hBVpint
  have hP'formula := iteratedFDeriv_intervalIntegral_eq_integral (x₀ := w₀) hu0
    hVpcd hVpmeas hVpglobal hBVpint
  have hP'bound : ‖iteratedFDeriv ℝ j P' w₀‖ ≤ T := by
    have hsharpV : ∀ r ∈ Set.Ioc (0 : ℝ) u,
        ‖iteratedFDeriv ℝ j (fun w' : Phase × Phase => Vp w' r) w₀‖ ≤
          (h : ℝ)⁻¹ * T := by
      intro r hr
      have hrIcc : r ∈ Set.Icc (0 : ℝ) u := ⟨le_of_lt hr.1, hr.2⟩
      have hcd : ContDiff ℝ (j : WithTop ℕ∞)
          (fun w' : Phase × Phase =>
            scaledVelocitySummand α χ row N lval (signBPrime row N) (signH row N)
              γ₁ γ₂ r w') := by simpa using hVcontDiff r hrIcc
      have hCDj : ContDiffAt ℝ (j : WithTop ℕ∞)
          (fun w' : Phase × Phase =>
            scaledVelocitySummand α χ row N lval (signBPrime row N) (signH row N)
              γ₁ γ₂ r w') w₀ := hcd.contDiffAt
      have hVps : (fun w' : Phase × Phase => Vp w' r) =
          fun w' : Phase × Phase => (h : ℝ)⁻¹ •
            scaledVelocitySummand α χ row N lval (signBPrime row N) (signH row N)
              γ₁ γ₂ r w' := rfl
      rw [hVps, iteratedFDeriv_const_smul_apply' hCDj]
      rw [norm_smul]
      have hhnorm : ‖(h : ℝ)⁻¹‖ = (h : ℝ)⁻¹ := by
        rw [norm_inv, Real.norm_eq_abs, abs_of_pos hhpos]
      rw [hhnorm]
      have hvel := hvel_bound r hrIcc
      have hT : K_M * predictionLinkConstant hQ h₁ h₂ * c ^ (j - 1) *
          predictionHAt row N lval Φ s
            (unscalePhase b h w₀.1) (unscalePhase b h w₀.2) = T := rfl
      rw [hT] at hvel
      have hnn : 0 ≤ (h : ℝ)⁻¹ := inv_nonneg.mpr hhpos.le
      exact mul_le_mul_of_nonneg_left hvel hnn
    have hsharpV_int : IntegrableOn (fun _ : ℝ => (h : ℝ)⁻¹ * T) (Set.Ioc (0 : ℝ) u) :=
      integrableOn_const (C := (h : ℝ)⁻¹ * T) (s := Set.Ioc (0 : ℝ) u)
    rw [hP'formula]
    have h1 : ‖∫ r in Set.Ioc (0 : ℝ) u,
          iteratedFDeriv ℝ j (fun w' : Phase × Phase => Vp w' r) w₀‖ ≤
        ∫ r in Set.Ioc (0 : ℝ) u, ((h : ℝ)⁻¹ * T) := by
      refine norm_integral_le_of_norm_le hsharpV_int ?_
      refine ae_restrict_of_forall_mem measurableSet_Ioc ?_
      intro r hr
      exact hsharpV r hr
    refine h1.trans ?_
    have hconst : ∫ r in Set.Ioc (0 : ℝ) u, ((h : ℝ)⁻¹ * T) = u * ((h : ℝ)⁻¹ * T) := by
      rw [setIntegral_const, Measure.real_def, Real.volume_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hu0)]
      simp [smul_eq_mul, sub_eq_add_neg]
    rw [hconst]
    have hule' : u * (h : ℝ)⁻¹ ≤ 1 := by
      rw [mul_inv_le_iff₀ hhpos]
      simpa [mul_comm] using hule
    calc u * ((h : ℝ)⁻¹ * T) = (u * (h : ℝ)⁻¹) * T := by ring
      _ ≤ 1 * T := mul_le_mul_of_nonneg_right hule' hT_nonneg
      _ = T := one_mul T
  -- rewrite the full update as a pair and combine the two components
  have hpair_eq : (fun w : Phase × Phase =>
      scaledSummandUpdate α χ row N lval (signBPrime row N) (signH row N)
        γ₁ γ₂ u w) =
      (fun w : Phase × Phase =>
        (P' w, scaledVelocitySummand α χ row N lval (signBPrime row N) (signH row N)
          γ₁ γ₂ u w)) := by
    funext w
    unfold scaledSummandUpdate P' Vp
    rw [← intervalIntegral.integral_smul]
  have hP'at : ContDiffAt ℝ (j : WithTop ℕ∞) P' w₀ := hP'cd.contDiffAt
  have hQat : ContDiffAt ℝ (j : WithTop ℕ∞)
      (fun w : Phase × Phase =>
        scaledVelocitySummand α χ row N lval (signBPrime row N) (signH row N)
          γ₁ γ₂ u w) w₀ := by
    have hcd := hVcontDiff u ⟨hu0, le_rfl⟩
    simpa using hcd.contDiffAt
  have hprod := iteratedFDeriv_prodMk hP'at hQat
    (le_rfl : (j : WithTop ℕ∞) ≤ (j : WithTop ℕ∞))
  rw [hpair_eq, hprod]
  refine (norm_prod_le_max _ _).trans ?_
  refine max_le hP'bound ?_
  have hQu := hvel_bound u ⟨hu0, le_rfl⟩
  have hT : K_M * predictionLinkConstant hQ h₁ h₂ * c ^ (j - 1) *
      predictionHAt row N lval Φ s
        (unscalePhase b h w₀.1) (unscalePhase b h w₀.2) = T := rfl
  rwa [hT] at hQu

end RieszChaos
