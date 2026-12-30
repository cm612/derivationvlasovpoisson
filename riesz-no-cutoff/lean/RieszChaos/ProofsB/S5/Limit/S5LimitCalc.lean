module

public import RieszChaos.ProofsB.S5.Limit.S5LimitCore

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace Matrix Interval

namespace RieszChaos

lemma contDiff_scaledPredictionQ' {α : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (row : ScalesRow) (N : ℕ) (hN : 1 ≤ N) {lval b h : ℝ} (hlpos : 0 < lval) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun q : Phase => scaledPredictionQ α χ row N lval b h q) := by
  have hQcd := contDiff_predictionQ' (α := α) hχ row hN hlpos
  have hlin : ContDiff ℝ (⊤ : ℕ∞)
      (fun q : Phase => (b • q.1, (b / h : ℝ) • q.2)) := by fun_prop
  unfold scaledPredictionQ
  exact (hQcd.comp hlin).const_smul (h / b)

variable {α : ℝ} {χ : ℝ → ℝ} {row : ScalesRow} {N : ℕ} {lval : ℝ}
variable {γ₁ γ₂ : ℝ → Phase → Phase}


lemma hasFDerivAt_scaledVelocitySummand_fst
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1)
    (hN : 1 ≤ N) (hlval : lval = signB row N ∨ lval = signBPrime row N)
    (hlh : lval ≤ signH row N)
    (hQ : PredictionScaledForceDerivInput α χ row N lval 1)
    (h₁ : ScaledPathDerivInput (signBPrime row N) (signH row N) lval γ₁ 1)
    {w₂ : Phase} {u : ℝ} (hu0 : 0 ≤ u) (huh : u ≤ signH row N)
    (hγ₁cont : ∀ x : Phase,
      ContinuousOn (fun r : ℝ => scaledPath (signBPrime row N) (signH row N) γ₁ r x)
        (Set.Icc (0 : ℝ) (signH row N)))
    (hγ₂cont : ContinuousOn
      (fun r : ℝ => scaledPath (signBPrime row N) (signH row N) γ₂ r w₂)
        (Set.Icc (0 : ℝ) (signH row N)))
    (hJ₁cont : ∀ x : Phase,
      ContinuousOn (fun r : ℝ =>
        fderiv ℝ (scaledPath (signBPrime row N) (signH row N) γ₁ r) x)
        (Set.Icc (0 : ℝ) (signH row N)))
    (z : Phase) :
    HasFDerivAt
      (fun z' : Phase =>
        scaledVelocitySummand α χ row N lval (signBPrime row N) (signH row N) γ₁ γ₂ u (z', w₂))
      ((N : ℝ)⁻¹ • ∫ r in (0 : ℝ)..u,
        (fderiv ℝ (fun q : Phase =>
            scaledPredictionQ α χ row N lval (signBPrime row N) (signH row N) q)
            (scaledRelativePath (signBPrime row N) (signH row N) γ₁ γ₂ r (z, w₂))).comp
          (fderiv ℝ (scaledPath (signBPrime row N) (signH row N) γ₁ r) z)) z := by
  let b : ℝ := signBPrime row N
  let h : ℝ := signH row N
  let Q : Phase → Pos := fun q =>
    scaledPredictionQ α χ row N lval (signBPrime row N) (signH row N) q
  have hlpos : 0 < lval := by
    rcases hlval with hv | hv <;> rw [hv]
    · exact signB_pos' row hN
    · exact signBPrime_pos' row hN
  have hQcd : ContDiff ℝ (⊤ : ℕ∞) Q := by
    dsimp [Q]; exact contDiff_scaledPredictionQ' hχ row N hN hlpos
  have hbpos : 0 < b := signBPrime_pos' row hN
  have hhpos : 0 < h := signH_pos'' row hN
  have hMbar0 : ∃ Mbar : ℝ, 0 ≤ Mbar ∧ ∀ p : Phase,
      predictionMScaled row N lval b h p ≤ Mbar := by
    refine ⟨1 + max 1 (lval ^ (-(3 - (row.d : ℝ)))), ?_, ?_⟩
    · have h1 : (0 : ℝ) ≤ lval ^ (-(3 - (row.d : ℝ))) := Real.rpow_nonneg hlpos.le _
      positivity
    · intro p
      exact predictionMScaled_le_Mbar row hd hN hlpos hlh b h p
  obtain ⟨Mbar, hMbar0', hMbar⟩ := hMbar0
  have hderivQ : ∀ p : Phase, ‖fderiv ℝ Q p‖ ≤ hQ.C 1 * h * Mbar := by
    intro p
    have hQder := hQ.deriv 1 le_rfl le_rfl p
    rw [norm_iteratedFDeriv_one] at hQder
    have hpow : (b / lval) ^ (1 - 1 : ℕ) = 1 := by rw [pow_zero]
    rw [hpow, mul_one] at hQder
    have hM := hMbar p
    calc ‖fderiv ℝ Q p‖ ≤ hQ.C 1 * h * predictionMScaled row N lval b h p := hQder
      _ ≤ hQ.C 1 * h * Mbar := by
        exact mul_le_mul_of_nonneg_left hM (mul_nonneg (hQ.C_nonneg 1) hhpos.le)
  have hD1 : ∀ r ∈ Set.Icc (0 : ℝ) h, ∀ x : Phase,
      ‖fderiv ℝ (scaledPath b h γ₁ r) x‖ ≤ h₁.D 1 := by
    intro r hr x
    have h := h₁.deriv r hr 1 le_rfl le_rfl x
    rw [norm_iteratedFDeriv_one] at h
    simpa using h
  let F : Phase → ℝ → Pos := fun x r =>
    Q (scaledRelativePath b h γ₁ γ₂ r (x, w₂))
  let F' : Phase → ℝ → (Phase →L[ℝ] Pos) := fun x r =>
    (fderiv ℝ Q (scaledRelativePath b h γ₁ γ₂ r (x, w₂))).comp
      (fderiv ℝ (scaledPath b h γ₁ r) x)
  have huIcc : Set.uIoc (0 : ℝ) u ⊆ Set.Icc (0 : ℝ) h := by
    intro r hr
    rw [Set.uIoc_of_le hu0] at hr
    exact ⟨le_of_lt hr.1, le_trans hr.2 huh⟩
  have huIcc' : Set.uIoc (0 : ℝ) u ⊆ Set.Icc (0 : ℝ) u := by
    intro r hr
    rw [Set.uIoc_of_le hu0] at hr
    exact ⟨le_of_lt hr.1, hr.2⟩
  have hF_meas : ∀ᶠ x in 𝓝 z, AEStronglyMeasurable (F x)
      (volume.restrict (Ι (0 : ℝ) u)) := by
    refine Filter.Eventually.of_forall fun x => ?_
    have hrel : ContinuousOn
        (fun r : ℝ => scaledRelativePath b h γ₁ γ₂ r (x, w₂)) (Set.Icc (0 : ℝ) u) := by
      have h1 : ContinuousOn (fun r : ℝ => scaledPath b h γ₁ r x) (Set.Icc (0 : ℝ) u) :=
        (hγ₁cont x).mono (fun r hr => ⟨hr.1, le_trans hr.2 huh⟩)
      have h2 : ContinuousOn (fun r : ℝ => scaledPath b h γ₂ r w₂) (Set.Icc (0 : ℝ) u) :=
        hγ₂cont.mono (fun r hr => ⟨hr.1, le_trans hr.2 huh⟩)
      exact h1.sub h2
    have hcont : ContinuousOn (fun r : ℝ => F x r) (Set.Icc (0 : ℝ) u) :=
      hQcd.continuous.comp_continuousOn hrel
    have hcont' : ContinuousOn (fun r : ℝ => F x r) (Set.uIoc (0 : ℝ) u) :=
      hcont.mono huIcc'
    exact hcont'.aestronglyMeasurable measurableSet_uIoc
  have hF_int : IntervalIntegrable (F z) volume (0 : ℝ) u := by
    have hrel : ContinuousOn
        (fun r : ℝ => scaledRelativePath b h γ₁ γ₂ r (z, w₂)) (Set.Icc (0 : ℝ) u) := by
      have h1 : ContinuousOn (fun r : ℝ => scaledPath b h γ₁ r z) (Set.Icc (0 : ℝ) u) :=
        (hγ₁cont z).mono (fun r hr => ⟨hr.1, le_trans hr.2 huh⟩)
      have h2 : ContinuousOn (fun r : ℝ => scaledPath b h γ₂ r w₂) (Set.Icc (0 : ℝ) u) :=
        hγ₂cont.mono (fun r hr => ⟨hr.1, le_trans hr.2 huh⟩)
      exact h1.sub h2
    have hcont : ContinuousOn (fun r : ℝ => F z r) (Set.Icc (0 : ℝ) u) :=
      hQcd.continuous.comp_continuousOn hrel
    have hcont' : ContinuousOn (fun r : ℝ => F z r) (Set.uIcc (0 : ℝ) u) := by
      rwa [uIcc_of_le hu0]
    exact hcont'.intervalIntegrable
  have hF'_meas : AEStronglyMeasurable (F' z)
      (volume.restrict (Ι (0 : ℝ) u)) := by
    have hrel : ContinuousOn
        (fun r : ℝ => scaledRelativePath b h γ₁ γ₂ r (z, w₂)) (Set.Icc (0 : ℝ) u) := by
      have h1 : ContinuousOn (fun r : ℝ => scaledPath b h γ₁ r z) (Set.Icc (0 : ℝ) u) :=
        (hγ₁cont z).mono (fun r hr => ⟨hr.1, le_trans hr.2 huh⟩)
      have h2 : ContinuousOn (fun r : ℝ => scaledPath b h γ₂ r w₂) (Set.Icc (0 : ℝ) u) :=
        hγ₂cont.mono (fun r hr => ⟨hr.1, le_trans hr.2 huh⟩)
      exact h1.sub h2
    have hdf : Continuous (fderiv ℝ Q) := hQcd.continuous_fderiv (by simp)
    have hA : ContinuousOn (fun r : ℝ => fderiv ℝ Q
        (scaledRelativePath b h γ₁ γ₂ r (z, w₂))) (Set.Icc (0 : ℝ) u) :=
      hdf.comp_continuousOn hrel
    have hJ : ContinuousOn (fun r : ℝ => fderiv ℝ (scaledPath b h γ₁ r) z)
        (Set.Icc (0 : ℝ) u) :=
      (hJ₁cont z).mono (fun r hr => ⟨hr.1, le_trans hr.2 huh⟩)
    have hcont : ContinuousOn (fun r : ℝ => F' z r) (Set.Icc (0 : ℝ) u) :=
      hA.clm_comp hJ
    have hcont' : ContinuousOn (fun r : ℝ => F' z r) (Set.uIoc (0 : ℝ) u) :=
      hcont.mono huIcc'
    exact hcont'.aestronglyMeasurable measurableSet_uIoc
  let bound : ℝ → ℝ := fun _ => hQ.C 1 * h * Mbar * h₁.D 1
  have h_bound : ∀ᵐ r ∂volume.restrict (Ι (0 : ℝ) u), ∀ x : Phase,
      ‖F' x r‖ ≤ bound r := by
    have hmem : ∀ᵐ r ∂volume.restrict (Ι (0 : ℝ) u), r ∈ Set.Icc (0 : ℝ) h := by
      have hset : (Ι (0 : ℝ) u) = Set.uIoc (0 : ℝ) u := rfl
      rw [hset]
      exact ae_restrict_of_forall_mem measurableSet_uIoc (fun r hr => huIcc hr)
    filter_upwards [hmem] with r hr x
    have hcomp := ContinuousLinearMap.opNorm_comp_le
      (fderiv ℝ Q (scaledRelativePath b h γ₁ γ₂ r (x, w₂)))
      (fderiv ℝ (scaledPath b h γ₁ r) x)
    have hQ1 := hderivQ (scaledRelativePath b h γ₁ γ₂ r (x, w₂))
    have hD := hD1 r hr x
    calc ‖F' x r‖
        ≤ ‖fderiv ℝ Q (scaledRelativePath b h γ₁ γ₂ r (x, w₂))‖ *
            ‖fderiv ℝ (scaledPath b h γ₁ r) x‖ := hcomp
      _ ≤ (hQ.C 1 * h * Mbar) * h₁.D 1 := by
          exact mul_le_mul hQ1 hD (norm_nonneg _)
            (mul_nonneg (mul_nonneg (hQ.C_nonneg 1) hhpos.le) hMbar0')
      _ = bound r := by dsimp [bound]
  have hbound_int : IntervalIntegrable bound volume (0 : ℝ) u := intervalIntegrable_const
  have h_diff : ∀ᵐ r ∂volume.restrict (Ι (0 : ℝ) u), ∀ x : Phase,
      HasFDerivAt (fun x' : Phase => F x' r) (F' x r) x := by
    have hmem : ∀ᵐ r ∂volume.restrict (Ι (0 : ℝ) u), r ∈ Set.Icc (0 : ℝ) h := by
      have hset : (Ι (0 : ℝ) u) = Set.uIoc (0 : ℝ) u := rfl
      rw [hset]
      exact ae_restrict_of_forall_mem measurableSet_uIoc (fun r hr => huIcc hr)
    filter_upwards [hmem] with r hr x
    have hγcd : ContDiff ℝ (1 : ℕ∞) (scaledPath b h γ₁ r) := h₁.contDiff r hr
    have hγdiff : DifferentiableAt ℝ (scaledPath b h γ₁ r) x :=
      (hγcd.differentiable (by simp)) x
    have hrel : HasFDerivAt
        (fun x' : Phase => scaledRelativePath b h γ₁ γ₂ r (x', w₂))
        (fderiv ℝ (scaledPath b h γ₁ r) x) x := by
      have hsub : HasFDerivAt (fun x' : Phase => scaledPath b h γ₁ r x' -
          scaledPath b h γ₂ r w₂) (fderiv ℝ (scaledPath b h γ₁ r) x) x :=
        hγdiff.hasFDerivAt.sub_const _
      simpa [scaledRelativePath, scaledPath] using hsub
    have hQdiff : HasFDerivAt Q (fderiv ℝ Q (scaledRelativePath b h γ₁ γ₂ r (x, w₂)))
        (scaledRelativePath b h γ₁ γ₂ r (x, w₂)) :=
      (hQcd.contDiffAt.differentiableAt (by simp)).hasFDerivAt
    exact hQdiff.comp x hrel
  have h_bound' : ∀ᵐ r ∂volume.restrict (Ι (0 : ℝ) u),
      ∀ x ∈ (Set.univ : Set Phase), ‖F' x r‖ ≤ bound r := by
    filter_upwards [h_bound] with r hr x hx
    exact hr x
  have h_diff' : ∀ᵐ r ∂volume.restrict (Ι (0 : ℝ) u),
      ∀ x ∈ (Set.univ : Set Phase), HasFDerivAt (fun x' : Phase => F x' r) (F' x r) x := by
    filter_upwards [h_diff] with r hr x hx
    exact hr x
  have hint := hasFDerivAt_integral_of_dominated_of_fderiv_le''
    (μ := volume) (s := Set.univ) (a := (0 : ℝ)) (b := u)
    (F := F) (F' := F') (x₀ := z) (bound := bound)
    Filter.univ_mem hF_meas hF_int hF'_meas h_bound' hbound_int h_diff'
  -- multiply by (N)⁻¹ and identify the function
  have hsmul0 := hint.const_smul ((N : ℝ)⁻¹)
  have hsmul : HasFDerivAt
      (fun z' : Phase => (N : ℝ)⁻¹ • ∫ r in (0 : ℝ)..u, F z' r)
      ((N : ℝ)⁻¹ • ∫ r in (0 : ℝ)..u, F' z r) z :=
    hsmul0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z' => by simp)
  have hfun : (fun z' : Phase => (N : ℝ)⁻¹ • ∫ r in (0 : ℝ)..u, F z' r) =
      (fun z' : Phase => scaledVelocitySummand α χ row N lval
        (signBPrime row N) (signH row N) γ₁ γ₂ u (z', w₂)) := by
    funext z'
    simp [F, Q, scaledVelocitySummand, b, h]
  rw [hfun] at hsmul
  convert hsmul using 1


variable {α : ℝ} {χ : ℝ → ℝ} {row : ScalesRow} {N : ℕ} {lval : ℝ}
variable {γ₁ γ₂ : ℝ → Phase → Phase}


lemma fderiv_scaledVelocitySummand_fst_eq
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1)
    (hN : 1 ≤ N) (hlval : lval = signB row N ∨ lval = signBPrime row N)
    (hlh : lval ≤ signH row N)
    (hQ : PredictionScaledForceDerivInput α χ row N lval 1)
    (h₁ : ScaledPathDerivInput (signBPrime row N) (signH row N) lval γ₁ 1)
    {w₂ : Phase} {u : ℝ} (hu0 : 0 ≤ u) (huh : u ≤ signH row N)
    (hγ₁cont : ∀ x : Phase,
      ContinuousOn (fun r : ℝ => scaledPath (signBPrime row N) (signH row N) γ₁ r x)
        (Set.Icc (0 : ℝ) (signH row N)))
    (hγ₂cont : ContinuousOn
      (fun r : ℝ => scaledPath (signBPrime row N) (signH row N) γ₂ r w₂)
        (Set.Icc (0 : ℝ) (signH row N)))
    (hJ₁cont : ∀ x : Phase,
      ContinuousOn (fun r : ℝ =>
        fderiv ℝ (scaledPath (signBPrime row N) (signH row N) γ₁ r) x)
        (Set.Icc (0 : ℝ) (signH row N)))
    (z : Phase) :
    fderiv ℝ (fun z' : Phase =>
        scaledVelocitySummand α χ row N lval (signBPrime row N) (signH row N) γ₁ γ₂ u (z', w₂)) z =
      (N : ℝ)⁻¹ • ∫ r in (0 : ℝ)..u,
        (fderiv ℝ (fun q : Phase =>
            scaledPredictionQ α χ row N lval (signBPrime row N) (signH row N) q)
            (scaledRelativePath (signBPrime row N) (signH row N) γ₁ γ₂ r (z, w₂))).comp
          (fderiv ℝ (scaledPath (signBPrime row N) (signH row N) γ₁ r) z) :=
  (hasFDerivAt_scaledVelocitySummand_fst hχ hrow hd hN hlval hlh hQ h₁ hu0 huh
    hγ₁cont hγ₂cont hJ₁cont z).fderiv


lemma norm_fderiv_scaledVelocitySummand_fst_le
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1)
    (hN : 1 ≤ N) (hlval : lval = signB row N ∨ lval = signBPrime row N)
    (hlh : lval ≤ signH row N)
    (hQ : PredictionScaledForceDerivInput α χ row N lval 1)
    (h₁ : ScaledPathDerivInput (signBPrime row N) (signH row N) lval γ₁ 1)
    {w₂ : Phase} {u : ℝ} (hu0 : 0 ≤ u) (huh : u ≤ signH row N)
    (hγ₁cont : ∀ x : Phase,
      ContinuousOn (fun r : ℝ => scaledPath (signBPrime row N) (signH row N) γ₁ r x)
        (Set.Icc (0 : ℝ) (signH row N)))
    (hγ₂cont : ContinuousOn
      (fun r : ℝ => scaledPath (signBPrime row N) (signH row N) γ₂ r w₂)
        (Set.Icc (0 : ℝ) (signH row N)))
    (hJ₁cont : ∀ x : Phase,
      ContinuousOn (fun r : ℝ =>
        fderiv ℝ (scaledPath (signBPrime row N) (signH row N) γ₁ r) x)
        (Set.Icc (0 : ℝ) (signH row N)))
    (z : Phase) :
    ‖fderiv ℝ (fun z' : Phase =>
        scaledVelocitySummand α χ row N lval (signBPrime row N) (signH row N) γ₁ γ₂ u (z', w₂)) z‖ ≤
      (N : ℝ)⁻¹ * (u * (hQ.C 1 * signH row N *
        (1 + max 1 (lval ^ (-(3 - (row.d : ℝ))))) * h₁.D 1)) := by
  let b : ℝ := signBPrime row N
  let h : ℝ := signH row N
  let Q : Phase → Pos := fun q =>
    scaledPredictionQ α χ row N lval (signBPrime row N) (signH row N) q
  have hlpos : 0 < lval := by
    rcases hlval with hv | hv <;> rw [hv]
    · exact signB_pos' row hN
    · exact signBPrime_pos' row hN
  have hQcd : ContDiff ℝ (⊤ : ℕ∞) Q := by
    dsimp [Q]; exact contDiff_scaledPredictionQ' hχ row N hN hlpos
  have hhpos : 0 < h := signH_pos'' row hN
  have hbpos : 0 < b := signBPrime_pos' row hN
  let Mbar : ℝ := 1 + max 1 (lval ^ (-(3 - (row.d : ℝ))))
  have hMbar0 : 0 ≤ Mbar := by
    dsimp [Mbar]
    have h1 : (0 : ℝ) ≤ lval ^ (-(3 - (row.d : ℝ))) := Real.rpow_nonneg hlpos.le _
    positivity
  have hMbar : ∀ p : Phase, predictionMScaled row N lval b h p ≤ Mbar := by
    intro p
    dsimp [Mbar]
    exact predictionMScaled_le_Mbar row hd hN hlpos hlh b h p
  have hderivQ : ∀ p : Phase, ‖fderiv ℝ Q p‖ ≤ hQ.C 1 * h * Mbar := by
    intro p
    have hQder := hQ.deriv 1 le_rfl le_rfl p
    rw [norm_iteratedFDeriv_one] at hQder
    have hpow : (b / lval) ^ (1 - 1 : ℕ) = 1 := by rw [pow_zero]
    rw [hpow, mul_one] at hQder
    calc ‖fderiv ℝ Q p‖ ≤ hQ.C 1 * h * predictionMScaled row N lval b h p := hQder
      _ ≤ hQ.C 1 * h * Mbar := by
        exact mul_le_mul_of_nonneg_left (hMbar p) (mul_nonneg (hQ.C_nonneg 1) hhpos.le)
  have hD1 : ∀ r ∈ Set.Icc (0 : ℝ) h, ∀ x : Phase,
      ‖fderiv ℝ (scaledPath b h γ₁ r) x‖ ≤ h₁.D 1 := by
    intro r hr x
    have h := h₁.deriv r hr 1 le_rfl le_rfl x
    rw [norm_iteratedFDeriv_one] at h
    simpa using h
  rw [fderiv_scaledVelocitySummand_fst_eq (γ₂ := γ₂) hχ hrow hd hN hlval hlh hQ h₁
    hu0 huh hγ₁cont hγ₂cont hJ₁cont z]
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hinv : ‖((N : ℝ)⁻¹)‖ = (N : ℝ)⁻¹ := by
    rw [norm_inv, Real.norm_eq_abs, abs_of_pos hNpos]
  rw [norm_smul, hinv]
  have hint_bound : ‖∫ r in (0 : ℝ)..u,
        (fderiv ℝ Q (scaledRelativePath b h γ₁ γ₂ r (z, w₂))).comp
          (fderiv ℝ (scaledPath b h γ₁ r) z)‖ ≤
      (hQ.C 1 * h * Mbar * h₁.D 1) * u := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun r : ℝ =>
        (fderiv ℝ Q (scaledRelativePath b h γ₁ γ₂ r (z, w₂))).comp
          (fderiv ℝ (scaledPath b h γ₁ r) z))
      (a := (0 : ℝ)) (b := u) (C := hQ.C 1 * h * Mbar * h₁.D 1) ?_
    · rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ u - 0), sub_zero] at h
      exact h
    · intro r hr
      rw [Set.uIoc_of_le hu0] at hr
      have hrIcc : r ∈ Set.Icc (0 : ℝ) h := ⟨le_of_lt hr.1, le_trans hr.2 huh⟩
      have hcomp := ContinuousLinearMap.opNorm_comp_le
        (fderiv ℝ Q (scaledRelativePath b h γ₁ γ₂ r (z, w₂)))
        (fderiv ℝ (scaledPath b h γ₁ r) z)
      have hQ1 := hderivQ (scaledRelativePath b h γ₁ γ₂ r (z, w₂))
      have hD := hD1 r hrIcc z
      calc ‖(fderiv ℝ Q (scaledRelativePath b h γ₁ γ₂ r (z, w₂))).comp
              (fderiv ℝ (scaledPath b h γ₁ r) z)‖
          ≤ ‖fderiv ℝ Q (scaledRelativePath b h γ₁ γ₂ r (z, w₂))‖ *
              ‖fderiv ℝ (scaledPath b h γ₁ r) z‖ := hcomp
        _ ≤ (hQ.C 1 * h * Mbar) * h₁.D 1 :=
            mul_le_mul hQ1 hD (norm_nonneg _)
              (mul_nonneg (mul_nonneg (hQ.C_nonneg 1) hhpos.le) hMbar0)
        _ = hQ.C 1 * h * Mbar * h₁.D 1 := by ring
  calc (N : ℝ)⁻¹ * ‖∫ r in (0 : ℝ)..u,
        (fderiv ℝ Q (scaledRelativePath b h γ₁ γ₂ r (z, w₂))).comp
          (fderiv ℝ (scaledPath b h γ₁ r) z)‖
      ≤ (N : ℝ)⁻¹ * ((hQ.C 1 * h * Mbar * h₁.D 1) * u) := by
        exact mul_le_mul_of_nonneg_left hint_bound (inv_nonneg.mpr (Nat.cast_nonneg N))
    _ = (N : ℝ)⁻¹ * (u * (hQ.C 1 * signH row N *
        (1 + max 1 (lval ^ (-(3 - (row.d : ℝ))))) * h₁.D 1)) := by
        dsimp [h, Mbar]; ring


variable {α : ℝ} {χ : ℝ → ℝ} {row : ScalesRow} {N : ℕ} {lval : ℝ}
variable {γ₁ γ₂ : ℝ → Phase → Phase}


end RieszChaos
