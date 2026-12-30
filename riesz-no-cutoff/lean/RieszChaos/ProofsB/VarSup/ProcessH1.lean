module

public import RieszChaos.ProofsB.VarSup.ProcessH1Aux

@[expose] public section

open MeasureTheory Set
open scoped Topology Interval InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos.Proofs M6

/-- Derivatives of the relative position and velocity along the exact flow. -/
lemma varSup_h1_relative {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovFrame α T f Φ) (hT : 0 ≤ T) (z z' : Phase) :
    (∀ r ∈ Set.Icc 0 T, HasDerivWithinAt
        (fun r => position (Φ r 0 z) - position (Φ r 0 z'))
        (velocity (Φ r 0 z) - velocity (Φ r 0 z')) (Set.Icc 0 T) r) ∧
    (∀ r ∈ Set.Icc 0 T, HasDerivWithinAt
        (fun r => velocity (Φ r 0 z) - velocity (Φ r 0 z'))
        (rieszField α f r (position (Φ r 0 z)) - rieszField α f r (position (Φ r 0 z')))
        (Set.Icc 0 T) r) := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) T := ⟨le_rfl, hT⟩
  have hsub : Set.Icc (0 : ℝ) T ⊆ profileTimeInterval T :=
    fun r hr => ⟨hr.1, hr.2.trans (by linarith)⟩
  constructor
  · intro r hr
    have h1 := (hΦ.characteristics.deriv r (hsub hr) 0 (hsub h0) z).mono hsub
    have h2 := (hΦ.characteristics.deriv r (hsub hr) 0 (hsub h0) z').mono hsub
    have hp1 : HasDerivWithinAt (fun ρ : ℝ => position (Φ ρ 0 z)) (velocity (Φ r 0 z))
        (Set.Icc 0 T) r := by
      have hc := (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivWithinAt r h1
      have key : (fun ρ : ℝ => position (Φ ρ 0 z))
          = (ContinuousLinearMap.fst ℝ Pos Pos) ∘ (fun ρ : ℝ => Φ ρ 0 z) := rfl
      rw [key]
      convert hc using 1
      simp [vlasovField, position]
    have hp2 : HasDerivWithinAt (fun ρ : ℝ => position (Φ ρ 0 z')) (velocity (Φ r 0 z'))
        (Set.Icc 0 T) r := by
      have hc := (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivWithinAt r h2
      have key : (fun ρ : ℝ => position (Φ ρ 0 z'))
          = (ContinuousLinearMap.fst ℝ Pos Pos) ∘ (fun ρ : ℝ => Φ ρ 0 z') := rfl
      rw [key]
      convert hc using 1
      simp [vlasovField, position]
    exact hp1.sub hp2
  · intro r hr
    have h1 := (hΦ.characteristics.deriv r (hsub hr) 0 (hsub h0) z).mono hsub
    have h2 := (hΦ.characteristics.deriv r (hsub hr) 0 (hsub h0) z').mono hsub
    have hv1 : HasDerivWithinAt (fun ρ : ℝ => velocity (Φ ρ 0 z))
        (rieszField α f r (position (Φ r 0 z))) (Set.Icc 0 T) r := by
      have hc := (ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivWithinAt r h1
      have key : (fun ρ : ℝ => velocity (Φ ρ 0 z))
          = (ContinuousLinearMap.snd ℝ Pos Pos) ∘ (fun ρ : ℝ => Φ ρ 0 z) := rfl
      rw [key]
      convert hc using 1
      simp [vlasovField, position, velocity, rieszField]
    have hv2 : HasDerivWithinAt (fun ρ : ℝ => velocity (Φ ρ 0 z'))
        (rieszField α f r (position (Φ r 0 z'))) (Set.Icc 0 T) r := by
      have hc := (ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivWithinAt r h2
      have key : (fun ρ : ℝ => velocity (Φ ρ 0 z'))
          = (ContinuousLinearMap.snd ℝ Pos Pos) ∘ (fun ρ : ℝ => Φ ρ 0 z') := rfl
      rw [key]
      convert hc using 1
      simp [vlasovField, position, velocity, rieszField]
    exact hv1.sub hv2

set_option maxHeartbeats 750000 in
/-- Control of the time integral of the symmetrised regularised kernel. -/
theorem varSup_process_h1 {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseProfile α T f)
    (hα : IsRieszExponent α) (h2 : α < 2) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {Φ : ℝ → ℝ → Phase → Phase} (hΦ : IsVlasovFrame α T f Φ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ R : ℝ, 0 < R → R ≤ 1 →
      ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, ∀ z z' : Phase,
        |∫ r in s..t,
          (regularisedPulledBackKernel α χ R f Φ (kpProj 0 T r) z z' +
            regularisedPulledBackKernel α χ R f Φ (kpProj 0 T r) z' z)| ≤ B / R := by
  obtain ⟨Ls, hLs, hscore⟩ := hf.score_boundedLipschitz.lipschitz
  obtain ⟨Bs, hBs, hscoreB⟩ := pr_score_bound hf.toC2
  obtain ⟨Ce, hCe, hfieldB⟩ := varSup_h1_field hf hα hχ
  obtain ⟨L₀, _, hfield⟩ := hf.field_boundedLipschitz.lipschitz
  let L := max L₀ 1
  have hL : 0 < L := one_pos.trans_le (le_max_right _ _)
  let A := ((Nat.ceil (T * Real.sqrt (2 * L)) + 2 : ℕ) : ℝ) *
    max (12 * Real.sqrt L * T) 16
  have hA : 0 ≤ A := by
    dsimp [A]
    exact mul_nonneg (by positivity) ((by norm_num : (0 : ℝ) ≤ 16).trans (le_max_right _ _))
  let C := 2 * Bs * (1 + Ce)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hT := hf.hT
  let B := Ls * (T + 6 * A) + C * T
  refine ⟨B, by dsimp [B]; positivity, fun R hR hR₁ s hs t ht z z' => ?_⟩
  let kernel : ℝ → ℝ := fun r =>
    regularisedPulledBackKernel α χ R f Φ r z z' + regularisedPulledBackKernel α χ R f Φ r z' z
  change |∫ r in s..t, kernel (kpProj 0 T r)| ≤ B / R
  have hprof : Icc (0 : ℝ) T ⊆ profileTimeInterval T :=
    fun r hr => ⟨hr.1, hr.2.trans (by linarith)⟩
  let y : ℝ → Pos := fun r => position (Φ r 0 z) - position (Φ r 0 z')
  let W : ℝ → Pos := fun r => velocity (Φ r 0 z) - velocity (Φ r 0 z')
  let G : ℝ → Pos := fun r =>
    rieszField α f r (position (Φ r 0 z)) - rieszField α f r (position (Φ r 0 z'))
  obtain ⟨hy, hW⟩ := varSup_h1_relative hΦ hf.hT.le z z'
  have hG : ∀ r ∈ Icc (0 : ℝ) T, ‖G r‖ ≤ L * ‖y r‖ := by
    intro r hr
    have h := hfield r (hprof hr) (position (Φ r 0 z), (0 : Pos))
      (position (Φ r 0 z'), (0 : Pos))
    rw [m4_phaseDist_same_vel] at h
    exact (show ‖G r‖ ≤ L₀ * ‖y r‖ from h).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  let kin : ℝ → ℝ := fun r => ‖W r‖ * min (R⁻¹ ^ 2) (‖y r‖⁻¹ ^ 2)
  have hpoint : ∀ r ∈ Icc (0 : ℝ) T, |kernel r| ≤ Ls * (R⁻¹ + kin r) + C := by
    intro r hr
    let ψ := velocityScore f r (Φ r 0 z)
    let ψ' := velocityScore f r (Φ r 0 z')
    let K := regularisedKernel α χ R (y r)
    let E := regularisedRieszField α χ R f r (position (Φ r 0 z))
    let E' := regularisedRieszField α χ R f r (position (Φ r 0 z'))
    have hneg : position (Φ r 0 z') - position (Φ r 0 z) = -(y r) := by dsimp [y]; abel
    have heq : kernel r = ⟪ψ - ψ', K⟫_ℝ - ⟪ψ, E⟫_ℝ - ⟪ψ', E'⟫_ℝ := by
      dsimp only [kernel, regularisedPulledBackKernel, regularisedLinearisedKernel,
        regularisedForceKernel, ψ, ψ', K, E, E']
      rw [hneg, m4_regularisedKernel_neg hR]
      dsimp only [y]
      simp only [inner_sub_left, inner_sub_right, inner_neg_right]
      ring
    have hψ : ‖ψ‖ ≤ Bs := hscoreB r (hprof hr) _
    have hψ' : ‖ψ'‖ ≤ Bs := hscoreB r (hprof hr) _
    have hE : |⟪ψ, E⟫_ℝ| ≤ Bs * Ce := (abs_real_inner_le_norm _ _).trans
      (mul_le_mul hψ (hfieldB R hR r (hprof hr) _) (norm_nonneg _) hBs)
    have hE' : |⟪ψ', E'⟫_ℝ| ≤ Bs * Ce := (abs_real_inner_le_norm _ _).trans
      (mul_le_mul hψ' (hfieldB R hR r (hprof hr) _) (norm_nonneg _) hBs)
    have hmain : |⟪ψ - ψ', K⟫_ℝ| ≤ Ls * (R⁻¹ + kin r) + 2 * Bs := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      by_cases hnear : ‖y r‖ ≤ 1
      · have hdiff : ‖ψ - ψ'‖ ≤ Ls * (‖y r‖ + ‖W r‖) :=
          (hscore r (hprof hr) _ _).trans
            (mul_le_mul_of_nonneg_left (m4_phaseDist_le_add _ _) hLs)
        have hK := varSup_h1_kernel_near hα h2 hχ hR (y r) hnear
        calc
          _ ≤ Ls * (‖y r‖ + ‖W r‖) * min (R⁻¹ ^ 2) (‖y r‖⁻¹ ^ 2) :=
            mul_le_mul hdiff hK (norm_nonneg _) (by positivity)
          _ = Ls * (‖y r‖ * min (R⁻¹ ^ 2) (‖y r‖⁻¹ ^ 2) + kin r) := by dsimp [kin]; ring
          _ ≤ Ls * (R⁻¹ + kin r) :=
            mul_le_mul_of_nonneg_left (add_le_add (varSup_h1_dist_min (d := ‖y r‖) hR) le_rfl) hLs
          _ ≤ _ := le_add_of_nonneg_right (by positivity)
      · have hK : ‖K‖ ≤ 1 := (varSup_h1_norm_le hχ hR _).trans
          ((pr_norm_riesz_le hα _).trans (Real.rpow_le_one_of_one_le_of_nonpos
            (le_of_lt (lt_of_not_ge hnear)) (by linarith [hα.1])))
        have hd : ‖ψ - ψ'‖ ≤ 2 * Bs := (norm_sub_le _ _).trans (by linarith)
        calc
          _ ≤ 2 * Bs * 1 := mul_le_mul hd hK (norm_nonneg _) (by positivity)
          _ ≤ _ := by
            rw [mul_one]
            have hkin0 : 0 ≤ kin r :=
              mul_nonneg (norm_nonneg _) (le_min (by positivity) (by positivity))
            exact le_add_of_nonneg_left (mul_nonneg hLs (add_nonneg (inv_nonneg.mpr hR.le) hkin0))
    rw [heq]
    calc
      _ ≤ |⟪ψ - ψ', K⟫_ℝ| + |⟪ψ, E⟫_ℝ| + |⟪ψ', E'⟫_ℝ| := by
        have hfirst := abs_sub ⟪ψ - ψ', K⟫_ℝ ⟪ψ, E⟫_ℝ
        have hsecond := abs_sub (⟪ψ - ψ', K⟫_ℝ - ⟪ψ, E⟫_ℝ) ⟪ψ', E'⟫_ℝ
        linarith
      _ ≤ _ := by dsimp [C]; linarith
  have hordered : ∀ a ∈ Icc (0 : ℝ) T, ∀ b ∈ Icc (0 : ℝ) T,
      a ≤ b → |∫ r in a..b, kernel (kpProj 0 T r)| ≤ B / R := by
    intro a ha b hb hab
    have hsub : Icc a b ⊆ Icc (0 : ℝ) T := fun r hr =>
      ⟨ha.1.trans hr.1, hr.2.trans hb.2⟩
    have hproj : (∫ r in a..b, kernel (kpProj 0 T r)) = ∫ r in a..b, kernel r := by
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [uIcc_of_le hab] at hr
      exact congrArg kernel (kpProj_of_mem (hsub hr))
    rw [hproj]
    have hyc : ContinuousOn (fun r => ‖y r‖) (Icc a b) :=
      (show ContinuousOn y (Icc a b) from
        fun r hr => (hy r (hsub hr)).continuousWithinAt.mono hsub).norm
    have hWc : ContinuousOn (fun r => ‖W r‖) (Icc a b) :=
      (show ContinuousOn W (Icc a b) from
        fun r hr => (hW r (hsub hr)).continuousWithinAt.mono hsub).norm
    have harc := m4_arclen_ball (X := y) (V := W) (G := G) (T0 := T) (L := L)
      hL hf.hT hy hW hG ha.1 hb.2 hab
    have hkin : ∫ r in a..b, kin r ≤ 6 * A / R :=
      m4_kin_bound hR hA hab hyc hWc harc
    have hki : IntervalIntegrable kin volume a b := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hWc
      have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM a ⟨le_rfl, hab⟩)
      have hWm : AEStronglyMeasurable (fun r => ‖W r‖) (volume.restrict (Ioc a b)) :=
        (hWc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
      have hym : AEMeasurable (fun r => ‖y r‖) (volume.restrict (Ioc a b)) :=
        (hyc.mono Ioc_subset_Icc_self).aemeasurable measurableSet_Ioc
      have hk : Measurable (fun d : ℝ => min (R⁻¹ ^ 2) (d⁻¹ ^ 2)) :=
        measurable_const.min ((continuous_pow 2).measurable.comp measurable_id.inv)
      refine Integrable.of_bound (hWm.mul (hk.comp_aemeasurable hym).aestronglyMeasurable)
        (M * R⁻¹ ^ 2) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      have hmin : 0 ≤ min (R⁻¹ ^ 2) (‖y r‖⁻¹ ^ 2) := le_min (by positivity) (by positivity)
      have hMW : ‖W r‖ ≤ M := by simpa only [norm_norm] using hM r (Ioc_subset_Icc_self hr)
      change ‖‖W r‖ * min (R⁻¹ ^ 2) (‖y r‖⁻¹ ^ 2)‖ ≤ _
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) hmin)]
      exact mul_le_mul hMW (min_le_left _ _) hmin hM0
    have hbint : IntervalIntegrable kernel volume a b := by
      rw [← uIcc_of_le hab] at hsub
      exact (((rb_regPulled_continuousOn_time hα hf hχ hR hΦ z z').add
        (rb_regPulled_continuousOn_time hα hf hχ hR hΦ z' z)).mono (hsub.trans hprof)).intervalIntegrable
    let D := Ls * R⁻¹ + C
    have hD : 0 ≤ D := by dsimp [D]; positivity
    have hmon : (∫ r in a..b, |kernel r|) ≤ ∫ r in a..b, Ls * kin r + D := by
      refine intervalIntegral.integral_mono_on hab hbint.abs
        ((hki.const_mul Ls).add intervalIntegrable_const) fun r hr => ?_
      have hp := hpoint r (hsub hr)
      dsimp [D]
      linarith only [hp, mul_add Ls R⁻¹ (kin r)]
    have htime : b - a ≤ T := by linarith [ha.1, hb.2]
    have hTR : T ≤ T / R := (le_div_iff₀ hR).2 (by nlinarith [hf.hT])
    calc
      |∫ r in a..b, kernel r| ≤ ∫ r in a..b, |kernel r| :=
        intervalIntegral.abs_integral_le_integral_abs hab
      _ ≤ _ := hmon
      _ = Ls * (∫ r in a..b, kin r) + D * (b - a) := by
        rw [intervalIntegral.integral_add (hki.const_mul Ls) intervalIntegrable_const,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul, mul_comm (b - a)]
      _ ≤ Ls * (6 * A / R) + D * T :=
        add_le_add (mul_le_mul_of_nonneg_left hkin hLs) (mul_le_mul_of_nonneg_left htime hD)
      _ = Ls * (6 * A / R) + Ls * T / R + C * T := by dsimp [D]; ring
      _ ≤ Ls * (6 * A / R) + Ls * T / R + C * (T / R) := by gcongr
      _ = B / R := by dsimp [B]; ring
  rcases le_total s t with hst | hts
  · exact hordered s hs t ht hst
  · rw [intervalIntegral.integral_symm t s, abs_neg]
    exact hordered t ht s hs hts

end RieszChaos.ProofsB
