module
public import RieszChaos.ProofsB.ECM1Kin
public import RieszChaos.ProofsB.ECM1OperatorsWeak
public import RieszChaos.ProofsB.ECM1UniformOpNorm

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false
set_option maxHeartbeats 790000

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology Interval InnerProduct InnerProductSpace ENNReal NNReal

namespace RieszChaos.ProofsB.M6

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB

/-- `phaseDist` of two phase points with equal velocities is the position distance. -/
lemma m4_phaseDist_same_vel (x₁ x₂ v : Pos) :
    phaseDist (x₁, v) (x₂, v) = ‖x₁ - x₂‖ := by
  rw [phaseDist, phaseNorm, phaseNormSq]
  have hsub : (x₁, v) - (x₂, v) = (x₁ - x₂, (0 : Pos)) := by
    ext <;> simp
  rw [hsub]
  simp [Real.sqrt_sq (norm_nonneg (x₁ - x₂))]

/-- `phaseDist` is bounded by the sum of the coordinate distances. -/
lemma m4_phaseDist_le_add (z z' : Phase) :
    phaseDist z z' ≤ ‖position z - position z'‖ + ‖velocity z - velocity z'‖ := by
  rw [phaseDist, phaseNorm, phaseNormSq]
  have h1 : 0 ≤ ‖position z - position z'‖ := norm_nonneg _
  have h2 : 0 ≤ ‖velocity z - velocity z'‖ := norm_nonneg _
  have hsub1 : (z - z').1 = position z - position z' := rfl
  have hsub2 : (z - z').2 = velocity z - velocity z' := rfl
  rw [hsub1, hsub2]
  have hsq : ‖position z - position z'‖ ^ 2 + ‖velocity z - velocity z'‖ ^ 2 ≤
      (‖position z - position z'‖ + ‖velocity z - velocity z'‖) ^ 2 := by
    nlinarith [mul_nonneg h1 h2]
  have := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (by positivity)] at this

/-- Oddness of the regularised kernel. -/
lemma m4_regularisedKernel_neg {α R : ℝ} {χ : ℝ → ℝ} (hR : 0 < R) (y : Pos) :
    regularisedKernel α χ R (-y) = - regularisedKernel α χ R y := by
  rw [regularisedKernel_of_pos hR, regularisedKernel_of_pos hR, rieszKernel_neg,
    norm_neg, smul_neg]

/-- Pointwise norm bound `‖K^R(y)‖ ≤ min(R⁻², ‖y‖⁻²)`. -/
lemma m4_regKernel_min_bound {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R)
    (y : Pos) :
    ‖regularisedKernel 2 χ R y‖ ≤ min (R⁻¹ ^ 2) (‖y‖⁻¹ ^ 2) := by
  by_cases hy : ‖y‖ ≤ R
  · have h1 : χ (‖y‖ / R) = 1 :=
      hχ.eq_one _ (div_nonneg (norm_nonneg _) hR.le) ((div_le_one hR).2 hy)
    have h0 : regularisedKernel 2 χ R y = 0 := by
      rw [regularisedKernel_of_pos hR, h1, sub_self, zero_smul]
    rw [h0, norm_zero]
    exact le_min (by positivity) (by positivity)
  · push_neg at hy
    have hpos : 0 < ‖y‖ := lt_trans hR hy
    have hχ0 : 0 ≤ χ (‖y‖ / R) := by
      by_cases h2 : 2 ≤ ‖y‖ / R
      · rw [hχ.eq_zero _ h2]
      · have := hχ.mono (div_nonneg (norm_nonneg y) hR.le) (not_le.1 h2).le
        rwa [hχ.eq_zero 2 le_rfl] at this
    have hχ1 : χ (‖y‖ / R) ≤ 1 := by
      have := hχ.mono (le_refl (0 : ℝ)) (div_nonneg (norm_nonneg y) hR.le)
      rwa [hχ.eq_one 0 le_rfl zero_le_one] at this
    have hχle1 : |1 - χ (‖y‖ / R)| ≤ 1 := by
      rw [abs_of_nonneg (by linarith)]
      linarith
    have hK : ‖regularisedKernel 2 χ R y‖ = |1 - χ (‖y‖ / R)| * ‖rieszKernel 2 y‖ := by
      rw [regularisedKernel_of_pos hR, norm_smul, Real.norm_eq_abs]
    have hKle : ‖rieszKernel 2 y‖ ≤ ‖y‖⁻¹ ^ 2 := by
      have h := pr_norm_riesz_le (⟨by norm_num, by norm_num⟩ : IsRieszExponent (2 : ℝ)) y
      have hpow : ‖y‖ ^ (-(2 : ℝ)) = ‖y‖⁻¹ ^ 2 := by
        rw [Real.rpow_neg hpos.le]
        have h2 : ‖y‖ ^ (2 : ℝ) = ‖y‖ ^ 2 := Real.rpow_two ‖y‖
        rw [h2, inv_pow]
      rwa [hpow] at h
    have hmin : min (R⁻¹ ^ 2) (‖y‖⁻¹ ^ 2) = ‖y‖⁻¹ ^ 2 := by
      apply min_eq_right
      exact pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _)) (inv_anti₀ hR hy.le) 2
    rw [hK, hmin]
    calc |1 - χ (‖y‖ / R)| * ‖rieszKernel 2 y‖
        ≤ 1 * ‖y‖⁻¹ ^ 2 := by
          exact mul_le_mul hχle1 hKle (norm_nonneg _) (by norm_num)
      _ = ‖y‖⁻¹ ^ 2 := one_mul _

/-- Derivatives of the relative position and velocity along the exact flow. -/
lemma m4_relFlow_hasDeriv {T0 : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsSoftVlasovFrameOn T0 f Φ) (hT0 : 0 ≤ T0) (z z' : Phase) :
    (∀ r ∈ Set.Icc 0 T0, HasDerivWithinAt
        (fun r => position (Φ r 0 z) - position (Φ r 0 z'))
        (velocity (Φ r 0 z) - velocity (Φ r 0 z')) (Set.Icc 0 T0) r) ∧
    (∀ r ∈ Set.Icc 0 T0, HasDerivWithinAt
        (fun r => velocity (Φ r 0 z) - velocity (Φ r 0 z'))
        (rieszField 2 f r (position (Φ r 0 z)) - rieszField 2 f r (position (Φ r 0 z')))
        (Set.Icc 0 T0) r) := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) T0 := ⟨le_rfl, hT0⟩
  constructor
  · intro r hr
    have h1 := hΦ.deriv r hr 0 h0 z
    have h2 := hΦ.deriv r hr 0 h0 z'
    have hp1 : HasDerivWithinAt (fun ρ : ℝ => position (Φ ρ 0 z)) (velocity (Φ r 0 z))
        (Set.Icc 0 T0) r := by
      have hc := (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivWithinAt r h1
      have key : (fun ρ : ℝ => position (Φ ρ 0 z))
          = (ContinuousLinearMap.fst ℝ Pos Pos) ∘ (fun ρ : ℝ => Φ ρ 0 z) := rfl
      rw [key]
      convert hc using 1
      simp [vlasovField, position]
    have hp2 : HasDerivWithinAt (fun ρ : ℝ => position (Φ ρ 0 z')) (velocity (Φ r 0 z'))
        (Set.Icc 0 T0) r := by
      have hc := (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivWithinAt r h2
      have key : (fun ρ : ℝ => position (Φ ρ 0 z'))
          = (ContinuousLinearMap.fst ℝ Pos Pos) ∘ (fun ρ : ℝ => Φ ρ 0 z') := rfl
      rw [key]
      convert hc using 1
      simp [vlasovField, position]
    exact hp1.sub hp2
  · intro r hr
    have h1 := hΦ.deriv r hr 0 h0 z
    have h2 := hΦ.deriv r hr 0 h0 z'
    have hv1 : HasDerivWithinAt (fun ρ : ℝ => velocity (Φ ρ 0 z))
        (rieszField 2 f r (position (Φ r 0 z))) (Set.Icc 0 T0) r := by
      have hc := (ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivWithinAt r h1
      have key : (fun ρ : ℝ => velocity (Φ ρ 0 z))
          = (ContinuousLinearMap.snd ℝ Pos Pos) ∘ (fun ρ : ℝ => Φ ρ 0 z) := rfl
      rw [key]
      convert hc using 1
      simp [vlasovField, position, velocity, rieszField]
    have hv2 : HasDerivWithinAt (fun ρ : ℝ => velocity (Φ ρ 0 z'))
        (rieszField 2 f r (position (Φ r 0 z'))) (Set.Icc 0 T0) r := by
      have hc := (ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivWithinAt r h2
      have key : (fun ρ : ℝ => velocity (Φ ρ 0 z'))
          = (ContinuousLinearMap.snd ℝ Pos Pos) ∘ (fun ρ : ℝ => Φ ρ 0 z') := rfl
      rw [key]
      convert hc using 1
      simp [vlasovField, position, velocity, rieszField]
    exact hv1.sub hv2

/-- **(H1)** Uniform `1/R` bound on the time integral of the symmetrised regularised
pulled-back kernel. -/
theorem m4_H1 {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (hb : ExactCoulombBase σ T0 χ f)
    {Φ : ℝ → ℝ → Phase → Phase} (hΦ : IsSoftVlasovFrameOn T0 f Φ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ N : ℕ, 1 ≤ N →
      ∀ s ∈ softTimeInterval T0, ∀ t ∈ softTimeInterval T0, ∀ z z' : Phase,
        |∫ r in s..t,
          (regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f Φ (kpProj 0 T0 r) z z'
            + regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f Φ (kpProj 0 T0 r) z' z)| ≤
          B / softCutoffScale σ N := by
  classical
  have hf : SoftProfileCoulomb T0 f := hb.limiting
  have hT0 : 0 < T0 := hb.hT0
  have hχ : SmoothCutoff χ := hb.cutoff
  have hσ0 : 0 < σ := hb.hσ0
  have hΦf : SoftVlasovFrameFields T0 f Φ := m6_frameFields hΦ
  obtain ⟨Lψ, hLψ0, hLψ⟩ := hf.score_boundedLipschitz.lipschitz
  obtain ⟨Bsc, hBsc0, hBsc⟩ := ecm1_score_bound hf
  obtain ⟨CE, hCE0, hCE⟩ := ecm1_regField_bound hf hT0 hχ
  obtain ⟨L0, hL00, hL0⟩ := hf.field_boundedLipschitz.lipschitz
  set L : ℝ := max L0 1 with hLdef
  have hL1 : 0 < L := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hLge : L0 ≤ L := le_max_left _ _
  set Carc0 : ℝ := ((Nat.ceil (T0 * Real.sqrt (2 * L)) + 2 : ℕ) : ℝ) *
    max (12 * Real.sqrt L * T0) 16 with hCarcdef
  have hCarc0nn : 0 ≤ Carc0 := by
    rw [hCarcdef]
    have h1 : 0 ≤ (Nat.ceil (T0 * Real.sqrt (2 * L)) + 2 : ℕ) := by positivity
    have h2 : 0 ≤ max (12 * Real.sqrt L * T0) 16 := le_trans (by norm_num) (le_max_right _ _)
    exact mul_nonneg (by exact_mod_cast h1) h2
  set Cfin : ℝ := Lψ * (T0 + 6 * Carc0) + 2 * Bsc * CE * T0 with hCfindef
  have hCfin0 : 0 ≤ Cfin := by
    rw [hCfindef]
    positivity
  refine ⟨Cfin, hCfin0, fun N hN s hs t ht z z' => ?_⟩
  have hR : 0 < softCutoffScale σ N := softCutoffScale_pos (σ := σ) (by omega)
  have hR1 : softCutoffScale σ N ≤ 1 := by
    rcases Nat.eq_or_lt_of_le hN with h | h
    · rw [← h]; exact le_of_eq (softCutoffScale_one σ)
    · exact le_of_lt (softCutoffScale_lt_one hσ0 h)
  -- main case `s ≤ t`
  have hst_bound : ∀ (s t : ℝ), s ∈ softTimeInterval T0 → t ∈ softTimeInterval T0 →
      s ≤ t → ∀ (z z' : Phase),
      |∫ r in s..t,
        (regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f Φ (kpProj 0 T0 r) z z'
          + regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f Φ (kpProj 0 T0 r) z' z)| ≤
        Cfin / softCutoffScale σ N := by
    intro s t hs ht hst z z'
    have hgoal_eq : (∫ r in s..t,
        (regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f Φ (kpProj 0 T0 r) z z'
          + regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f Φ (kpProj 0 T0 r) z' z))
        = ∫ r in s..t,
          (regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f Φ r z z'
            + regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f Φ r z' z) := by
      refine intervalIntegral.integral_congr (fun r hr => ?_)
      rw [Set.uIcc_of_le hst] at hr
      exact congrArg (fun t => (regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f Φ t z z'
        + regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f Φ t z' z))
        (kpProj_of_mem (a := 0) (b := T0) ⟨le_trans hs.1 hr.1, le_trans hr.2 ht.2⟩)
    rw [hgoal_eq]
    have hsub0 : Set.Icc s t ⊆ Set.Icc 0 T0 := fun r hr =>
      ⟨le_trans hs.1 hr.1, le_trans hr.2 ht.2⟩
    let y : ℝ → Pos := fun r => position (Φ r 0 z) - position (Φ r 0 z')
    let W : ℝ → Pos := fun r => velocity (Φ r 0 z) - velocity (Φ r 0 z')
    let G : ℝ → Pos := fun r =>
      rieszField 2 f r (position (Φ r 0 z)) - rieszField 2 f r (position (Φ r 0 z'))
    obtain ⟨hXd, hVd⟩ := m4_relFlow_hasDeriv hΦ hT0.le z z'
    have hXd' : ∀ r ∈ Set.Icc 0 T0, HasDerivWithinAt y (W r) (Set.Icc 0 T0) r := hXd
    have hVd' : ∀ r ∈ Set.Icc 0 T0, HasDerivWithinAt W (G r) (Set.Icc 0 T0) r := hVd
    have hGbound : ∀ r ∈ Set.Icc 0 T0, ‖G r‖ ≤ L * ‖y r‖ := by
      intro r hr
      have h := hL0 r hr ((position (Φ r 0 z), (0 : Pos))) ((position (Φ r 0 z'), (0 : Pos)))
      have hpd : phaseDist ((position (Φ r 0 z), (0 : Pos)) : Phase)
          ((position (Φ r 0 z'), (0 : Pos)) : Phase) = ‖y r‖ := by
        simpa [y] using m4_phaseDist_same_vel (position (Φ r 0 z)) (position (Φ r 0 z')) (0 : Pos)
      have h' : ‖rieszField 2 f r (position (Φ r 0 z)) -
            rieszField 2 f r (position (Φ r 0 z'))‖ ≤ L0 * ‖y r‖ := by
        have hh := h
        simp only [kernelRieszField, rieszField, position] at hh
        have hpdd : phaseDist ((Φ r 0 z).1, (0 : Pos)) ((Φ r 0 z').1, (0 : Pos))
            = ‖(Φ r 0 z).1 - (Φ r 0 z').1‖ := m4_phaseDist_same_vel _ _ _
        rw [hpdd] at hh
        simpa [y, rieszField, position] using hh
      exact h'.trans (mul_le_mul_of_nonneg_right hLge (norm_nonneg _))
    have hycont : ContinuousOn y (Set.Icc s t) := fun r hr =>
      (hXd' r (hsub0 hr)).continuousWithinAt.mono hsub0
    have hWcont : ContinuousOn W (Set.Icc s t) := fun r hr =>
      (hVd' r (hsub0 hr)).continuousWithinAt.mono hsub0
    have hyc : ContinuousOn (fun r => ‖y r‖) (Set.Icc s t) := hycont.norm
    have hWc : ContinuousOn (fun r => ‖W r‖) (Set.Icc s t) := hWcont.norm
    have harc := m4_arclen_ball (X := y) (V := W) (G := G) (T0 := T0) (L := L)
      hL1 hT0 hXd' hVd' hGbound hs.1 ht.2 hst
    have hkin := m4_kin_bound (y := y) (W := W) (R := softCutoffScale σ N)
      (Carc := Carc0) (s := s) (t := t) hR hCarc0nn hst hyc hWc harc
    -- pointwise decomposition and bound
    let R : ℝ := softCutoffScale σ N
    have hb_point : ∀ r ∈ Set.Icc 0 T0,
        |regularisedPulledBackKernel 2 χ R f Φ r z z'
          + regularisedPulledBackKernel 2 χ R f Φ r z' z| ≤
        Lψ * (‖y r‖ + ‖W r‖) * min (R⁻¹ ^ 2) (‖y r‖⁻¹ ^ 2) + 2 * Bsc * CE := by
      intro r hr
      set ψz : Pos := velocityScore f r (Φ r 0 z) with hψz
      set ψz' : Pos := velocityScore f r (Φ r 0 z') with hψz'
      set KRv : Pos := regularisedKernel 2 χ R (position (Φ r 0 z) - position (Φ r 0 z'))
        with hKRv
      set Ez : Pos := regularisedRieszField 2 χ R f r (position (Φ r 0 z)) with hEz
      set Ez' : Pos := regularisedRieszField 2 χ R f r (position (Φ r 0 z')) with hEz'
      have hKxzz' : regularisedPulledBackKernel 2 χ R f Φ r z z'
          = ⟪ψz, KRv - Ez⟫_ℝ := by
        simp only [regularisedPulledBackKernel, regularisedLinearisedKernel,
          regularisedForceKernel, hψz, hKRv, hEz]
      have hodd : regularisedKernel 2 χ R (position (Φ r 0 z') - position (Φ r 0 z))
          = - KRv := by
        have hneg : position (Φ r 0 z') - position (Φ r 0 z)
            = -(position (Φ r 0 z) - position (Φ r 0 z')) := by abel
        rw [hneg, m4_regularisedKernel_neg hR, hKRv]
      have hKxz'z : regularisedPulledBackKernel 2 χ R f Φ r z' z
          = ⟪ψz', -KRv - Ez'⟫_ℝ := by
        simp only [regularisedPulledBackKernel, regularisedLinearisedKernel,
          regularisedForceKernel, hψz', hKRv, hEz']
        rw [hodd]
      have hsum : regularisedPulledBackKernel 2 χ R f Φ r z z'
          + regularisedPulledBackKernel 2 χ R f Φ r z' z
          = ⟪ψz - ψz', KRv⟫_ℝ - ⟪ψz, Ez⟫_ℝ - ⟪ψz', Ez'⟫_ℝ := by
        rw [hKxzz', hKxz'z]
        simp only [inner_sub_right, inner_sub_left, inner_neg_right]
        ring
      rw [hsum]
      have hA : |⟪ψz - ψz', KRv⟫_ℝ| ≤
          Lψ * (‖y r‖ + ‖W r‖) * min (R⁻¹ ^ 2) (‖y r‖⁻¹ ^ 2) := by
        refine (abs_real_inner_le_norm _ _).trans ?_
        have h1 : ‖ψz - ψz'‖ ≤ Lψ * phaseDist (Φ r 0 z) (Φ r 0 z') := by
          simpa [hψz, hψz'] using hLψ r hr (Φ r 0 z) (Φ r 0 z')
        have h2 : phaseDist (Φ r 0 z) (Φ r 0 z') ≤ ‖y r‖ + ‖W r‖ := by
          have := m4_phaseDist_le_add (Φ r 0 z) (Φ r 0 z')
          simpa [y, W] using this
        have h3 : ‖KRv‖ ≤ min (R⁻¹ ^ 2) (‖y r‖⁻¹ ^ 2) := by
          have hK := m4_regKernel_min_bound hχ hR
            (position (Φ r 0 z) - position (Φ r 0 z'))
          simpa [hKRv, y] using hK
        have h4 : Lψ * phaseDist (Φ r 0 z) (Φ r 0 z') ≤ Lψ * (‖y r‖ + ‖W r‖) :=
          mul_le_mul_of_nonneg_left h2 hLψ0
        have hnn : 0 ≤ Lψ * (‖y r‖ + ‖W r‖) := mul_nonneg hLψ0 (by positivity)
        exact mul_le_mul (h1.trans h4) h3 (norm_nonneg _) hnn
      have hB1 : |⟪ψz, Ez⟫_ℝ| ≤ Bsc * CE := by
        refine (abs_real_inner_le_norm _ _).trans ?_
        have h1 : ‖ψz‖ ≤ Bsc := by simpa [hψz] using hBsc r hr (Φ r 0 z)
        have h2 : ‖Ez‖ ≤ CE := by simpa [hEz] using hCE R r hr (position (Φ r 0 z))
        exact mul_le_mul h1 h2 (norm_nonneg _) hBsc0
      have hB2 : |⟪ψz', Ez'⟫_ℝ| ≤ Bsc * CE := by
        refine (abs_real_inner_le_norm _ _).trans ?_
        have h1 : ‖ψz'‖ ≤ Bsc := by simpa [hψz'] using hBsc r hr (Φ r 0 z')
        have h2 : ‖Ez'‖ ≤ CE := by simpa [hEz'] using hCE R r hr (position (Φ r 0 z'))
        exact mul_le_mul h1 h2 (norm_nonneg _) hBsc0
      have htri : |⟪ψz - ψz', KRv⟫_ℝ - ⟪ψz, Ez⟫_ℝ - ⟪ψz', Ez'⟫_ℝ| ≤
          |⟪ψz - ψz', KRv⟫_ℝ| + |⟪ψz, Ez⟫_ℝ| + |⟪ψz', Ez'⟫_ℝ| := by
        have h1 := abs_sub (⟪ψz - ψz', KRv⟫_ℝ - ⟪ψz, Ez⟫_ℝ) ⟪ψz', Ez'⟫_ℝ
        have h2 := abs_sub (⟪ψz - ψz', KRv⟫_ℝ) ⟪ψz, Ez⟫_ℝ
        linarith
      calc |⟪ψz - ψz', KRv⟫_ℝ - ⟪ψz, Ez⟫_ℝ - ⟪ψz', Ez'⟫_ℝ|
          ≤ |⟪ψz - ψz', KRv⟫_ℝ| + |⟪ψz, Ez⟫_ℝ| + |⟪ψz', Ez'⟫_ℝ| := htri
        _ ≤ Lψ * (‖y r‖ + ‖W r‖) * min (R⁻¹ ^ 2) (‖y r‖⁻¹ ^ 2) + Bsc * CE + Bsc * CE := by
            linarith
        _ = Lψ * (‖y r‖ + ‖W r‖) * min (R⁻¹ ^ 2) (‖y r‖⁻¹ ^ 2) + 2 * Bsc * CE := by ring
    -- integrability and integral bounds
    have hKint : ∀ z0 z1 : Phase,
        IntervalIntegrable (fun r => regularisedPulledBackKernel 2 χ R f Φ r z0 z1) volume s t := by
      intro z0 z1
      have h1 := ecm1_regPulled_continuousOn_time hf hΦf hT0 hχ hR z0 z1
      have h2 : ContinuousOn (fun r : ℝ => regularisedPulledBackKernel 2 χ R f Φ r z0 z1)
          (Set.Icc s t) := h1.mono hsub0
      rw [← Set.uIcc_of_le hst] at h2
      exact h2.intervalIntegrable
    let b : ℝ → ℝ := fun r =>
      regularisedPulledBackKernel 2 χ R f Φ r z z'
        + regularisedPulledBackKernel 2 χ R f Φ r z' z
    have hb_int : IntervalIntegrable b volume s t := (hKint z z').add (hKint z' z)
    -- bound on ‖W‖
    obtain ⟨MW, hMW⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (f := fun r => ‖W r‖) hWc
    have hWle : ∀ r ∈ Set.Icc s t, ‖W r‖ ≤ MW := fun r hr => by
      have h := hMW r hr
      rwa [norm_norm] at h
    have hMW0 : 0 ≤ MW := by
      have h := hMW s ⟨le_rfl, hst⟩
      simp only [norm_norm] at h
      exact le_trans (norm_nonneg _) h
    -- the two nonnegative parts of the kinematic majorant
    have hyc_asm : AEStronglyMeasurable (fun r => ‖y r‖) (volume.restrict (Set.Ioc s t)) :=
      (hyc.mono (fun x (hx : x ∈ Set.Ioc s t) =>
        (⟨le_of_lt hx.1, hx.2⟩ : x ∈ Set.Icc s t))).aestronglyMeasurable measurableSet_Ioc
    have hWc_asm : AEStronglyMeasurable (fun r => ‖W r‖) (volume.restrict (Set.Ioc s t)) :=
      (hWc.mono (fun x (hx : x ∈ Set.Ioc s t) =>
        (⟨le_of_lt hx.1, hx.2⟩ : x ∈ Set.Icc s t))).aestronglyMeasurable measurableSet_Ioc
    have hmin_asm : AEStronglyMeasurable
        (fun r => min (R⁻¹ ^ 2) (‖y r‖⁻¹ ^ 2)) (volume.restrict (Set.Ioc s t)) := by
      have hm1 : Measurable (fun t : ℝ => t⁻¹) := measurable_id.inv
      have hφ : Measurable (fun t : ℝ => min (R⁻¹ ^ 2) (t⁻¹ ^ 2)) := by
        have h2 : Measurable (fun t : ℝ => t⁻¹ ^ 2) :=
          (continuous_pow 2).measurable.comp hm1
        exact measurable_const.min h2
      exact AEMeasurable.aestronglyMeasurable (hφ.comp_aemeasurable hyc_asm.aemeasurable)
    have hmin0 : ∀ r, 0 ≤ min (R⁻¹ ^ 2) (‖y r‖⁻¹ ^ 2) := fun r =>
      le_min (by positivity) (by positivity)
    have hint1 : IntervalIntegrable
        (fun r => ‖y r‖ * min (R⁻¹ ^ 2) (‖y r‖⁻¹ ^ 2)) volume s t := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hst]
      refine Integrable.of_bound (hyc_asm.mul hmin_asm) (R⁻¹) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      have hmem : r ∈ Set.Icc 0 T0 := hsub0 ⟨le_of_lt hr.1, hr.2⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (hmin0 r))]
      by_cases hle : ‖y r‖ ≤ R
      · have h1 : ‖y r‖ * min (R⁻¹ ^ 2) (‖y r‖⁻¹ ^ 2) ≤ R * R⁻¹ ^ 2 :=
          mul_le_mul hle (min_le_left _ _) (hmin0 r) hR.le
        refine h1.trans ?_
        have he : R * R⁻¹ ^ 2 = R⁻¹ := by field_simp
        exact he.le
      · push_neg at hle
        have hmin : min (R⁻¹ ^ 2) (‖y r‖⁻¹ ^ 2) = ‖y r‖⁻¹ ^ 2 := by
          apply min_eq_right
          exact pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _)) (inv_anti₀ hR hle.le) 2
        rw [hmin]
        have hpos : 0 < ‖y r‖ := lt_trans hR hle
        have heq : ‖y r‖ * ‖y r‖⁻¹ ^ 2 = ‖y r‖⁻¹ := by
          field_simp
        rw [heq]
        exact inv_anti₀ hR hle.le
    have hint2 : IntervalIntegrable
        (fun r => ‖W r‖ * min (R⁻¹ ^ 2) (‖y r‖⁻¹ ^ 2)) volume s t := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hst]
      refine Integrable.of_bound (hWc_asm.mul hmin_asm) (MW * R⁻¹ ^ 2) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      have hrmem : r ∈ Set.Icc s t := ⟨le_of_lt hr.1, hr.2⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (hmin0 r))]
      exact mul_le_mul (hWle r hrmem) (min_le_left _ _) (hmin0 r) hMW0
    -- integrability of the combined majorant
    have hintC : IntervalIntegrable
        (fun r => Lψ * ((‖y r‖ + ‖W r‖) * min (R⁻¹ ^ 2) (‖y r‖⁻¹ ^ 2)) + 2 * Bsc * CE)
        volume s t := by
      have h12 := (hint1.add hint2).const_mul Lψ
      have hconst : IntervalIntegrable (fun _ : ℝ => 2 * Bsc * CE) volume s t :=
        intervalIntegrable_const
      have := h12.add hconst
      have heq : (fun r : ℝ => Lψ * ((‖y r‖ + ‖W r‖) * min (R⁻¹ ^ 2) (‖y r‖⁻¹ ^ 2))
            + 2 * Bsc * CE)
          = fun r : ℝ => Lψ * (‖y r‖ * min (R⁻¹ ^ 2) (‖y r‖⁻¹ ^ 2)
              + ‖W r‖ * min (R⁻¹ ^ 2) (‖y r‖⁻¹ ^ 2)) + 2 * Bsc * CE := by
        funext r; ring
      rw [heq]; exact this
    have habs_int : IntervalIntegrable (fun r => |b r|) volume s t := hb_int.abs
    have hmono_abs : |∫ r in s..t, b r| ≤ ∫ r in s..t, |b r| :=
      intervalIntegral.abs_integral_le_integral_abs hst
    have hmono_int : ∫ r in s..t, |b r| ≤
        ∫ r in s..t,
          (Lψ * ((‖y r‖ + ‖W r‖) * min (R⁻¹ ^ 2) (‖y r‖⁻¹ ^ 2)) + 2 * Bsc * CE) := by
      refine intervalIntegral.integral_mono_on hst habs_int hintC (fun r hr => ?_)
      have hmem : r ∈ Set.Icc 0 T0 := hsub0 hr
      simpa [b, mul_assoc] using hb_point r hmem
    -- evaluate the majorant integral
    have hint_eq : ∫ r in s..t,
          (Lψ * ((‖y r‖ + ‖W r‖) * min (R⁻¹ ^ 2) (‖y r‖⁻¹ ^ 2)) + 2 * Bsc * CE)
        = Lψ * ((∫ r in s..t, ‖y r‖ * min (R⁻¹ ^ 2) (‖y r‖⁻¹ ^ 2))
            + (∫ r in s..t, ‖W r‖ * min (R⁻¹ ^ 2) (‖y r‖⁻¹ ^ 2)))
          + (2 * Bsc * CE) * (t - s) := by
      have h12 : ∫ r in s..t, ((‖y r‖ + ‖W r‖) * min (R⁻¹ ^ 2) (‖y r‖⁻¹ ^ 2))
          = (∫ r in s..t, ‖y r‖ * min (R⁻¹ ^ 2) (‖y r‖⁻¹ ^ 2))
            + (∫ r in s..t, ‖W r‖ * min (R⁻¹ ^ 2) (‖y r‖⁻¹ ^ 2)) := by
        have heq : (fun r : ℝ => (‖y r‖ + ‖W r‖) * min (R⁻¹ ^ 2) (‖y r‖⁻¹ ^ 2))
            = fun r : ℝ => ‖y r‖ * min (R⁻¹ ^ 2) (‖y r‖⁻¹ ^ 2)
                + ‖W r‖ * min (R⁻¹ ^ 2) (‖y r‖⁻¹ ^ 2) := by
          funext r; ring
        rw [heq, intervalIntegral.integral_add hint1 hint2]
      have h1 : ∫ r in s..t, Lψ * ((‖y r‖ + ‖W r‖) * min (R⁻¹ ^ 2) (‖y r‖⁻¹ ^ 2))
          = Lψ * ∫ r in s..t, ((‖y r‖ + ‖W r‖) * min (R⁻¹ ^ 2) (‖y r‖⁻¹ ^ 2)) :=
        intervalIntegral.integral_const_mul Lψ _
      have h2 : ∫ r in s..t, (2 * Bsc * CE : ℝ) = (2 * Bsc * CE) * (t - s) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      have hL12 : IntervalIntegrable
          (fun r : ℝ => Lψ * ((‖y r‖ + ‖W r‖) * min (R⁻¹ ^ 2) (‖y r‖⁻¹ ^ 2))) volume s t := by
        have hfun12 : (fun r : ℝ => Lψ * ((‖y r‖ + ‖W r‖) * min (R⁻¹ ^ 2) (‖y r‖⁻¹ ^ 2)))
            = fun r : ℝ => Lψ * (‖y r‖ * min (R⁻¹ ^ 2) (‖y r‖⁻¹ ^ 2)
                + ‖W r‖ * min (R⁻¹ ^ 2) (‖y r‖⁻¹ ^ 2)) := by
          funext r; ring
        rw [hfun12]
        exact (hint1.add hint2).const_mul Lψ
      have hA := intervalIntegral.integral_add
        (f := fun r : ℝ => Lψ * ((‖y r‖ + ‖W r‖) * min (R⁻¹ ^ 2) (‖y r‖⁻¹ ^ 2)))
        (g := fun _ : ℝ => 2 * Bsc * CE) (μ := volume) (a := s) (b := t)
        hL12 intervalIntegrable_const
      rw [hA, h1, h2, h12]
    -- bounds on the two parts
    have hy_part : ∫ r in s..t, ‖y r‖ * min (R⁻¹ ^ 2) (‖y r‖⁻¹ ^ 2) ≤ T0 / R := by
      have h1 : ∫ r in s..t, ‖y r‖ * min (R⁻¹ ^ 2) (‖y r‖⁻¹ ^ 2) ≤ ∫ r in s..t, (R⁻¹) := by
        refine intervalIntegral.integral_mono_on hst hint1 intervalIntegrable_const (fun r hr => ?_)
        have hmem : r ∈ Set.Icc 0 T0 := hsub0 hr
        by_cases hle : ‖y r‖ ≤ R
        · have h1 : ‖y r‖ * min (R⁻¹ ^ 2) (‖y r‖⁻¹ ^ 2) ≤ R * R⁻¹ ^ 2 :=
            mul_le_mul hle (min_le_left _ _) (hmin0 r) hR.le
          refine h1.trans ?_
          have he : R * R⁻¹ ^ 2 = R⁻¹ := by field_simp
          exact he.le
        · push_neg at hle
          have hmin : min (R⁻¹ ^ 2) (‖y r‖⁻¹ ^ 2) = ‖y r‖⁻¹ ^ 2 := by
            apply min_eq_right
            exact pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _)) (inv_anti₀ hR hle.le) 2
          rw [hmin]
          have heq : ‖y r‖ * ‖y r‖⁻¹ ^ 2 = ‖y r‖⁻¹ := by field_simp
          rw [heq]
          exact inv_anti₀ hR hle.le
      rw [intervalIntegral.integral_const, smul_eq_mul] at h1
      refine h1.trans ?_
      have hlen : t - s ≤ T0 := by linarith [hs.1, ht.2]
      have hRinv : 0 ≤ R⁻¹ := by positivity
      calc (t - s) * R⁻¹ ≤ T0 * R⁻¹ := mul_le_mul_of_nonneg_right hlen hRinv
        _ = T0 / R := by ring
    have hkin' : ∫ r in s..t, ‖W r‖ * min (R⁻¹ ^ 2) (‖y r‖⁻¹ ^ 2) ≤ 6 * Carc0 / R := hkin
    -- final assembly
    have hstep1 := hmono_abs.trans (hmono_int.trans (le_of_eq hint_eq))
    have hstep2 : Lψ * ((∫ r in s..t, ‖y r‖ * min (R⁻¹ ^ 2) (‖y r‖⁻¹ ^ 2))
          + (∫ r in s..t, ‖W r‖ * min (R⁻¹ ^ 2) (‖y r‖⁻¹ ^ 2)))
        + (2 * Bsc * CE) * (t - s)
        ≤ Lψ * (T0 / R + 6 * Carc0 / R) + (2 * Bsc * CE) * T0 := by
      have hsumle : (∫ r in s..t, ‖y r‖ * min (R⁻¹ ^ 2) (‖y r‖⁻¹ ^ 2))
            + (∫ r in s..t, ‖W r‖ * min (R⁻¹ ^ 2) (‖y r‖⁻¹ ^ 2))
          ≤ T0 / R + 6 * Carc0 / R := add_le_add hy_part hkin'
      have h1 : Lψ * ((∫ r in s..t, ‖y r‖ * min (R⁻¹ ^ 2) (‖y r‖⁻¹ ^ 2))
            + (∫ r in s..t, ‖W r‖ * min (R⁻¹ ^ 2) (‖y r‖⁻¹ ^ 2)))
          ≤ Lψ * (T0 / R + 6 * Carc0 / R) :=
        mul_le_mul_of_nonneg_left hsumle hLψ0
      have hlen : t - s ≤ T0 := by linarith [hs.1, ht.2]
      have h2 : (2 * Bsc * CE) * (t - s) ≤ (2 * Bsc * CE) * T0 :=
        mul_le_mul_of_nonneg_left hlen (by positivity)
      linarith
    have hstep3 : Lψ * (T0 / R + 6 * Carc0 / R) + (2 * Bsc * CE) * T0 ≤ Cfin / R := by
      have hX : Lψ * (T0 / R + 6 * Carc0 / R) + (2 * Bsc * CE) * T0
          = (Lψ * (T0 + 6 * Carc0) + 2 * Bsc * CE * T0) / R
            - (2 * Bsc * CE * T0) / R + (2 * Bsc * CE) * T0 := by
        field_simp
        ring
      have hle : (2 * Bsc * CE) * T0 ≤ (2 * Bsc * CE * T0) / R := by
        rw [le_div_iff₀ hR]
        have hnn : 0 ≤ 2 * Bsc * CE * T0 := by positivity
        nlinarith
      rw [hX, hCfindef]
      have hsplit : (Lψ * (T0 + 6 * Carc0) + 2 * Bsc * CE * T0) / R
          - (2 * Bsc * CE * T0) / R + (2 * Bsc * CE) * T0
          = (Lψ * (T0 + 6 * Carc0)) / R + (2 * Bsc * CE) * T0 := by ring
      rw [hsplit]
      have heq2 : (Lψ * (T0 + 6 * Carc0) + 2 * Bsc * CE * T0) / R
          = (Lψ * (T0 + 6 * Carc0)) / R + (2 * Bsc * CE * T0) / R := by ring
      rw [heq2]
      linarith
    refine hstep1.trans ?_
    refine hstep2.trans ?_
    exact hstep3
  -- symmetry in the order of integration
  by_cases hst : s ≤ t
  · exact hst_bound s t hs ht hst z z'
  · push_neg at hst
    have h1 := hst_bound t s ht hs hst.le z z'
    rw [intervalIntegral.integral_symm t s, abs_neg]
    exact h1

end RieszChaos.ProofsB.M6
