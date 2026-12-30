module

public import RieszChaos.ProofsB.Lead.SplLead

/-! # S1 (R0): splitting at an arbitrary scale, without `ExactCoulombSetup` (prefix `sdf_`)

`sdf_split'`: for `δ ∈ (0,1]` there is `K` such that, for every scale `d ∈ (0,δ]`, every `t ∈ [0,T0]` and
every operator `T0op` representing the regularised pulled-back kernel `regularisedPulledBackKernel 2 χ d f Φ0 t`,
`T0op = P + R` with `‖P‖_HS ≤ K` and `‖R‖_{S_4} ≤ C δ^{1/4}`; `C = (splK0)^{1/4}` depends only on `f, χ`.
The proof is that of `spl_split_quarter`, with the components of the setup in place of `D`.
Small scales `d ≤ δ₀ := min δ (1/(2 splC1))` use the difference estimate `spl_diff_S4` against the
truncation at `δ₀`; for `δ₀ < d ≤ δ` the remainder is `0` and the kernel bound gives the Hilbert–Schmidt part. -/

@[expose] public section

open MeasureTheory Filter Topology Set

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

/-- A kernel bounded by `M` and measurable defines an operator in `HS` with norm at most `M`. -/
lemma sdf_hs_kernel {f : ℝ → Phase → ℝ} [IsProbabilityMeasure (vlasovMeasure f 0)]
    {k : Phase → Phase → ℝ} {M : ℝ} (hM0 : 0 ≤ M)
    (hmeas : Measurable (fun p : Phase × Phase => k p.1 p.2))
    (hb : ∀ p q : Phase, |k p q| ≤ M)
    {T : ExactCoulombSpace f →L[ℝ] ExactCoulombSpace f} (hT : RepresentsIntegralOperator k T) :
    ∃ h : IsHilbertSchmidt T, hsNorm T h ≤ M := by
  have hK : IsHilbertSchmidtKernel (vlasovMeasure f 0) k := by
    unfold IsHilbertSchmidtKernel
    refine MemLp.of_bound hmeas.aestronglyMeasurable M (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs]
    exact hb p.1 p.2
  have hHS := isHilbertSchmidt_of_representsIntegralOperator_proof hK hT
  refine ⟨hHS, ?_⟩
  refine (hsNorm_le_kernelHSNorm_of_representsIntegralOperator hK hT hHS).trans ?_
  unfold kernelHSNorm
  have hsq : kernelHSNormSq (vlasovMeasure f 0) k ≤ M ^ 2 := by
    unfold kernelHSNormSq
    calc ∫ p : Phase × Phase, (k p.1 p.2) ^ 2 ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0))
        ≤ ∫ _p : Phase × Phase, M ^ 2 ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun p => sq_nonneg _)
            (integrable_const _) (Eventually.of_forall fun p => ?_)
          exact sq_le_sq' (abs_le.mp (hb p.1 p.2)).1 (abs_le.mp (hb p.1 p.2)).2
      _ = M ^ 2 := by simp [probReal_univ]
  calc Real.sqrt _ ≤ Real.sqrt (M ^ 2) := Real.sqrt_le_sqrt hsq
    _ = M := Real.sqrt_sq hM0

/-- **S1, splitting at scale `d`** (no exact-Coulomb setup needed). -/
theorem sdf_split' {T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ} {Φ0 : ℝ → ℝ → Phase → Phase}
    (hf : SoftProfileCoulomb T0 f) (hT0 : 0 < T0) (hχ : SmoothCutoff χ)
    (hΦ : IsSoftVlasovFrameOn T0 f Φ0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∃ K : ℝ, 0 ≤ K ∧ ∀ d : ℝ, 0 < d → d ≤ δ → ∀ t ∈ softTimeInterval T0,
        ∀ T0op : ExactCoulombSpace f →L[ℝ] ExactCoulombSpace f,
          RepresentsIntegralOperator (regularisedPulledBackKernel 2 χ d f Φ0 t) T0op →
          ∃ P R : ExactCoulombSpace f →L[ℝ] ExactCoulombSpace f,
            T0op = P + R ∧ (∃ h : IsHilbertSchmidt P, hsNorm P h ≤ K) ∧
            (∃ h : IsSchatten4 R, schatten4Norm R h ≤ C * δ ^ ((1 : ℝ) / 4)) := by
  have hΦ' : SoftVlasovFrameFields T0 f Φ0 := softVlasovFrameFields_of_isSoftVlasovFrameOn hΦ
  haveI hprob0 : IsProbabilityMeasure (vlasovMeasure f 0) :=
    ecm1_isProbabilityMeasure_vlasovMeasure_zero hf hT0
  obtain ⟨F, hF0', hF⟩ := sfn_density_cap hf
  obtain ⟨Bd, hBd0, hBd⟩ := spl_kernel_diff_bound hf hχ
  obtain ⟨C₁, hC₁0, hC₁⟩ := M6.m4_Kx_bound hf hΦ' hT0 hχ
  obtain ⟨_, _, TR, hTRrep, _, _⟩ := ecm1_regTR_uniform hf hΦ' hT0 hχ
  have hC1pos := spl_splC1_pos (B := Bd) hF0'
  refine ⟨(splK0 Bd F) ^ ((1 : ℝ) / 4), Real.rpow_nonneg (spl_splK0_nonneg hF0') _, ?_⟩
  intro δ hδ hδ1
  have hpos : 0 < 1 / (2 * splC1 Bd F) := by positivity
  set δ₀ := min δ (1 / (2 * splC1 Bd F)) with hδ₀def
  have hδ₀pos : 0 < δ₀ := lt_min hδ hpos
  have hδ₀le : δ₀ ≤ δ := min_le_left _ _
  have hδ₀inv : δ₀ ≤ 1 / (2 * splC1 Bd F) := min_le_right _ _
  have hsm₀ : splC1 Bd F * δ₀ ≤ 1 / 2 := by
    have h := mul_le_mul_of_nonneg_left hδ₀inv hC1pos.le
    have e : splC1 Bd F * (1 / (2 * splC1 Bd F)) = 1 / 2 := by
      field_simp
    linarith
  have hδ₀1 : δ₀ ≤ 1 := hδ₀le.trans hδ1
  refine ⟨C₁ / δ₀ ^ 2, div_nonneg hC₁0 (sq_nonneg _), ?_⟩
  intro d hd hdδ t ht T0op hT0rep
  haveI := ecm1_isProbabilityMeasure_vlasovMeasure hΦ' hprob0 ht
  have hd1 : d ≤ 1 := hdδ.trans hδ1
  have hM0 : 0 ≤ C₁ / δ₀ ^ 2 := div_nonneg hC₁0 (sq_nonneg _)
  by_cases hdle : d ≤ δ₀
  · -- small scales: compare with the truncation at `δ₀`
    have hPrep := hTRrep δ₀ hδ₀pos t ht
    refine ⟨TR δ₀ t, T0op - TR δ₀ t, by abel, ?_, ?_⟩
    · exact sdf_hs_kernel hM0 (ecm1_reg_pulled_measurable hf hΦ' hT0 hχ hδ₀pos ht)
        (fun p q => hC₁ δ₀ hδ₀pos hδ₀1 t ht p q) hPrep
    · obtain ⟨h4, h2⟩ := spl_diff_S4 hf hΦ' hΦ hT0 hχ ht (F := F) (B := Bd) (hF t ht) hBd0
        (fun d' δ' hd' hdd' w p => hBd d' δ' hd' hdd' t ht w p) hd hdle hδ₀pos hδ₀1 hsm₀
        hT0rep hPrep (fun z z' => hC₁ d hd hd1 t ht z z') (fun z z' => hC₁ δ₀ hδ₀pos hδ₀1 t ht z z')
      refine ⟨h4, ?_⟩
      have hs0 : 0 ≤ schatten4Norm (T0op - TR δ₀ t) h4 := schatten4Norm_nonneg _ h4
      have hq := spl_root_quarter hs0 (spl_splK0_nonneg hF0') hδ₀pos.le h2
      calc schatten4Norm (T0op - TR δ₀ t) h4
          ≤ (splK0 Bd F) ^ ((1 : ℝ) / 4) * δ₀ ^ ((1 : ℝ) / 4) := hq
        _ ≤ (splK0 Bd F) ^ ((1 : ℝ) / 4) * δ ^ ((1 : ℝ) / 4) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hδ₀pos.le hδ₀le (by norm_num))
            (Real.rpow_nonneg (spl_splK0_nonneg hF0') _)
  · -- scales between `δ₀` and `δ`: no remainder, the kernel bound gives the Hilbert–Schmidt part
    push_neg at hdle
    have hM : C₁ / d ^ 2 ≤ C₁ / δ₀ ^ 2 :=
      div_le_div_of_nonneg_left hC₁0 (pow_pos hδ₀pos 2) (pow_le_pow_left₀ hδ₀pos.le hdle.le 2)
    refine ⟨T0op, 0, (add_zero _).symm, ?_, ?_⟩
    · exact sdf_hs_kernel hM0 (ecm1_reg_pulled_measurable hf hΦ' hT0 hχ hd ht)
        (fun p q => (hC₁ d hd hd1 t ht p q).trans hM) hT0rep
    · refine ⟨isSchatten4_zero, ?_⟩
      rw [schatten4Norm_zero]
      exact mul_nonneg (Real.rpow_nonneg (spl_splK0_nonneg hF0') _) (Real.rpow_nonneg hδ.le _)

end RieszChaos.ProofsB
