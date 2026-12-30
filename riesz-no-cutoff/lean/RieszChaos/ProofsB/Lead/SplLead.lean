module

public import RieszChaos.ProofsB.Lead.SplOp

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped Topology ENNReal NNReal InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

lemma spl_splD0_pos {B F : ℝ} (hF0 : 0 ≤ F) : 0 < splD0 B F := by
  unfold splD0
  have hC := spl_splC1_pos (B := B) hF0
  exact Real.rpow_pos_of_pos (div_pos one_pos (mul_pos two_pos hC)) _

lemma spl_splConst_ge {B F Cs : ℝ} (hF0 : 0 ≤ F) (hB0 : 0 ≤ B) (hCs : 0 ≤ Cs) :
    0 ≤ splConst B F Cs ∧ (splK0 B F) ^ ((1 : ℝ) / 4) ≤ splConst B F Cs ∧
      Cs / splD0 B F ≤ splConst B F Cs := by
  have hD := spl_splD0_pos (B := B) hF0
  have h1 : 0 ≤ (splK0 B F) ^ ((1 : ℝ) / 4) := Real.rpow_nonneg (spl_splK0_nonneg hF0) _
  have h2 : 0 ≤ Cs / splD0 B F := div_nonneg hCs hD.le
  refine ⟨by unfold splConst; linarith, ?_, ?_⟩
  · unfold splConst; linarith
  · unfold splConst; linarith

/-- **Lead split.** For `δ ∈ (0,1]` and `N ≥ 1` with `d_N ≤ δ`, the operator `Td N t` splits as
a Hilbert–Schmidt part with uniform norm bound and a Schatten-4 remainder of size `C δ^{1/4}`. -/
theorem spl_split_quarter {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, 1 ≤ N → softCutoffScale σ N ≤ δ →
        ∀ t ∈ softTimeInterval T0, ∃ P R : ExactCoulombSpace f →L[ℝ] ExactCoulombSpace f,
          D.ops.Td N t = P + R ∧ (∃ h : IsHilbertSchmidt P, hsNorm P h ≤ K) ∧
          (∃ h : IsSchatten4 R, schatten4Norm R h ≤ C * δ ^ ((1 : ℝ) / 4)) := by
  have hf := D.base.limiting
  have hT0 := D.base.hT0
  have hχ := D.base.cutoff
  have hΦ := ec_frameFields D
  have hprob0 : IsProbabilityMeasure (vlasovMeasure f 0) :=
    ecm1_isProbabilityMeasure_vlasovMeasure_zero hf hT0
  obtain ⟨F, hF0', hF⟩ := sfn_density_cap hf
  obtain ⟨Bd, hBd0, hBd⟩ := spl_kernel_diff_bound hf hχ
  obtain ⟨C₁, hC₁0, hC₁⟩ := M6.m4_Kx_bound hf hΦ hT0 hχ
  obtain ⟨_, _, TR, hTRrep, _, _⟩ := ecm1_regTR_uniform hf hΦ hT0 hχ
  obtain ⟨Cs, hCs0, hSd⟩ := lead_S4_Td D
  have hC1pos := spl_splC1_pos (B := Bd) hF0'
  have hD0 := spl_splD0_pos (B := Bd) hF0'
  have hcs := spl_splConst_ge (B := Bd) (Cs := Cs) hF0' hBd0 hCs0
  refine ⟨splConst Bd F Cs, hcs.1, ?_⟩
  intro δ hδ hδ1
  by_cases hsm : splC1 Bd F * δ ≤ 1 / 2
  · refine ⟨C₁ / δ ^ 2, div_nonneg hC₁0 (sq_nonneg _), ?_⟩
    intro N hN hdN t ht
    have hdpos : 0 < softCutoffScale σ N := by
      unfold softCutoffScale
      exact Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
    haveI := ecm1_isProbabilityMeasure_vlasovMeasure hΦ hprob0 ht
    refine ⟨TR δ t, D.ops.Td N t - TR δ t, by abel, ?_, ?_⟩
    · -- Hilbert–Schmidt part
      have hPrep := hTRrep δ hδ t ht
      have hmeasP := ecm1_reg_pulled_measurable hf hΦ hT0 hχ hδ ht
      have hK : IsHilbertSchmidtKernel (vlasovMeasure f 0)
          (regularisedPulledBackKernel 2 χ δ f D.Φ t) := by
        unfold IsHilbertSchmidtKernel
        refine MemLp.of_bound hmeasP.aestronglyMeasurable (C₁ / δ ^ 2)
          (Eventually.of_forall fun p => ?_)
        rw [Real.norm_eq_abs]
        exact hC₁ δ hδ hδ1 t ht p.1 p.2
      have hHS := isHilbertSchmidt_of_representsIntegralOperator_proof hK hPrep
      refine ⟨hHS, ?_⟩
      refine (hsNorm_le_kernelHSNorm_of_representsIntegralOperator hK hPrep hHS).trans ?_
      unfold kernelHSNorm
      have hsq : kernelHSNormSq (vlasovMeasure f 0) (regularisedPulledBackKernel 2 χ δ f D.Φ t)
          ≤ (C₁ / δ ^ 2) ^ 2 := by
        unfold kernelHSNormSq
        calc ∫ p : Phase × Phase, (regularisedPulledBackKernel 2 χ δ f D.Φ t p.1 p.2) ^ 2
              ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0))
            ≤ ∫ _p : Phase × Phase, (C₁ / δ ^ 2) ^ 2
              ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)) := by
              refine integral_mono_of_nonneg (Eventually.of_forall fun p => sq_nonneg _)
                (integrable_const _) (Eventually.of_forall fun p => ?_)
              have hb := hC₁ δ hδ hδ1 t ht p.1 p.2
              exact sq_le_sq' (abs_le.mp hb).1 (abs_le.mp hb).2
          _ = (C₁ / δ ^ 2) ^ 2 := by simp
      calc Real.sqrt _ ≤ Real.sqrt ((C₁ / δ ^ 2) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = C₁ / δ ^ 2 := Real.sqrt_sq (div_nonneg hC₁0 (sq_nonneg _))
    · -- Schatten-4 remainder
      have hdiff := spl_diff_S4 hf hΦ D.frame hT0 hχ ht (F := F) (B := Bd) (hF t ht) hBd0
        (fun d' δ' hd' hdd' w p => hBd d' δ' hd' hdd' t ht w p) hdpos hdN hδ hδ1 hsm
        (D.ops.Td_rep N t ht) (hTRrep δ hδ t ht)
        (fun z z' => hC₁ (softCutoffScale σ N) hdpos (hdN.trans hδ1) t ht z z')
        (fun z z' => hC₁ δ hδ hδ1 t ht z z')
      obtain ⟨h4, h2⟩ := hdiff
      refine ⟨h4, ?_⟩
      have hs0 : 0 ≤ schatten4Norm (D.ops.Td N t - TR δ t) h4 := by
        unfold schatten4Norm
        positivity
      have hq := spl_root_quarter hs0 (spl_splK0_nonneg hF0') hδ.le h2
      have hK0 := (spl_splConst_ge (B := Bd) (Cs := Cs) hF0' hBd0 hCs0).2.1
      calc schatten4Norm (D.ops.Td N t - TR δ t) h4
          ≤ (splK0 Bd F) ^ ((1 : ℝ) / 4) * δ ^ ((1 : ℝ) / 4) := hq
        _ ≤ splConst Bd F Cs * δ ^ ((1 : ℝ) / 4) :=
          mul_le_mul_of_nonneg_right hK0 (Real.rpow_nonneg hδ.le _)
  · -- large δ: take P = 0 and R = Td N t
    push_neg at hsm
    refine ⟨0, le_rfl, ?_⟩
    intro N hN _ t ht
    refine ⟨0, D.ops.Td N t, (zero_add _).symm, ⟨isHilbertSchmidt_zero, ?_⟩, ?_⟩
    · exact (hsNorm_zero isHilbertSchmidt_zero).le
    · obtain ⟨hS4, _⟩ := hSd N hN t ht
      obtain ⟨h4, hs⟩ := hS4
      refine ⟨h4, ?_⟩
      have hDle : splD0 Bd F ≤ δ ^ ((1 : ℝ) / 4) := by
        unfold splD0
        apply Real.rpow_le_rpow (div_nonneg zero_le_one (mul_pos two_pos hC1pos).le)
        · rw [div_le_iff₀ (mul_pos two_pos hC1pos)]
          nlinarith
        · norm_num
      have hK0 := (spl_splConst_ge (B := Bd) (Cs := Cs) hF0' hBd0 hCs0).2.2
      calc schatten4Norm (D.ops.Td N t) h4 ≤ Cs := hs
        _ = (Cs / splD0 Bd F) * splD0 Bd F := (div_mul_cancel₀ Cs hD0.ne').symm
        _ ≤ (Cs / splD0 Bd F) * δ ^ ((1 : ℝ) / 4) :=
          mul_le_mul_of_nonneg_left hDle (div_nonneg hCs0 hD0.le)
        _ ≤ splConst Bd F Cs * δ ^ ((1 : ℝ) / 4) :=
          mul_le_mul_of_nonneg_right hK0 (Real.rpow_nonneg hδ.le _)

/-- **Lead split** (exponent `κ = 1/4`). -/
theorem lead_split {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) :
    ∃ C κ : ℝ, 0 ≤ C ∧ 0 ≤ κ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, 1 ≤ N → softCutoffScale σ N ≤ δ →
        ∀ t ∈ softTimeInterval T0, ∃ P R : ExactCoulombSpace f →L[ℝ] ExactCoulombSpace f,
          D.ops.Td N t = P + R ∧ (∃ h : IsHilbertSchmidt P, hsNorm P h ≤ K) ∧
          (∃ h : IsSchatten4 R, schatten4Norm R h ≤ C * δ ^ κ) := by
  obtain ⟨C, hC, h⟩ := spl_split_quarter D
  exact ⟨C, (1 : ℝ) / 4, hC, by norm_num, h⟩

end RieszChaos.ProofsB
