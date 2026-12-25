module

public import RieszChaos.ProofsB.InfoGram.ShortSchattenIntegral

/-! # Schatten remainder on the actual observation interval -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory Filter Topology
open scoped InnerProduct InnerProductSpace RealInnerProductSpace ENNReal NNReal

variable {α T : ℝ} {f : ℝ → Phase → ℝ}

theorem infoGram_short_adjoint_remainder_bound (D : LinearisedPropagatorData α T f) (SI : ShortSchattenInputs D)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    IsHilbertSchmidt (schattenAdjointRemainder D t) ∧
      ∀ h, hsNorm (schattenAdjointRemainder D t) h ≤
        (SI.CU ^ 2 + 2 * SI.C4 * SI.CU) * t ^ 2 := by
  classical
  letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
  have htp : t ∈ profileTimeInterval T := ht
  have hCC_HS : IsHilbertSchmidt ((D.Ufam t 0 - 1)† ∘L (D.Ufam t 0 - 1)) :=
    SI.hU4 t ht
  have hH := infoGram_short_H_isHilbertSchmidt D SI ht
  have hH_HS : IsHilbertSchmidt ((D.Ufam t 0 - 1) + Kop D t) := hH.1
  have hHadj_HS : IsHilbertSchmidt (((D.Ufam t 0 - 1) + Kop D t)†) :=
    ps_isHilbertSchmidt_adjoint _ hH_HS
  have hsum1 : IsHilbertSchmidt
      ((D.Ufam t 0 - 1)† ∘L (D.Ufam t 0 - 1) + ((D.Ufam t 0 - 1) + Kop D t)) :=
    ps_isHilbertSchmidt_add _ _ hCC_HS hH_HS
  have hsum2 : IsHilbertSchmidt
      ((D.Ufam t 0 - 1)† ∘L (D.Ufam t 0 - 1) + ((D.Ufam t 0 - 1) + Kop D t) +
        ((D.Ufam t 0 - 1) + Kop D t)†) :=
    ps_isHilbertSchmidt_add _ _ hsum1 hHadj_HS
  have hEq := schattenAdjointRemainder_eq D htp
  refine ⟨by rw [hEq]; exact hsum2, ?_⟩
  intro h
  have hnormeq : hsNorm (schattenAdjointRemainder D t) h =
      hsNorm ((D.Ufam t 0 - 1)† ∘L (D.Ufam t 0 - 1) +
        ((D.Ufam t 0 - 1) + Kop D t) + ((D.Ufam t 0 - 1) + Kop D t)†) hsum2 :=
    hsNorm_congr_op hEq h hsum2
  have hCCnorm : hsNorm ((D.Ufam t 0 - 1)† ∘L (D.Ufam t 0 - 1)) hCC_HS ≤
      SI.CU ^ 2 * t ^ 2 := by
    have hsq : hsNorm ((D.Ufam t 0 - 1)† ∘L (D.Ufam t 0 - 1)) hCC_HS =
        schatten4Norm (D.Ufam t 0 - 1) (SI.hU4 t ht) ^ 2 := by
      have h1 : hsNorm ((D.Ufam t 0 - 1)† ∘L (D.Ufam t 0 - 1)) hCC_HS =
          hsNorm ((D.Ufam t 0 - 1)† ∘L (D.Ufam t 0 - 1)) (SI.hU4 t ht) :=
        hsNorm_congr_proof hCC_HS (SI.hU4 t ht)
      rw [h1]
      unfold schatten4Norm
      exact (Real.sq_sqrt (hsNorm_nonneg _ _)).symm
    rw [hsq]
    calc schatten4Norm (D.Ufam t 0 - 1) (SI.hU4 t ht) ^ 2
        ≤ (SI.CU * t) ^ 2 :=
          pow_le_pow_left₀ (schatten4Norm_nonneg _ _) (SI.hU4_bound t ht) 2
      _ = SI.CU ^ 2 * t ^ 2 := by ring
  have hHnorm : hsNorm ((D.Ufam t 0 - 1) + Kop D t) hH_HS ≤ SI.C4 * SI.CU * t ^ 2 :=
    hH.2 hH_HS
  have hHadjnorm : hsNorm (((D.Ufam t 0 - 1) + Kop D t)†) hHadj_HS ≤
      SI.C4 * SI.CU * t ^ 2 := by
    rw [hsNorm_adjoint_eq ((D.Ufam t 0 - 1) + Kop D t) hH_HS]
    exact hH.2 hH_HS
  have hstep1 := hsNorm_add_le hsum1 hHadj_HS hsum2
  have hstep2 := hsNorm_add_le hCC_HS hH_HS hsum1
  have hpoly : SI.CU ^ 2 * t ^ 2 + SI.C4 * SI.CU * t ^ 2 + SI.C4 * SI.CU * t ^ 2 =
      (SI.CU ^ 2 + 2 * SI.C4 * SI.CU) * t ^ 2 := by ring
  have H1 : hsNorm (schattenAdjointRemainder D t) h ≤
      hsNorm ((D.Ufam t 0 - 1)† ∘L (D.Ufam t 0 - 1) +
        ((D.Ufam t 0 - 1) + Kop D t) + ((D.Ufam t 0 - 1) + Kop D t)†) hsum2 :=
    le_of_eq hnormeq
  have H2 : hsNorm ((D.Ufam t 0 - 1)† ∘L (D.Ufam t 0 - 1) +
        ((D.Ufam t 0 - 1) + Kop D t) + ((D.Ufam t 0 - 1) + Kop D t)†) hsum2 ≤
      hsNorm ((D.Ufam t 0 - 1)† ∘L (D.Ufam t 0 - 1) +
        ((D.Ufam t 0 - 1) + Kop D t)) hsum1 +
        hsNorm (((D.Ufam t 0 - 1) + Kop D t)†) hHadj_HS := hstep1
  have H3 : hsNorm ((D.Ufam t 0 - 1)† ∘L (D.Ufam t 0 - 1) +
        ((D.Ufam t 0 - 1) + Kop D t)) hsum1 +
        hsNorm (((D.Ufam t 0 - 1) + Kop D t)†) hHadj_HS ≤
      (hsNorm ((D.Ufam t 0 - 1)† ∘L (D.Ufam t 0 - 1)) hCC_HS +
        hsNorm ((D.Ufam t 0 - 1) + Kop D t) hH_HS) +
        hsNorm (((D.Ufam t 0 - 1) + Kop D t)†) hHadj_HS :=
    add_le_add hstep2 le_rfl
  have H4 : (hsNorm ((D.Ufam t 0 - 1)† ∘L (D.Ufam t 0 - 1)) hCC_HS +
        hsNorm ((D.Ufam t 0 - 1) + Kop D t) hH_HS) +
        hsNorm (((D.Ufam t 0 - 1) + Kop D t)†) hHadj_HS ≤
      (SI.CU ^ 2 * t ^ 2 + SI.C4 * SI.CU * t ^ 2) + SI.C4 * SI.CU * t ^ 2 :=
    add_le_add (add_le_add hCCnorm hHnorm) hHadjnorm
  have H5 : (SI.CU ^ 2 * t ^ 2 + SI.C4 * SI.CU * t ^ 2) + SI.C4 * SI.CU * t ^ 2 ≤
      (SI.CU ^ 2 + 2 * SI.C4 * SI.CU) * t ^ 2 :=
    le_of_eq hpoly
  exact H1.trans (H2.trans (H3.trans (H4.trans H5)))


end RieszChaos.ProofsB
