module

public import RieszChaos.ProofsB.ECPkernelDeriv
public import RieszChaos.ProofsB.ECM1WeakChainAdjoint
public import RieszChaos.ProofsB.ExactCoulombIdentityTrace

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.E4Inc

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
open RieszChaos.ProofsB.M6

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}

/-- Uniform-in-phase bound of the explicit initial-time derivative of the
canonical `Pkernel` on the soft time interval. -/
lemma ecPkernelDeriv_bound
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N)
    [IsProbabilityMeasure (vlasovMeasure f 0)] {t : ℝ}
    (ht : t ∈ softTimeInterval T0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ softTimeInterval T0, ∀ z z' : Phase,
      |ecPkernelDeriv D hN t s z z'| ≤ C := by
  have hT0 : 0 < T0 := D.base.hT0
  let Kx : ℝ → Phase → Phase → ℝ :=
    fun r z w => regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f D.Φ (kpProj 0 T0 r) z w
  let hK : WKernel (vlasovMeasure f 0) Kx := ecWK D hN
  let Tx := ecTX D N
  have hTc : Continuous Tx := ecTX_cont D hN
  have hM : ∀ r, ‖Tx r‖ ≤ ecTXM D hN := ecTXM_bound D hN
  obtain ⟨CK, hCK0, hCK⟩ := hK.bd
  have hCK' : ∀ r z w, |Kx r z w| ≤ CK := hCK
  obtain ⟨Bk, hBk0, hBk⟩ := kp9_kpB_bound hK hTc hM (0 : ℝ) T0
  obtain ⟨B, hB0, hB⟩ := kp10_kpC_bdd_R hK hTc hM (by linarith : (0 : ℝ) ≤ T0)
  refine ⟨2 * (CK + Bk * T0) + 2 * (CK + Bk * T0) * B, by positivity, ?_⟩
  intro s hs z z'
  have hsI : s ∈ Set.Icc (-T0) T0 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have htI : t ∈ Set.Icc (-T0) T0 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have huI : ∀ r ∈ Set.uIcc s t, r ∈ Set.Icc (0 : ℝ) T0 := by
    intro r hr
    rcases le_total s t with h | h
    · rw [Set.uIcc_of_le h] at hr
      exact ⟨le_trans hs.1 hr.1, le_trans hr.2 ht.2⟩
    · rw [Set.uIcc_of_ge h] at hr
      exact ⟨le_trans ht.1 hr.1, le_trans hr.2 hs.2⟩
  have hst_le : |t - s| ≤ T0 := by
    rw [abs_le]
    constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
  have hKP : ∀ u v : Phase,
      |Kx s u v - ∫ r in s..t, kpB hK Tx r s u v| ≤ CK + Bk * T0 := by
    intro u v
    have hInt : |∫ r in s..t, kpB hK Tx r s u v| ≤ Bk * T0 := by
      rw [← Real.norm_eq_abs]
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := s) (b := t) (C := Bk)
        (f := fun r => kpB hK Tx r s u v) (fun r hr => by
          rw [Real.norm_eq_abs]
          have hsub : r ∈ Set.uIcc s t := Set.uIoc_subset_uIcc hr
          have hrI : r ∈ Set.uIcc (0 : ℝ) T0 := by
            rw [Set.uIcc_of_le hT0.le]
            rcases le_total s t with h | h
            · rw [Set.uIcc_of_le h] at hsub
              exact ⟨le_trans hs.1 hsub.1, le_trans hsub.2 ht.2⟩
            · rw [Set.uIcc_of_ge h] at hsub
              exact ⟨le_trans ht.1 hsub.1, le_trans hsub.2 hs.2⟩
          have hs0 : s ∈ Set.uIcc (0 : ℝ) T0 := by
            rw [Set.uIcc_of_le hT0.le]; exact hs
          exact hBk r hrI s hs0 u v)
      refine h1.trans ?_
      exact mul_le_mul_of_nonneg_left hst_le hBk0
    have hKb := hCK' s u v
    have htri := abs_sub (Kx s u v) (∫ r in s..t, kpB hK Tx r s u v)
    linarith [htri, hKb, hInt]
  set G : Phase → ℝ := fun w =>
    (Kx s w z - ∫ r in s..t, kpB hK Tx r s w z) * kpC hK Tx t s w z' +
      kpC hK Tx t s w z * (Kx s w z' - ∫ r in s..t, kpB hK Tx r s w z') with hGdef
  have hGbound : ∀ w : Phase, ‖G w‖ ≤ 2 * (CK + Bk * T0) * B := by
    intro w
    have h1 := hKP w z
    have h2 := hKP w z'
    have hc1 : |kpC hK Tx t s w z'| ≤ B := hB t htI s hsI w z'
    have hc2 : |kpC hK Tx t s w z| ≤ B := hB t htI s hsI w z
    have hD0 : 0 ≤ CK + Bk * T0 := by
      have := hCK0; have := hBk0; positivity
    show ‖(Kx s w z - ∫ r in s..t, kpB hK Tx r s w z) * kpC hK Tx t s w z' +
        kpC hK Tx t s w z * (Kx s w z' - ∫ r in s..t, kpB hK Tx r s w z')‖ ≤ _
    refine (norm_add_le _ _).trans ?_
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul]
    have hA := mul_le_mul h1 hc1 (abs_nonneg _) hD0
    have hB' := mul_le_mul hc2 h2 (abs_nonneg _) hB0
    nlinarith
  have hOut : |∫ w : Phase, G w ∂(vlasovMeasure f 0)| ≤ 2 * (CK + Bk * T0) * B := by
    have h := MeasureTheory.norm_integral_le_of_norm_le_const
      (μ := vlasovMeasure f 0) (f := G) (C := 2 * (CK + Bk * T0) * B)
      (ae_of_all _ fun w => hGbound w)
    simpa [measure_univ, Real.norm_eq_abs] using h
  have hd1 := hKP z z'
  have hd2 := hKP z' z
  unfold ecPkernelDeriv kp10PDerivS
  change |-( (Kx s z z' - ∫ r in s..t, kpB hK Tx r s z z') +
      (Kx s z' z - ∫ r in s..t, kpB hK Tx r s z' z) + ∫ w, G w ∂(vlasovMeasure f 0))| ≤ _
  rw [abs_neg]
  refine (abs_add_le _ _).trans ?_
  have := abs_add_le
    ((Kx s z z' - ∫ r in s..t, kpB hK Tx r s z z') +
      (Kx s z' z - ∫ r in s..t, kpB hK Tx r s z' z))
    (∫ w : Phase, G w ∂(vlasovMeasure f 0))
  have hfirst := abs_add_le
    (Kx s z z' - ∫ r in s..t, kpB hK Tx r s z z')
    (Kx s z' z - ∫ r in s..t, kpB hK Tx r s z' z)
  linarith [this, hfirst, hd1, hd2, hOut]

end RieszChaos.ProofsB.E4Inc
