module

public import RieszChaos.ProofsB.EcWDiscMeas

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set Filter

private theorem varSup_ec_pair_bounded {μ : Measure Phase} [IsProbabilityMeasure μ]
    (A Q : ℝ → Phase → Phase → ℝ) {C D : ℝ} (hC : 0 ≤ C)
    (hA : Continuous (fun p : ℝ × (Phase × Phase) => A p.1 p.2.1 p.2.2))
    (hQ : Continuous (fun p : ℝ × (Phase × Phase) => Q p.1 p.2.1 p.2.2))
    (hAb : ∀ r x y, |A r x y| ≤ C) (hQb : ∀ r x y, |Q r x y| ≤ D) :
    Continuous (fun r => kernelPairing μ (A r) (Q r)) := by
  let F (r : ℝ) (p : Phase × Phase) := A r p.1 p.2 * Q r p.1 p.2
  have hF : Continuous (fun p : ℝ × (Phase × Phase) => F p.1 p.2) := hA.mul hQ
  have hm (r : ℝ) : Continuous (F r) := hF.comp (continuous_const.prodMk continuous_id)
  have hb (r : ℝ) (p : Phase × Phase) : ‖F r p‖ ≤ C * D := by
    rw [Real.norm_eq_abs, show F r p = A r p.1 p.2 * Q r p.1 p.2 from rfl, abs_mul]
    exact mul_le_mul (hAb _ _ _) (hQb _ _ _) (abs_nonneg _) hC
  have hcont : Continuous (fun r => ∫ p, F r p ∂μ.prod μ) :=
    continuous_of_dominated (fun r => (hm r).aestronglyMeasurable)
      (fun r => ae_of_all _ (hb r)) (integrable_const _)
      (ae_of_all _ fun p => hF.comp (continuous_id.prodMk continuous_const))
  have he (r : ℝ) : (∫ p, F r p ∂μ.prod μ) = kernelPairing μ (A r) (Q r) :=
    integral_prod (F r)
      ((integrable_const _).mono' (hm r).aestronglyMeasurable (ae_of_all _ (hb r)))
  simpa only [he] using hcont

private theorem varSup_ec_pair_P_cont {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) (N : ℕ) {t : ℝ} (ht : t ∈ softTimeInterval T0) :
    Continuous (fun p : ℝ × (Phase × Phase) => D.ops.Pkernel N (ecwCl t p.1) t p.2.1 p.2.2) := by
  have hmapA : Continuous (fun p : ℝ × (Phase × Phase) => ((ecwCl t p.1, t), p.2)) :=
    (((ecwCl_cont t).comp continuous_fst).prodMk continuous_const).prodMk continuous_snd
  exact (D.ops.Pkernel_joint_continuous N).comp_continuous hmapA
    (fun p => ⟨⟨ecwCl_mem ht.1 ht.2 p.1, ht⟩, mem_univ _⟩)

private theorem varSup_ec_pair_Q_cont {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 0 < N) {t : ℝ} (ht : t ∈ softTimeInterval T0) :
    Continuous (fun p : ℝ × (Phase × Phase) =>
      regularisedPulledBackKernel 2 χ (exactTruncationScale N) f D.Φ (ecwCl t p.1) p.2.1 p.2.2) := by
  have hΦ := softVlasovFrameFields_of_isSoftVlasovFrameOn D.frame
  have hmapQ : Continuous (fun p : ℝ × (Phase × Phase) => (ecwCl t p.1, p.2)) :=
    ((ecwCl_cont t).comp continuous_fst).prodMk continuous_snd
  let F (p : ℝ × (Phase × Phase)) :=
    regularisedPulledBackKernel 2 χ (exactTruncationScale N) f D.Φ p.1 p.2.1 p.2.2
  have hF : ContinuousOn F (softTimeInterval T0 ×ˢ (univ ×ˢ univ)) :=
    ecw_regPulled_joint (T0 := T0) (f := f) (Φ := D.Φ) (χ := χ)
      D.base.limiting hΦ D.base.hT0 D.base.cutoff (exactTruncationScale_pos hN)
  change Continuous (F ∘ fun p : ℝ × (Phase × Phase) => (ecwCl t p.1, p.2))
  exact hF.comp_continuous hmapQ (fun p => ⟨ecwCl_mem ht.1 ht.2 p.1, mem_univ _, mem_univ _⟩)

/-- A clamped-time pairing with the positively regularised Coulomb kernel is
continuous, with the terminal time fixed. -/
theorem varSup_ec_pair_trunc {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) [IsProbabilityMeasure (vlasovMeasure f 0)]
    {T : ℝ} (hTpos : 0 < T) (hT : T ≤ T0) {N : ℕ} (hN : 1 ≤ N)
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) T) :
    Continuous (fun r : ℝ => kernelPairing (vlasovMeasure f 0) (D.ops.Pkernel N (ecwCl t r) t)
      (regularisedPulledBackKernel 2 χ (exactTruncationScale N) f D.Φ (ecwCl t r))) := by
  have ht₀ : t ∈ softTimeInterval T0 := ⟨ht.1.le, ht.2.trans hT⟩
  have hcl (r : ℝ) : ecwCl t r ∈ softTimeInterval T0 := ecwCl_mem ht₀.1 ht₀.2 r
  have hNpos : 0 < N := by omega
  have hΦ := softVlasovFrameFields_of_isSoftVlasovFrameOn D.frame
  obtain ⟨Cp, hCp₀, hCp⟩ := D.ops.Pkernel_bounded
  obtain ⟨Cq, _, hCq⟩ := m14_regPulled_bound D.base.limiting hΦ (hTpos.trans_le hT) D.base.cutoff
    (exactTruncationScale_pos hNpos)
  exact varSup_ec_pair_bounded (fun r => D.ops.Pkernel N (ecwCl t r) t)
    (fun r => regularisedPulledBackKernel 2 χ (exactTruncationScale N) f D.Φ (ecwCl t r))
    (div_nonneg hCp₀ (softCutoffScale_pos hNpos).le) (varSup_ec_pair_P_cont D N ht₀)
    (varSup_ec_pair_Q_cont D hNpos ht₀) (fun r x y => hCp N hN _ (hcl r) t ht₀ x y)
    (fun r x y => hCq _ (hcl r) x y)

end RieszChaos.ProofsB
