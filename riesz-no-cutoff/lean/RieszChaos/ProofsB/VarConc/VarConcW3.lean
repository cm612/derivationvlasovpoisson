module

public import RieszChaos.ProofsB.VarConc.VarConcM2
public import RieszChaos.ProofsB.VarConc.VarConcK1

/-! # W3: continuity in time of the one-particle means and factorisation of product laws

For a strong profile, `t ↦ ∫ φ dvlasovMeasure f t` is continuous on `[0, T]` (dominated
convergence with the polynomial bound `concDom`), and the integral of a product of one-particle
functions under the product law factorises. -/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology ENNReal BoundedContinuousFunction

namespace RieszChaos.ProofsB

open RieszChaos

lemma concw_sub_profile {T : ℝ} : Icc (0 : ℝ) T ⊆ profileTimeInterval T := by
  unfold profileTimeInterval
  exact Icc_subset_Icc le_rfl (by linarith)

/-- The time-slice density is the product density: `∫ φ dvlasovMeasure f t = ∫ f_t φ dz`. -/
lemma concw_vlasov_integral_eq {T : ℝ} {f : ℝ → Phase → ℝ} (hf : StrongProfile 2 T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (φ : Phase →ᵇ ℝ) :
    ∫ z, φ z ∂vlasovMeasure f t = ∫ z, f t z * φ z ∂(volume : Measure Phase) := by
  have hz : Continuous (f t) := (hf.toBaseProfile.schwartz.contDiff t ht).continuous
  have hmeas : Measurable (fun z : Phase => ENNReal.ofReal (f t z)) :=
    hz.measurable.ennreal_ofReal
  unfold vlasovMeasure
  rw [integral_withDensity_eq_integral_toReal_smul hmeas
    (Eventually.of_forall fun z => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [smul_eq_mul, ENNReal.toReal_ofReal (hf.toBaseProfile.positive t ht z).le]

/-- Each fibre `t ↦ f t z` is continuous on `[0, T]`. -/
lemma concw_fiber_continuousOn {T : ℝ} {f : ℝ → Phase → ℝ} (hf : StrongProfile 2 T f)
    (z : Phase) : ContinuousOn (fun t : ℝ => f t z) (Icc 0 T) := by
  have hC := hf.toBaseProfile.classical.contDiffOn
  have h1 : ContinuousOn (fun p : ℝ × Phase => f p.1 p.2) (profileTimeInterval T ×ˢ univ) :=
    hC.continuousOn
  have h2 : ContinuousOn (fun t : ℝ => (t, z)) (profileTimeInterval T) :=
    (continuous_id.prodMk continuous_const).continuousOn
  have h3 : ContinuousOn (fun t : ℝ => f t z) (profileTimeInterval T) :=
    h1.comp h2 (fun t ht => ⟨ht, mem_univ z⟩)
  exact h3.mono concw_sub_profile

/-- The one-particle mean `t ↦ ∫ φ dvlasovMeasure f t` is continuous on `[0, T]`. -/
theorem concw_vlasov_continuousOn {T : ℝ} {f : ℝ → Phase → ℝ} (hf : StrongProfile 2 T f)
    (φ : Phase →ᵇ ℝ) :
    ContinuousOn (fun t : ℝ => ∫ z, φ z ∂vlasovMeasure f t) (Icc 0 T) := by
  obtain ⟨K, hK0, hK⟩ := conc_val_dom hf.toBaseProfile.schwartz
  have hdom : ContinuousOn (fun t : ℝ => ∫ z, f t z * φ z ∂(volume : Measure Phase)) (Icc 0 T) := by
    refine continuousOn_of_dominated (F := fun t z => f t z * φ z)
      (bound := fun z => K * ‖φ‖ * concDom z) ?_ ?_ ?_ ?_
    · intro t ht
      have hz : Continuous (f t) :=
        (hf.toBaseProfile.schwartz.contDiff t (concw_sub_profile ht)).continuous
      exact (hz.mul φ.continuous).aestronglyMeasurable
    · intro t ht
      refine Eventually.of_forall fun z => ?_
      have h := hK t (concw_sub_profile ht) z
      rw [Real.norm_eq_abs] at h
      have hφz : |φ z| ≤ ‖φ‖ := by
        have := φ.norm_coe_le_norm z
        rwa [Real.norm_eq_abs] at this
      rw [Real.norm_eq_abs, abs_mul]
      calc |f t z| * |φ z| ≤ (K * concDom z) * ‖φ‖ :=
            mul_le_mul h hφz (abs_nonneg _) (mul_nonneg hK0 (concDom_nonneg z))
        _ = K * ‖φ‖ * concDom z := by ring
    · exact concDom_integrable.const_mul (K * ‖φ‖)
    · exact Eventually.of_forall fun z => (concw_fiber_continuousOn hf z).mul continuousOn_const
  refine hdom.congr ?_
  intro t ht
  exact concw_vlasov_integral_eq hf (concw_sub_profile ht) φ

/-- The integral of a product of one-particle functions under the product law factorises. -/
theorem concw_product_integral {f : ℝ → Phase → ℝ} (t : ℝ) (k : ℕ)
    (φ : Fin k → Phase →ᵇ ℝ) :
    ∫ Z, ∏ i, φ i (Z i) ∂(productLaw f t k) = ∏ i, ∫ z, φ i z ∂vlasovMeasure f t :=
  integral_fintype_prod_eq_prod (fun i z => φ i z) (μ := fun _ : Fin k => oneParticleMeasure (f t))

end RieszChaos.ProofsB
