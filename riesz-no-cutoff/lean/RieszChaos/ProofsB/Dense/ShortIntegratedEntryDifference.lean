module

public import RieszChaos.ProofsB.InfoGram.ShortJTimeIntegrable
public import RieszChaos.ProofsB.Dense.ActualGridCutoffBudget

/-! # Cutoff removal commutes with the two genuine grid integrations -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory

/-- Joint L¹ integrability suffices: no pairwise integrability at
coincident characteristics is asserted for the singular kernel. -/
theorem dense_short_integrated_entry_difference (μ : Measure Phase) [IsFiniteMeasure μ]
    {t : ℝ} (ht : 0≤t) (m : ℕ) (a b : Phase) (A B : ℝ→Phase→Phase→ℝ)
    (hA : Integrable (fun q : ℝ×(Phase×Phase)=>A q.1 q.2.1 q.2.2)
      ((volume.restrict (Ioc 0 t)).prod (μ.prod μ)))
    (hB : Integrable (fun q : ℝ×(Phase×Phase)=>B q.1 q.2.1 q.2.2)
      ((volume.restrict (Ioc 0 t)).prod (μ.prod μ))) :
    let W (p : Phase×Phase) := bumpAt m a p.1*bumpAt m b p.2
    let J (K : ℝ→Phase→Phase→ℝ) (p : Phase×Phase) := ∫ s in (0:ℝ)..t,K s p.1 p.2
    let Q (s : ℝ) (p q : Phase) := A s p q-B s p q
    Integrable (fun p=>W p*J Q p) (μ.prod μ) ∧
      (∫ p,W p*J A p ∂(μ.prod μ)) =
        (∫ p,W p*J B p ∂(μ.prod μ))+(∫ p,W p*J Q p ∂(μ.prod μ)) := by
  intro W J Q
  let ν : Measure ℝ := volume.restrict (Ioc 0 t)
  have hWm : Measurable W :=
    (((bumpAt_isSmoothBounded m a).contDiff.continuous.measurable).comp measurable_fst).mul
      (((bumpAt_isSmoothBounded m b).contDiff.continuous.measurable).comp measurable_snd)
  obtain ⟨M,hM⟩ := (bumpAt_isSmoothBounded m a).bounded
  obtain ⟨L,hL⟩ := (bumpAt_isSmoothBounded m b).bounded
  have hW (p : Phase×Phase) : ‖W p‖≤M*L := by
    rw [show W p = bumpAt m a p.1*bumpAt m b p.2 from rfl,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
    exact mul_le_mul (hM.2 p.1) (hL.2 p.2) (abs_nonneg _) hM.1
  have H (K : ℝ→Phase→Phase→ℝ)
      (hK : Integrable (fun q : ℝ×(Phase×Phase)=>K q.1 q.2.1 q.2.2) (ν.prod (μ.prod μ))) :
      Integrable (fun p=>W p*J K p) (μ.prod μ) := by
    have H₁ : Integrable (J K) (μ.prod μ) := by
      have H₂ := hK.integral_prod_right
      exact H₂.congr (Filter.Eventually.of_forall fun p=>by
        change (∫ s,K s p.1 p.2 ∂ν) = ∫ s in (0:ℝ)..t,K s p.1 p.2
        unfold intervalIntegral
        rw [Ioc_eq_empty (by linarith : ¬ (0:ℝ)>t)]
        simp [ν])
    exact (H₁.bdd_smul (M*L) hWm.aestronglyMeasurable (Filter.Eventually.of_forall hW)).congr
      (Filter.Eventually.of_forall fun _=>rfl)
  have hQ : Integrable (fun p=>W p*J Q p) (μ.prod μ) := H Q (hA.sub hB)
  refine ⟨hQ,?_⟩
  rw [← integral_add (H B hB) hQ]
  apply integral_congr_ae
  filter_upwards [hA.swap.prod_right_ae,hB.swap.prod_right_ae] with p hpA hpB
  have HA : IntervalIntegrable (fun s=>A s p.1 p.2) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr hpA
  have HB : IntervalIntegrable (fun s=>B s p.1 p.2) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr hpB
  change W p*J A p=W p*J B p+W p*(∫ s in (0:ℝ)..t,A s p.1 p.2-B s p.1 p.2)
  rw [intervalIntegral.integral_sub HA HB]
  change W p*J A p=W p*J B p+W p*(J A p-J B p)
  ring

end RieszChaos.ProofsB
