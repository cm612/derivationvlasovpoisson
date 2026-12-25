module

public import ChaosF.Final.Proofs.TheSetup
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-! # Thermal score, S3 machinery: continuity of the jet pieces of a parametric integrand -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set RepulsiveChaos
open scoped ContDiff

theorem prc5_cont0 {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (G : ℝ → Phase → W) {S : Set ℝ}
    (h : ContinuousOn (fun p : ℝ × Phase => iteratedFDeriv ℝ 0 (G p.1) p.2) (S ×ˢ univ)) :
    ContinuousOn (fun p : ℝ × Phase => G p.1 p.2) (S ×ˢ univ) := by
  have h2 := ((continuousMultilinearCurryFin0 ℝ Phase W).continuous).comp_continuousOn h
  refine h2.congr ?_
  intro p _
  simp [iteratedFDeriv_zero_apply]

theorem prc5_fderiv_eq {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (f : Phase → W) (x : Phase) :
    fderiv ℝ f x = continuousMultilinearCurryFin1 ℝ Phase W (iteratedFDeriv ℝ 1 f x) := by
  refine ContinuousLinearMap.ext fun v => ?_
  simp [continuousMultilinearCurryFin1_apply, iteratedFDeriv_one_apply]

theorem prc5_cont1 {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (G : ℝ → Phase → W) {S : Set ℝ}
    (h : ContinuousOn (fun p : ℝ × Phase => iteratedFDeriv ℝ 1 (G p.1) p.2) (S ×ˢ univ)) :
    ContinuousOn (fun p : ℝ × Phase => fderiv ℝ (G p.1) p.2) (S ×ˢ univ) := by
  have h2 := ((continuousMultilinearCurryFin1 ℝ Phase W).toContinuousLinearEquiv.continuous).comp_continuousOn h
  refine h2.congr ?_
  intro p _
  simp only [Function.comp_apply]
  rw [prc5_fderiv_eq]
  rfl

theorem prc5_fderiv_iter {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (f : Phase → W) (j : ℕ) (x : Phase) :
    iteratedFDeriv ℝ j (fun y => fderiv ℝ f y) x =
      continuousMultilinearCurryRightEquiv' ℝ j Phase W (iteratedFDeriv ℝ (j + 1) f x) := by
  rw [iteratedFDeriv_succ_eq_comp_right]
  simp

/-- The parametric integral of `C^n` integrands (induction on `n`, the derivative is the integral of the derivatives). -/
theorem prc5_intC (n : ℕ) : ∀ (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (G : ℝ → Phase → W) (a b : ℝ),
    (∀ s ∈ uIcc a b, ContDiff ℝ n (G s)) →
    (∀ j ≤ n, ContinuousOn (fun p : ℝ × Phase => iteratedFDeriv ℝ j (G p.1) p.2) (uIcc a b ×ˢ univ)) →
    (∀ j ≤ n, ∃ B : ℝ, ∀ s ∈ uIcc a b, ∀ z : Phase, ‖iteratedFDeriv ℝ j (G s) z‖ ≤ B) →
    ContDiff ℝ n (fun z : Phase => ∫ s in a..b, G s z) ∧
      ∀ j ≤ n, ∃ B : ℝ, ∀ z : Phase, ‖iteratedFDeriv ℝ j (fun z : Phase => ∫ s in a..b, G s z) z‖ ≤ B := by
  induction n with
  | zero =>
    intro W _ _ _ G a b hC hJ hB
    obtain ⟨B0, hB0⟩ := hB 0 le_rfl
    have hG0 := prc5_cont0 G (hJ 0 le_rfl)
    have hsz : ∀ z : Phase, ContinuousOn (fun s => G s z) (uIcc a b) := fun z =>
      hG0.comp (continuousOn_id.prodMk continuousOn_const) (fun s hs => ⟨hs, mem_univ _⟩)
    have hcont : Continuous (fun z : Phase => ∫ s in a..b, G s z) := by
      refine intervalIntegral.continuous_of_dominated_interval (bound := fun _ => B0) ?_ ?_ ?_ ?_
      · intro z
        exact ((hsz z).mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
      · intro z
        refine ae_of_all _ fun t ht => ?_
        have := hB0 t (uIoc_subset_uIcc ht) z
        rwa [norm_iteratedFDeriv_zero] at this
      · exact intervalIntegrable_const
      · refine ae_of_all _ fun t ht => ?_
        exact (hC t (uIoc_subset_uIcc ht)).continuous
    refine ⟨contDiff_zero.2 hcont, fun j hj => ?_⟩
    obtain rfl : j = 0 := by omega
    refine ⟨B0 * |b - a|, fun z => ?_⟩
    rw [norm_iteratedFDeriv_zero]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
    have := hB0 t (uIoc_subset_uIcc ht) z
    rwa [norm_iteratedFDeriv_zero] at this
  | succ n ih =>
    intro W _ _ _ G a b hC hJ hB
    have hF1 : ContinuousOn (fun p : ℝ × Phase => fderiv ℝ (G p.1) p.2) (uIcc a b ×ˢ univ) :=
      prc5_cont1 G (hJ 1 (by omega))
    have hF1z : ∀ z : Phase, ContinuousOn (fun s => fderiv ℝ (G s) z) (uIcc a b) := fun z =>
      hF1.comp (continuousOn_id.prodMk continuousOn_const) (fun s hs => ⟨hs, mem_univ _⟩)
    have hG0 := prc5_cont0 G (hJ 0 (by omega))
    have hsz : ∀ z : Phase, ContinuousOn (fun s => G s z) (uIcc a b) := fun z =>
      hG0.comp (continuousOn_id.prodMk continuousOn_const) (fun s hs => ⟨hs, mem_univ _⟩)
    obtain ⟨B1, hB1⟩ := hB 1 (by omega)
    have hdiff : ∀ s ∈ uIcc a b, ∀ z, HasFDerivAt (G s) (fderiv ℝ (G s) z) z := fun s hs z =>
      ((hC s hs).differentiable (by simp) z).hasFDerivAt
    have hHas : ∀ z : Phase, HasFDerivAt (fun z : Phase => ∫ s in a..b, G s z)
        (∫ s in a..b, fderiv ℝ (G s) z) z := by
      intro z
      refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (F' := fun z s => fderiv ℝ (G s) z)
        (bound := fun _ => B1) (s := univ) Filter.univ_mem ?_ ?_ ?_ ?_ intervalIntegrable_const ?_
      · exact Filter.Eventually.of_forall fun x =>
          ((hsz x).mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
      · exact (hsz z).intervalIntegrable
      · exact ((hF1z z).mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
      · refine ae_of_all _ fun t ht x _ => ?_
        have := hB1 t (uIoc_subset_uIcc ht) x
        rw [norm_iteratedFDeriv_one] at this
        exact this
      · exact ae_of_all _ fun t ht x _ => hdiff t (uIoc_subset_uIcc ht) x
    have hI_eq : fderiv ℝ (fun z : Phase => ∫ s in a..b, G s z) = fun z => ∫ s in a..b, fderiv ℝ (G s) z :=
      funext fun z => (hHas z).fderiv
    have hJ' : ∀ j ≤ n, ContinuousOn
        (fun p : ℝ × Phase => iteratedFDeriv ℝ j (fun y => fderiv ℝ (G p.1) y) p.2) (uIcc a b ×ˢ univ) := by
      intro j hj
      have h1 := (continuousMultilinearCurryRightEquiv' ℝ j Phase W).continuous.comp_continuousOn
        (hJ (j + 1) (by omega))
      refine h1.congr ?_
      intro p _
      simp only [Function.comp_apply]
      rw [prc5_fderiv_iter]
    have hB' : ∀ j ≤ n, ∃ B : ℝ, ∀ s ∈ uIcc a b, ∀ z : Phase,
        ‖iteratedFDeriv ℝ j (fun y => fderiv ℝ (G s) y) z‖ ≤ B := by
      intro j hj
      obtain ⟨B, hB'⟩ := hB (j + 1) (by omega)
      exact ⟨B, fun s hs z => by rw [norm_iteratedFDeriv_fderiv]; exact hB' s hs z⟩
    have hC' : ∀ s ∈ uIcc a b, ContDiff ℝ n (fun y => fderiv ℝ (G s) y) := fun s hs =>
      (hC s hs).fderiv_right (m := n) le_rfl
    obtain ⟨hc', hbd'⟩ := ih (Phase →L[ℝ] W) (fun s y => fderiv ℝ (G s) y) a b hC' hJ' hB'
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨⟨fun z => (hHas z).differentiableAt, fun h => absurd h (WithTop.natCast_ne_top n), ?_⟩, ?_⟩
    · rw [hI_eq]
      exact hc'
    intro j hj
    rcases j with _ | j
    · obtain ⟨B0, hB0⟩ := hB 0 (by omega)
      refine ⟨B0 * |b - a|, fun z => ?_⟩
      rw [norm_iteratedFDeriv_zero]
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
      have := hB0 t (uIoc_subset_uIcc ht) z
      rwa [norm_iteratedFDeriv_zero] at this
    · obtain ⟨B, hBj⟩ := hbd' j (by omega)
      refine ⟨B, fun z => ?_⟩
      rw [← norm_iteratedFDeriv_fderiv, hI_eq]
      exact hBj z

end ChaosF.Proofs
