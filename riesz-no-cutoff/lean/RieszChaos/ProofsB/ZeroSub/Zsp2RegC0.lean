module

public import RieszChaos.Proofs.BeInitial
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-! # zsp_2: rectangle helpers for `Zsp2RegC` -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProduct InnerProductSpace ENNReal
open RieszChaos RieszChaos.Proofs

namespace RieszChaos.ProofsB

/-- A function on a product whose integrals over all measurable rectangles vanish is zero. -/
theorem zsp2r_ae_zero_of_rect {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {H : X × Y → ℝ} (hH : Integrable H (μ.prod ν))
    (h : ∀ A : Set X, MeasurableSet A → ∀ B : Set Y, MeasurableSet B →
      ∫ p in A ×ˢ B, H p ∂(μ.prod ν) = 0) :
    H =ᵐ[μ.prod ν] 0 := by
  have htot : ∫ p, H p ∂(μ.prod ν) = 0 := by
    have := h univ MeasurableSet.univ univ MeasurableSet.univ
    rwa [univ_prod_univ, setIntegral_univ] at this
  have key : ∀ s : Set (X × Y), MeasurableSet s → ∫ p in s, H p ∂(μ.prod ν) = 0 := by
    intro s hs
    refine MeasurableSpace.induction_on_inter
      (C := fun s _ => ∫ p in s, H p ∂(μ.prod ν) = 0)
      generateFrom_prod.symm isPiSystem_prod (by simp) ?_ ?_ ?_ s hs
    · rintro _ ⟨A, hA, B, hB, rfl⟩
      exact h A hA B hB
    · intro u hu ih
      have e := integral_add_compl hu hH
      rw [ih, htot, zero_add] at e
      exact e
    · intro u hd hm ih
      rw [integral_iUnion hm hd hH.integrableOn]
      simp [ih]
  exact hH.ae_eq_zero_of_forall_setIntegral_eq_zero (fun s hs _ => key s hs)

/-- The inner product of two row integrals, as an integral over a rectangle. -/
theorem zsp2r_triple {μ : Measure Phase} [IsProbabilityMeasure μ]
    {a b : Phase → Phase → ℝ}
    (ham : Continuous fun p : Phase × Phase => a p.1 p.2)
    (hbm : Continuous fun p : Phase × Phase => b p.1 p.2)
    {W : Phase → ℝ} (hW : Integrable W μ) {C : ℝ}
    (hab : ∀ x z w, |a x z * b x w| ≤ C * (W x * (W z * W w)))
    {A B : Set Phase} :
    ∫ x, (∫ z in A, a x z ∂μ) * (∫ w in B, b x w ∂μ) ∂μ =
      ∫ q in A ×ˢ B, (∫ x, a x q.1 * b x q.2 ∂μ) ∂(μ.prod μ) := by
  have hm : Continuous fun p : Phase × (Phase × Phase) => a p.1 p.2.1 * b p.1 p.2.2 :=
    (ham.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).mul
      (hbm.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
  have hint : Integrable (fun p : Phase × (Phase × Phase) => a p.1 p.2.1 * b p.1 p.2.2)
      (μ.prod ((μ.prod μ).restrict (A ×ˢ B))) := by
    have hbound : Integrable (fun p : Phase × (Phase × Phase) =>
        C * (W p.1 * (W p.2.1 * W p.2.2))) (μ.prod ((μ.prod μ).restrict (A ×ˢ B))) :=
      (hW.mul_prod ((hW.mul_prod hW).restrict (s := A ×ˢ B))).const_mul C
    exact hbound.mono' hm.aestronglyMeasurable
      (Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hab _ _ _)
  rw [← integral_integral_swap (f := fun x (q : Phase × Phase) => a x q.1 * b x q.2) hint]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  show _ = ∫ q in A ×ˢ B, a x q.1 * b x q.2 ∂(μ.prod μ)
  rw [← Measure.prod_restrict]
  exact (integral_prod_mul (a x) (b x)).symm

end RieszChaos.ProofsB
