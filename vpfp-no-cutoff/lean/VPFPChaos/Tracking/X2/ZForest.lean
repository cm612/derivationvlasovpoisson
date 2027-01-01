module

public import VPFPChaos.Tracking.X2.KernelMajorant
public import VPFPChaos.Tracking.X2.ZLeafDensity
public import Mathlib.MeasureTheory.Integral.Marginal

/-!
# X2 Z_* support: sequential leaf integration
-/

@[expose] public section

namespace VPFPChaos.Tracking.X2

open CoulombCutoff MeasureTheory ProbabilityTheory Set Classical
open VPFPChaos.Tracking.Interface
open scoped NNReal ENNReal

/-- Integrate out one leaf while holding the remaining forest factors fixed. -/
lemma trkX2_leaf_step {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Measure Phase} [IsProbabilityMeasure μ]
    {c : ℝ} {N : ℕ} {β : ℝ≥0∞}
    (hleaf : ∀ y : Pos, ∫⁻ z : Phase, trkX2_wpos c N z.1 y ∂μ ≤ β)
    {l p : ι} (hlp : l ≠ p)
    {G : (ι → Phase) → ℝ≥0∞} (hG : Measurable G)
    (hindep : ∀ (X : ι → Phase) (z : Phase), G (Function.update X l z) = G X) :
    ∫⁻ X : ι → Phase,
        trkX2_wpos c N (X l).1 (X p).1 * G X
        ∂(Measure.pi fun _ : ι => μ)
      ≤ β * ∫⁻ X : ι → Phase, G X ∂(Measure.pi fun _ : ι => μ) := by
  let W : (ι → Phase) → ℝ≥0∞ := fun X => trkX2_wpos c N (X l).1 (X p).1
  have hW : Measurable W := by
    have hf : Measurable fun X : ι → Phase => (X l).1 := measurable_fst.comp (measurable_pi_apply l)
    have hg : Measurable fun X : ι → Phase => (X p).1 := measurable_fst.comp (measurable_pi_apply p)
    exact trkX2_measurable_wpos_comp c N hf hg
  have hH : Measurable fun X : ι → Phase => W X * G X := hW.mul hG
  have hβG : Measurable fun X : ι → Phase => β * G X := measurable_const.mul hG
  have hpoint : lmarginal (fun _ : ι => μ) ({l} : Finset ι)
      (fun X : ι → Phase => W X * G X)
      ≤ lmarginal (fun _ : ι => μ) ({l} : Finset ι) (fun X : ι → Phase => β * G X) := by
    intro X
    simp only [lmarginal_singleton]
    have hinner : ∀ z : Phase,
        (W (Function.update X l z) * G (Function.update X l z))
          = trkX2_wpos c N z.1 (X p).1 * G X := by
      intro z
      have hlval : Function.update X l z l = z := Function.update_self l z X
      have hpval : Function.update X l z p = X p :=
        Function.update_of_ne (a := p) (a' := l) (Ne.symm hlp) z X
      simp only [W, hlval, hpval, hindep X z]
    calc ∫⁻ z : Phase, (W (Function.update X l z) * G (Function.update X l z)) ∂μ
        = ∫⁻ z : Phase, trkX2_wpos c N z.1 (X p).1 * G X ∂μ :=
          lintegral_congr hinner
      _ = (∫⁻ z : Phase, trkX2_wpos c N z.1 (X p).1 ∂μ) * G X := by
          rw [lintegral_mul_const'' (G X)]
          exact ((trkX2_measurable_wpos_left c N (X p).1).comp measurable_fst).aemeasurable
      _ ≤ β * G X := by
          exact mul_le_mul_of_nonneg_right (hleaf (X p).1) (by positivity)
      _ = ∫⁻ z : Phase, β * G (Function.update X l z) ∂μ := by
          have : ∀ z : Phase, G (Function.update X l z) = G X := fun z => hindep X z
          simp only [this]
          rw [lintegral_const]
          simp [measure_univ]
  calc ∫⁻ X : ι → Phase, W X * G X ∂(Measure.pi fun _ : ι => μ)
      ≤ ∫⁻ X : ι → Phase, β * G X ∂(Measure.pi fun _ : ι => μ) :=
        lintegral_le_of_lmarginal_le (μ := fun _ : ι => μ) ({l} : Finset ι) hH hβG hpoint
    _ = β * ∫⁻ X : ι → Phase, G X ∂(Measure.pi fun _ : ι => μ) := by
        rw [lintegral_const_mul'' β hG.aemeasurable]


/-- Sequential leaf integration bounds a forest product by the leaf budget to its length. -/
lemma trkX2_forest_integral_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Measure Phase} [IsProbabilityMeasure μ]
    {c : ℝ} {N : ℕ} {β : ℝ≥0∞}
    (hleaf : ∀ y : Pos, ∫⁻ z : Phase, trkX2_wpos c N z.1 y ∂μ ≤ β) :
    ∀ (m : ℕ) (l p : Fin m → ι), Function.Injective l →
      (∀ t s : Fin m, s ≤ t → p t ≠ l s) →
      ∫⁻ X : ι → Phase,
          ∏ t : Fin m, trkX2_wpos c N (X (l t)).1 (X (p t)).1
          ∂(Measure.pi fun _ : ι => μ)
        ≤ β ^ m := by
  intro m
  induction m with
  | zero =>
    intro l p hl hp
    simp
  | succ m ih =>
    intro l p hl hp
    have hprod : (fun X : ι → Phase =>
        ∏ t : Fin (m + 1), trkX2_wpos c N (X (l t)).1 (X (p t)).1)
        = fun X : ι → Phase =>
            trkX2_wpos c N (X (l 0)).1 (X (p 0)).1 *
              ∏ t : Fin m, trkX2_wpos c N (X (l t.succ)).1 (X (p t.succ)).1 := by
      funext X
      exact Fin.prod_univ_succ (fun t : Fin (m + 1) =>
        trkX2_wpos c N (X (l t)).1 (X (p t)).1)
    rw [hprod]
    let G : (ι → Phase) → ℝ≥0∞ := fun X =>
      ∏ t : Fin m, trkX2_wpos c N (X (l t.succ)).1 (X (p t.succ)).1
    have hG : Measurable G := by
      apply Finset.measurable_prod
      intro t _
      have hf : Measurable fun X : ι → Phase => (X (l t.succ)).1 :=
        measurable_fst.comp (measurable_pi_apply (l t.succ))
      have hg : Measurable fun X : ι → Phase => (X (p t.succ)).1 :=
        measurable_fst.comp (measurable_pi_apply (p t.succ))
      exact trkX2_measurable_wpos_comp c N hf hg
    have hlp : l 0 ≠ p 0 := (hp 0 0 le_rfl).symm
    have hindep : ∀ (X : ι → Phase) (z : Phase), G (Function.update X (l 0) z) = G X := by
      intro X z
      apply Finset.prod_congr rfl
      intro t _
      have hne_l : l t.succ ≠ l 0 := by
        intro h
        have h' := hl h
        exact Fin.succ_ne_zero t h'
      have hne_p : p t.succ ≠ l 0 := hp t.succ 0 (Nat.zero_le _)
      change trkX2_wpos c N ((Function.update X (l 0) z) (l t.succ)).1
          ((Function.update X (l 0) z) (p t.succ)).1
        = trkX2_wpos c N (X (l t.succ)).1 (X (p t.succ)).1
      rw [Function.update_of_ne (a := l t.succ) (a' := l 0) hne_l z X,
        Function.update_of_ne (a := p t.succ) (a' := l 0) hne_p z X]
    have hstep0 := trkX2_leaf_step (c := c) (N := N) (β := β) hleaf hlp hG hindep
    have hstep : ∫⁻ X : ι → Phase,
          trkX2_wpos c N (X (l 0)).1 (X (p 0)).1 * G X
          ∂(Measure.pi fun _ : ι => μ)
        ≤ β * ∫⁻ X : ι → Phase, G X ∂(Measure.pi fun _ : ι => μ) := by
      simpa [G] using hstep0
    have hl' : Function.Injective fun t : Fin m => l t.succ := by
      intro a b h
      exact Fin.succ_injective _ (hl h)
    have hp' : ∀ t s : Fin m, s ≤ t → p t.succ ≠ l s.succ := by
      intro t s hst
      exact hp t.succ s.succ (Fin.succ_le_succ_iff.mpr hst)
    have hGint : ∫⁻ X : ι → Phase, G X ∂(Measure.pi fun _ : ι => μ) ≤ β ^ m :=
      ih (fun t : Fin m => l t.succ) (fun t : Fin m => p t.succ) hl' hp'
    calc ∫⁻ X : ι → Phase,
          trkX2_wpos c N (X (l 0)).1 (X (p 0)).1 * G X
          ∂(Measure.pi fun _ : ι => μ)
        ≤ β * ∫⁻ X : ι → Phase, G X ∂(Measure.pi fun _ : ι => μ) := hstep
      _ ≤ β * β ^ m := mul_le_mul_of_nonneg_left hGint (by positivity)
      _ = β ^ (m + 1) := by rw [pow_succ, mul_comm]

end VPFPChaos.Tracking.X2
