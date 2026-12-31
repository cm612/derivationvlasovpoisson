module

public import VPFPChaos.Tracking.X2.DCompLeaf
public import Mathlib.MeasureTheory.Integral.Marginal

/-!
# X2: sequential leaf integration for the edge indicator

This is the indicator analogue of `trkX2_forest_integral_le`: along any leaf-removal
ordering of a forest, the product of close-pair indicators integrates to at most
`β ^ m`, where `β` bounds the one-leaf integral.
-/

@[expose] public section

namespace VPFPChaos.Tracking.X2

open CoulombCutoff MeasureTheory ProbabilityTheory Set Classical
open VPFPChaos.Tracking.Interface
open scoped NNReal ENNReal

/-- Integrate out one leaf of a close-pair forest indicator. -/
lemma trkX2_eind_leaf_step {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ν : Measure Pos} [IsProbabilityMeasure ν]
    {c : ℝ} {N : ℕ} {β : ℝ≥0∞}
    (hleaf : ∀ y : Pos, ∫⁻ x : Pos, trkX2_eind c N x y ∂ν ≤ β)
    {l p : ι} (hlp : l ≠ p)
    {G : (ι → Pos) → ℝ≥0∞} (hG : Measurable G)
    (hindep : ∀ (X : ι → Pos) (z : Pos), G (Function.update X l z) = G X) :
    ∫⁻ X : ι → Pos,
        trkX2_eind c N (X l) (X p) * G X
        ∂(Measure.pi fun _ : ι => ν)
      ≤ β * ∫⁻ X : ι → Pos, G X ∂(Measure.pi fun _ : ι => ν) := by
  let W : (ι → Pos) → ℝ≥0∞ := fun X => trkX2_eind c N (X l) (X p)
  have hW : Measurable W :=
    trkX2_measurable_eind_comp c N (measurable_pi_apply l) (measurable_pi_apply p)
  have hH : Measurable fun X : ι → Pos => W X * G X := hW.mul hG
  have hβG : Measurable fun X : ι → Pos => β * G X := measurable_const.mul hG
  have hpoint : lmarginal (fun _ : ι => ν) ({l} : Finset ι)
      (fun X : ι → Pos => W X * G X)
      ≤ lmarginal (fun _ : ι => ν) ({l} : Finset ι) (fun X : ι → Pos => β * G X) := by
    intro X
    simp only [lmarginal_singleton]
    have hinner : ∀ z : Pos,
        (W (Function.update X l z) * G (Function.update X l z))
          = trkX2_eind c N z (X p) * G X := by
      intro z
      have hlval : Function.update X l z l = z := Function.update_self l z X
      have hpval : Function.update X l z p = X p :=
        Function.update_of_ne (a := p) (a' := l) (Ne.symm hlp) z X
      simp only [W, hlval, hpval, hindep X z]
    calc ∫⁻ z : Pos, (W (Function.update X l z) * G (Function.update X l z)) ∂ν
        = ∫⁻ z : Pos, trkX2_eind c N z (X p) * G X ∂ν :=
          lintegral_congr hinner
      _ = (∫⁻ z : Pos, trkX2_eind c N z (X p) ∂ν) * G X := by
          rw [lintegral_mul_const'' (G X)]
          exact ((trkX2_measurable_eind_left c N (X p)).aemeasurable)
      _ ≤ β * G X := by
          exact mul_le_mul_of_nonneg_right (hleaf (X p)) (by positivity)
      _ = ∫⁻ z : Pos, β * G (Function.update X l z) ∂ν := by
          have : ∀ z : Pos, G (Function.update X l z) = G X := fun z => hindep X z
          simp only [this]
          rw [lintegral_const]
          simp [measure_univ]
  calc ∫⁻ X : ι → Pos, W X * G X ∂(Measure.pi fun _ : ι => ν)
      ≤ ∫⁻ X : ι → Pos, β * G X ∂(Measure.pi fun _ : ι => ν) :=
        lintegral_le_of_lmarginal_le (μ := fun _ : ι => ν) ({l} : Finset ι) hH hβG hpoint
    _ = β * ∫⁻ X : ι → Pos, G X ∂(Measure.pi fun _ : ι => ν) := by
        rw [lintegral_const_mul'' β hG.aemeasurable]

/-- Sequential leaf integration for the edge indicator. -/
lemma trkX2_eind_forest_integral_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ν : Measure Pos} [IsProbabilityMeasure ν]
    {c : ℝ} {N : ℕ} {β : ℝ≥0∞}
    (hleaf : ∀ y : Pos, ∫⁻ x : Pos, trkX2_eind c N x y ∂ν ≤ β) :
    ∀ (m : ℕ) (l p : Fin m → ι), Function.Injective l →
      (∀ t s : Fin m, s ≤ t → p t ≠ l s) →
      ∫⁻ X : ι → Pos,
          ∏ t : Fin m, trkX2_eind c N (X (l t)) (X (p t))
          ∂(Measure.pi fun _ : ι => ν)
        ≤ β ^ m := by
  intro m
  induction m with
  | zero =>
    intro l p hl hp
    simp
  | succ m ih =>
    intro l p hl hp
    have hprod : (fun X : ι → Pos =>
        ∏ t : Fin (m + 1), trkX2_eind c N (X (l t)) (X (p t)))
        = fun X : ι → Pos =>
            trkX2_eind c N (X (l 0)) (X (p 0)) *
              ∏ t : Fin m, trkX2_eind c N (X (l t.succ)) (X (p t.succ)) := by
      funext X
      exact Fin.prod_univ_succ (fun t : Fin (m + 1) =>
        trkX2_eind c N (X (l t)) (X (p t)))
    rw [hprod]
    let G : (ι → Pos) → ℝ≥0∞ := fun X =>
      ∏ t : Fin m, trkX2_eind c N (X (l t.succ)) (X (p t.succ))
    have hG : Measurable G := by
      apply Finset.measurable_prod
      intro t _
      exact trkX2_measurable_eind_comp c N
        (measurable_pi_apply (l t.succ)) (measurable_pi_apply (p t.succ))
    have hlp : l 0 ≠ p 0 := (hp 0 0 le_rfl).symm
    have hindep : ∀ (X : ι → Pos) (z : Pos), G (Function.update X (l 0) z) = G X := by
      intro X z
      apply Finset.prod_congr rfl
      intro t _
      have hne_l : l t.succ ≠ l 0 := by
        intro h
        have h' := hl h
        exact Fin.succ_ne_zero t h'
      have hne_p : p t.succ ≠ l 0 := hp t.succ 0 (Nat.zero_le _)
      change trkX2_eind c N ((Function.update X (l 0) z) (l t.succ))
          ((Function.update X (l 0) z) (p t.succ))
        = trkX2_eind c N (X (l t.succ)) (X (p t.succ))
      rw [Function.update_of_ne (a := l t.succ) (a' := l 0) hne_l z X,
        Function.update_of_ne (a := p t.succ) (a' := l 0) hne_p z X]
    have hstep := trkX2_eind_leaf_step (c := c) (N := N) (β := β) hleaf hlp hG hindep
    have hl' : Function.Injective fun t : Fin m => l t.succ := by
      intro a b h
      exact Fin.succ_injective _ (hl h)
    have hp' : ∀ t s : Fin m, s ≤ t → p t.succ ≠ l s.succ := by
      intro t s hst
      exact hp t.succ s.succ (Fin.succ_le_succ_iff.mpr hst)
    have hGint : ∫⁻ X : ι → Pos, G X ∂(Measure.pi fun _ : ι => ν) ≤ β ^ m :=
      ih (fun t : Fin m => l t.succ) (fun t : Fin m => p t.succ) hl' hp'
    calc ∫⁻ X : ι → Pos,
          trkX2_eind c N (X (l 0)) (X (p 0)) * G X
          ∂(Measure.pi fun _ : ι => ν)
        ≤ β * ∫⁻ X : ι → Pos, G X ∂(Measure.pi fun _ : ι => ν) := hstep
      _ ≤ β * β ^ m := mul_le_mul_of_nonneg_left hGint (by positivity)
      _ = β ^ (m + 1) := by rw [pow_succ, mul_comm]

end VPFPChaos.Tracking.X2
