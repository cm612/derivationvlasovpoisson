module

public import RieszChaos.ProofsB.VarSup.ProcessFieldMoment

@[expose] public section

open MeasureTheory

namespace RieszChaos.ProofsB

/-- A nonnegative kernel weight with the section and product moments used in
the field pair estimate. -/
structure VarSupPairWeight (μ : Measure Phase) (w : Phase → Phase → ℝ) (M : ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ w x y
  row : ∀ x, Integrable (fun y => (w x y) ^ (7 / 5 : ℝ)) μ
  col : ∀ y, Integrable (fun x => (w x y) ^ (7 / 5 : ℝ)) μ
  prod : Integrable (fun p : Phase × Phase => (w p.1 p.2) ^ (7 / 5 : ℝ)) (μ.prod μ)
  bound : (∫ p : Phase × Phase, (w p.1 p.2) ^ (7 / 5 : ℝ) ∂μ.prod μ) ≤ M ^ (7 / 5 : ℝ)

/-- Pointwise domination by a pair weight yields the corresponding field-pair
moment bound for a separately centered kernel. -/
theorem varSup_field_majorant {μ : Measure Phase} [IsProbabilityMeasure μ]
    {w : Phase → Phase → ℝ} {M L : ℝ} (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hw : VarSupPairWeight μ w M) {H : Phase → Phase → ℝ}
    (hm : Measurable (Function.uncurry H))
    (h₁ : ∀ y, ∫ x, H x y ∂μ = 0) (h₂ : ∀ x, ∫ y, H x y ∂μ = 0)
    (hb : ∀ x y, |H x y| ≤ L * w x y) :
    VarSupFieldPair μ H (L * M) := by
  have hpow (x y : Phase) : |H x y| ^ (7 / 5 : ℝ) ≤ L ^ (7 / 5 : ℝ) * (w x y) ^ (7 / 5 : ℝ) := by
    rw [← Real.mul_rpow hL (hw.nonneg x y)]
    exact Real.rpow_le_rpow (abs_nonneg _) (hb x y) (by norm_num)
  have hcont : Continuous (fun v : ℝ => |v| ^ (7 / 5 : ℝ)) :=
    (Real.continuous_rpow_const (by norm_num)).comp continuous_abs
  have hint {X : Type} [MeasurableSpace X] {ν : Measure X} {e v : X → ℝ}
      (he : Measurable e) (hv : Integrable v ν)
      (hb' : ∀ z, |e z| ^ (7 / 5 : ℝ) ≤ L ^ (7 / 5 : ℝ) * v z)
      (hpos : ∀ z, 0 ≤ v z) :
      Integrable (fun z => |e z| ^ (7 / 5 : ℝ)) ν := by
    refine (hv.const_mul (L ^ (7 / 5 : ℝ))).mono
      (hcont.measurable.comp he).aestronglyMeasurable ?_
    exact ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
        Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hL _) (hpos z))]
      exact hb' z
  have hprod : Integrable (fun p : Phase × Phase => |H p.1 p.2| ^ (7 / 5 : ℝ)) (μ.prod μ) :=
    hint hm hw.prod (fun p : Phase × Phase => hpow p.1 p.2) (fun p : Phase × Phase => Real.rpow_nonneg (hw.nonneg p.1 p.2) _)
  refine ⟨hm, h₁, h₂, ?_, ?_, hprod, ?_⟩
  · intro y
    exact hint (hm.comp (measurable_id.prodMk measurable_const)) (hw.col y)
      (fun x => hpow x y) (fun x => Real.rpow_nonneg (hw.nonneg x y) _)
  · intro x
    exact hint (hm.comp (measurable_const.prodMk measurable_id)) (hw.row x)
      (fun y => hpow x y) (fun y => Real.rpow_nonneg (hw.nonneg x y) _)
  · calc
      _ ≤ ∫ p : Phase × Phase, L ^ (7 / 5 : ℝ) * (w p.1 p.2) ^ (7 / 5 : ℝ) ∂μ.prod μ :=
        integral_mono hprod (hw.prod.const_mul _) (fun p => hpow p.1 p.2)
      _ ≤ (L * M) ^ (7 / 5 : ℝ) := by
        rw [integral_const_mul, Real.mul_rpow hL hM]
        exact mul_le_mul_of_nonneg_left hw.bound (Real.rpow_nonneg hL _)

end RieszChaos.ProofsB
