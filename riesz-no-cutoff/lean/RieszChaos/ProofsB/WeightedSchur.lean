module

public import RieszChaos.ProofsB.FlatBasic

/-!
# Weighted Schur test

A bounded operator on `L²(μ)` from a measurable kernel and a positive weight
`w`, under the two weighted Schur bounds
`∫ |K(x,y)| w(y) dμ(y) ≤ Cr w(x)` and
`∫ |K(x,y)| w(x) dμ(x) ≤ Cc w(y)`.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal NNReal
open RieszChaos.Proofs

namespace RieszChaos.FlatM4

variable {X : Type*} [MeasurableSpace X]

/-- Pointwise weighted Cauchy–Schwarz: weights `w` and `w⁻¹` split the
kernel. -/
theorem ws_pointwise {μ : Measure X} {K : X → X → ℝ} {w : X → ℝ}
    (hKm : Measurable (Function.uncurry K)) (hwpos : ∀ y, 0 < w y)
    (hwmeas : Measurable w) (f : X → ℝ) (hf : AEMeasurable f μ) (x : X) :
    ‖∫ y, K x y * f y ∂μ‖ₑ ^ 2 ≤
      (∫⁻ y, ‖K x y‖ₑ * ENNReal.ofReal (w y) ∂μ) *
        ∫⁻ y, ‖K x y‖ₑ * (ENNReal.ofReal (w y))⁻¹ * ‖f y‖ₑ ^ 2 ∂μ := by
  let W : X → ENNReal := fun y => ENNReal.ofReal (w y)
  have hmx : AEMeasurable (fun y => ‖K x y‖ₑ) μ :=
    ((hKm.comp (measurable_const.prodMk measurable_id)).eNorm).aemeasurable
  have hWmeas : Measurable W := hwmeas.ennreal_ofReal
  have hW0 : ∀ y, W y ≠ 0 := fun y => by
    dsimp [W]
    exact ENNReal.ofReal_ne_zero_iff.mpr (hwpos y)
  have hWtop : ∀ y, W y ≠ ⊤ := fun y => by simp [W]
  let a : X → ENNReal := fun y => ‖K x y‖ₑ * W y
  let b : X → ENNReal := fun y => ‖f y‖ₑ * (W y)⁻¹
  have ha : AEMeasurable a μ := hmx.mul hWmeas.aemeasurable
  have hb : AEMeasurable b μ := hf.eNorm.mul hWmeas.inv.aemeasurable
  have hcs := op_lintegral_cs (μ := μ) ha hb
  have heq1 : ∀ y, a y * b y = ‖K x y‖ₑ * ‖f y‖ₑ := by
    intro y
    have hmul : W y * (W y)⁻¹ = 1 := ENNReal.mul_inv_cancel (hW0 y) (hWtop y)
    dsimp [a, b]
    calc (‖K x y‖ₑ * W y) * (‖f y‖ₑ * (W y)⁻¹)
        = ‖K x y‖ₑ * (W y * ((W y)⁻¹ * ‖f y‖ₑ)) := by ac_rfl
      _ = ‖K x y‖ₑ * ‖f y‖ₑ := by rw [ENNReal.mul_inv_cancel_left (hW0 y) (hWtop y)]
  have heq2 : ∀ y, a y * b y ^ 2 =
      ‖K x y‖ₑ * (W y)⁻¹ * ‖f y‖ₑ ^ 2 := by
    intro y
    have hmul : W y * (W y)⁻¹ = 1 := ENNReal.mul_inv_cancel (hW0 y) (hWtop y)
    dsimp [a, b]
    rw [mul_pow]
    calc (‖K x y‖ₑ * W y) * (‖f y‖ₑ ^ 2 * (W y)⁻¹ ^ 2)
        = ‖K x y‖ₑ * (W y * ((W y)⁻¹ * ((W y)⁻¹ * ‖f y‖ₑ ^ 2))) := by
            rw [sq, sq]
            ac_rfl
      _ = ‖K x y‖ₑ * ((W y)⁻¹ * ‖f y‖ₑ ^ 2) := by
            rw [ENNReal.mul_inv_cancel_left (hW0 y) (hWtop y)]
      _ = ‖K x y‖ₑ * (W y)⁻¹ * ‖f y‖ₑ ^ 2 := by rw [mul_assoc]
  have hnorm : ‖∫ y, K x y * f y ∂μ‖ₑ ≤ ∫⁻ y, a y * b y ∂μ := by
    calc ‖∫ y, K x y * f y ∂μ‖ₑ
        ≤ ∫⁻ y, ‖K x y * f y‖ₑ ∂μ := eNorm_integral_le_lintegral_eNorm _
      _ = ∫⁻ y, ‖K x y‖ₑ * ‖f y‖ₑ ∂μ := by
            exact lintegral_congr fun y => eNorm_mul _ _
      _ = ∫⁻ y, a y * b y ∂μ := by
            exact lintegral_congr fun y => (heq1 y).symm
  calc ‖∫ y, K x y * f y ∂μ‖ₑ ^ 2
      ≤ (∫⁻ y, a y * b y ∂μ) ^ 2 := pow_le_pow_left₀ zero_le hnorm 2
    _ ≤ (∫⁻ y, a y ∂μ) * ∫⁻ y, a y * b y ^ 2 ∂μ := hcs
    _ = (∫⁻ y, ‖K x y‖ₑ * ENNReal.ofReal (w y) ∂μ) *
        ∫⁻ y, ‖K x y‖ₑ * (ENNReal.ofReal (w y))⁻¹ * ‖f y‖ₑ ^ 2 ∂μ := by
          dsimp [a, b, W]
          congr 1
          exact lintegral_congr fun y => heq2 y

/-- Weighted integrated Schur bound. -/
theorem ws_lintegral_sq {μ : Measure X} [SFinite μ] {K : X → X → ℝ} {w : X → ℝ}
    (hKm : Measurable (Function.uncurry K)) (hwpos : ∀ y, 0 < w y)
    (hwmeas : Measurable w) {Cr Cc : NNReal}
    (hrow : ∀ᵐ x ∂μ, ∫⁻ y, ‖K x y‖ₑ * ENNReal.ofReal (w y) ∂μ ≤
      (Cr : ENNReal) * ENNReal.ofReal (w x))
    (hcol : ∀ᵐ y ∂μ, ∫⁻ x, ‖K x y‖ₑ * ENNReal.ofReal (w x) ∂μ ≤
      (Cc : ENNReal) * ENNReal.ofReal (w y))
    (f : X → ℝ) (hf : AEMeasurable f μ) :
    ∫⁻ x, ‖∫ y, K x y * f y ∂μ‖ₑ ^ 2 ∂μ ≤
      (Cr : ENNReal) * ((Cc : ENNReal) * ∫⁻ y, ‖f y‖ₑ ^ 2 ∂μ) := by
  let W : X → ENNReal := fun y => ENNReal.ofReal (w y)
  let g : X → X → ENNReal := fun x y => ‖K x y‖ₑ * (W y)⁻¹ * ‖f y‖ₑ ^ 2
  have hWmeas : Measurable W := hwmeas.ennreal_ofReal
  have hW0 : ∀ y, W y ≠ 0 := fun y => by
    dsimp [W]
    exact ENNReal.ofReal_ne_zero_iff.mpr (hwpos y)
  have hWtop : ∀ y, W y ≠ ⊤ := fun y => by simp [W]
  have hm : Measurable (fun p : X × X => ‖K p.1 p.2‖ₑ) := hKm.eNorm
  have hmy : ∀ x, Measurable (fun y => ‖K x y‖ₑ) := fun x =>
    hm.comp (measurable_const.prodMk measurable_id)
  have hF2 : AEMeasurable
      (fun p : X × X => W p.1 * (‖K p.1 p.2‖ₑ * (W p.2)⁻¹ * ‖f p.2‖ₑ ^ 2))
      (μ.prod μ) := by
    have hW1 : Measurable (fun p : X × X => W p.1) := hWmeas.comp measurable_fst
    have hW2 : Measurable (fun p : X × X => (W p.2)⁻¹) :=
      hWmeas.inv.comp measurable_snd
    have hf2 : AEMeasurable (fun p : X × X => ‖f p.2‖ₑ ^ 2) (μ.prod μ) :=
      (hf.eNorm.comp_snd).pow_const 2
    exact (hW1.aemeasurable.mul ((hm.aemeasurable.mul hW2.aemeasurable).mul hf2))
  have hFsym : AEMeasurable
      (fun p : X × X => (‖K p.1 p.2‖ₑ * W p.1) * ((W p.2)⁻¹ * ‖f p.2‖ₑ ^ 2))
      (μ.prod μ) := by
    have hW1 : Measurable (fun p : X × X => W p.1) := hWmeas.comp measurable_fst
    have hW2 : Measurable (fun p : X × X => (W p.2)⁻¹) :=
      hWmeas.inv.comp measurable_snd
    have hf2 : AEMeasurable (fun p : X × X => ‖f p.2‖ₑ ^ 2) (μ.prod μ) :=
      (hf.eNorm.comp_snd).pow_const 2
    have hK_W : AEMeasurable (fun p : X × X => ‖K p.1 p.2‖ₑ * W p.1) (μ.prod μ) :=
      hm.aemeasurable.mul hW1.aemeasurable
    have hW2f : AEMeasurable (fun p : X × X => (W p.2)⁻¹ * ‖f p.2‖ₑ ^ 2) (μ.prod μ) :=
      hW2.aemeasurable.mul hf2
    exact hK_W.mul hW2f
  calc ∫⁻ x, ‖∫ y, K x y * f y ∂μ‖ₑ ^ 2 ∂μ
      ≤ ∫⁻ x, ((∫⁻ y, ‖K x y‖ₑ * W y ∂μ) * (∫⁻ y, g x y ∂μ)) ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hrow] with x hx
        have hp := ws_pointwise (μ := μ) hKm hwpos hwmeas f hf x
        refine hp.trans ?_
        gcongr
    _ ≤ ∫⁻ x, ((Cr : ENNReal) * W x) * (∫⁻ y, g x y ∂μ) ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hrow] with x hx
        exact mul_le_mul_left hx _
    _ = (Cr : ENNReal) * ∫⁻ x, ∫⁻ y, W x * g x y ∂μ ∂μ := by
        have h1 : (fun x : X => ((Cr : ENNReal) * W x) * (∫⁻ y, g x y ∂μ)) =
            fun x : X => (Cr : ENNReal) * (W x * (∫⁻ y, g x y ∂μ)) := by
          funext x; rw [mul_assoc]
        rw [h1, lintegral_const_mul' (Cr : ENNReal)
          (fun x : X => W x * (∫⁻ y, g x y ∂μ)) ENNReal.coe_ne_top]
        refine congrArg (fun z => (Cr : ENNReal) * z) ?_
        refine lintegral_congr fun x => ?_
        exact (lintegral_const_mul' (W x) (fun y => g x y) (hWtop x)).symm
    _ = (Cr : ENNReal) * ∫⁻ p : X × X,
          W p.1 * (‖K p.1 p.2‖ₑ * (W p.2)⁻¹ * ‖f p.2‖ₑ ^ 2) ∂(μ.prod μ) := by
        refine congrArg (fun z => (Cr : ENNReal) * z) ?_
        exact (lintegral_prod (fun p : X × X =>
          W p.1 * (‖K p.1 p.2‖ₑ * (W p.2)⁻¹ * ‖f p.2‖ₑ ^ 2)) hF2).symm
    _ = (Cr : ENNReal) * ∫⁻ y, ∫⁻ x,
          (‖K x y‖ₑ * W x) * ((W y)⁻¹ * ‖f y‖ₑ ^ 2) ∂μ ∂μ := by
        refine congrArg (fun z => (Cr : ENNReal) * z) ?_
        have hpoint : (fun p : X × X =>
            W p.1 * (‖K p.1 p.2‖ₑ * (W p.2)⁻¹ * ‖f p.2‖ₑ ^ 2)) =
            fun p : X × X =>
              (‖K p.1 p.2‖ₑ * W p.1) * ((W p.2)⁻¹ * ‖f p.2‖ₑ ^ 2) := by
          funext p; ring
        rw [hpoint]
        exact lintegral_prod_symm _ hFsym
    _ ≤ (Cr : ENNReal) * ((Cc : ENNReal) * ∫⁻ y, ‖f y‖ₑ ^ 2 ∂μ) := by
      have hWfun : Measurable (fun x : X => W x) := hWmeas
      have hinner_le : ∫⁻ y, ∫⁻ x, (‖K x y‖ₑ * W x) *
          ((W y)⁻¹ * ‖f y‖ₑ ^ 2) ∂μ ∂μ ≤
          (Cc : ENNReal) * ∫⁻ y, ‖f y‖ₑ ^ 2 ∂μ := by
        calc
          ∫⁻ y, ∫⁻ x, (‖K x y‖ₑ * W x) * ((W y)⁻¹ * ‖f y‖ₑ ^ 2) ∂μ ∂μ
              ≤ ∫⁻ y, (Cc : ENNReal) * ‖f y‖ₑ ^ 2 ∂μ := by
                refine lintegral_mono_ae ?_
                filter_upwards [hcol] with y hy
                have hKrow : Measurable (fun x => ‖K x y‖ₑ) :=
                  hm.comp (measurable_id.prodMk measurable_const)
                have hy' : ∫⁻ x, ‖K x y‖ₑ * W x ∂μ ≤ (Cc : ENNReal) * W y := by
                  simpa [W] using hy
                calc
                  ∫⁻ x, (‖K x y‖ₑ * W x) * ((W y)⁻¹ * ‖f y‖ₑ ^ 2) ∂μ
                      = (∫⁻ x, ‖K x y‖ₑ * W x ∂μ) *
                          ((W y)⁻¹ * ‖f y‖ₑ ^ 2) := by
                        exact lintegral_mul_const'' _ (hKrow.mul hWfun).aemeasurable
                  _ ≤ ((Cc : ENNReal) * W y) * ((W y)⁻¹ * ‖f y‖ₑ ^ 2) := by
                        exact mul_le_mul_of_nonneg_right hy' bot_le
                  _ = (Cc : ENNReal) * ‖f y‖ₑ ^ 2 := by
                        rw [mul_assoc, ENNReal.mul_inv_cancel_left (hW0 y) (hWtop y)]
          _ = (Cc : ENNReal) * ∫⁻ y, ‖f y‖ₑ ^ 2 ∂μ := by
                rw [lintegral_const_mul' (Cc : ENNReal)
                  (fun y => ‖f y‖ₑ ^ 2) ENNReal.coe_ne_top]
      exact mul_le_mul_of_nonneg_left hinner_le bot_le


/-- Weighted `L¹` Cauchy–Schwarz without Bochner integrability assumptions. -/
theorem ws_lint_cs {μ : Measure X} {K : X → X → ℝ} {w : X → ℝ}
    (hKm : Measurable (Function.uncurry K)) (hwpos : ∀ y, 0 < w y)
    (hwmeas : Measurable w) (f : X → ℝ) (hf : AEMeasurable f μ) (x : X) :
    (∫⁻ y, ‖K x y‖ₑ * ‖f y‖ₑ ∂μ) ^ 2 ≤
      (∫⁻ y, ‖K x y‖ₑ * ENNReal.ofReal (w y) ∂μ) *
        ∫⁻ y, ‖K x y‖ₑ * (ENNReal.ofReal (w y))⁻¹ * ‖f y‖ₑ ^ 2 ∂μ := by
  let W : X → ENNReal := fun y => ENNReal.ofReal (w y)
  let a : X → ENNReal := fun y => ‖K x y‖ₑ * W y
  let b : X → ENNReal := fun y => ‖f y‖ₑ * (W y)⁻¹
  have hmx : AEMeasurable (fun y => ‖K x y‖ₑ) μ :=
    ((hKm.comp (measurable_const.prodMk measurable_id)).eNorm).aemeasurable
  have hWmeas : Measurable W := hwmeas.ennreal_ofReal
  have hW0 : ∀ y, W y ≠ 0 := fun y => by
    dsimp [W]
    exact ENNReal.ofReal_ne_zero_iff.mpr (hwpos y)
  have hWtop : ∀ y, W y ≠ ⊤ := fun y => by simp [W]
  have ha : AEMeasurable a μ := hmx.mul hWmeas.aemeasurable
  have hb : AEMeasurable b μ := hf.eNorm.mul hWmeas.inv.aemeasurable
  have hcs := op_lintegral_cs (μ := μ) ha hb
  have heq1 : ∀ y, a y * b y = ‖K x y‖ₑ * ‖f y‖ₑ := by
    intro y
    dsimp [a, b]
    calc (‖K x y‖ₑ * W y) * (‖f y‖ₑ * (W y)⁻¹)
        = ‖K x y‖ₑ * (W y * ((W y)⁻¹ * ‖f y‖ₑ)) := by ac_rfl
      _ = ‖K x y‖ₑ * ‖f y‖ₑ := by
            rw [ENNReal.mul_inv_cancel_left (hW0 y) (hWtop y)]
  have heq2 : ∀ y, a y * b y ^ 2 =
      ‖K x y‖ₑ * (W y)⁻¹ * ‖f y‖ₑ ^ 2 := by
    intro y
    dsimp [a, b]
    rw [mul_pow]
    calc (‖K x y‖ₑ * W y) * (‖f y‖ₑ ^ 2 * (W y)⁻¹ ^ 2)
        = ‖K x y‖ₑ * (W y * ((W y)⁻¹ * ((W y)⁻¹ * ‖f y‖ₑ ^ 2))) := by
            rw [sq, sq]; ac_rfl
      _ = ‖K x y‖ₑ * ((W y)⁻¹ * ‖f y‖ₑ ^ 2) := by
            rw [ENNReal.mul_inv_cancel_left (hW0 y) (hWtop y)]
      _ = ‖K x y‖ₑ * (W y)⁻¹ * ‖f y‖ₑ ^ 2 := by rw [mul_assoc]
  calc (∫⁻ y, ‖K x y‖ₑ * ‖f y‖ₑ ∂μ) ^ 2
      = (∫⁻ y, a y * b y ∂μ) ^ 2 := by
          congr 1
          exact lintegral_congr fun y => (heq1 y).symm
    _ ≤ (∫⁻ y, a y ∂μ) * ∫⁻ y, a y * b y ^ 2 ∂μ := hcs
    _ = (∫⁻ y, ‖K x y‖ₑ * ENNReal.ofReal (w y) ∂μ) *
        ∫⁻ y, ‖K x y‖ₑ * (ENNReal.ofReal (w y))⁻¹ * ‖f y‖ₑ ^ 2 ∂μ := by
          dsimp [a, b, W]
          congr 1
          exact lintegral_congr fun y => heq2 y

/-- The weighted `G`-integral is finite, with the column constant. -/
theorem ws_G_bound {μ : Measure X} [SFinite μ] {K : X → X → ℝ} {w : X → ℝ}
    (hKm : Measurable (Function.uncurry K)) (hwpos : ∀ y, 0 < w y)
    (hwmeas : Measurable w) {Cc : NNReal}
    (hcol : ∀ᵐ y ∂μ, ∫⁻ x, ‖K x y‖ₑ * ENNReal.ofReal (w x) ∂μ ≤
      (Cc : ENNReal) * ENNReal.ofReal (w y))
    (f : X → ℝ) (hf : AEMeasurable f μ) :
    ∫⁻ x, ENNReal.ofReal (w x) *
      (∫⁻ y, ‖K x y‖ₑ * (ENNReal.ofReal (w y))⁻¹ * ‖f y‖ₑ ^ 2 ∂μ) ∂μ ≤
      (Cc : ENNReal) * ∫⁻ y, ‖f y‖ₑ ^ 2 ∂μ := by
  let W : X → ENNReal := fun y => ENNReal.ofReal (w y)
  have hWmeas : Measurable W := hwmeas.ennreal_ofReal
  have hW0 : ∀ y, W y ≠ 0 := fun y => by
    dsimp [W]
    exact ENNReal.ofReal_ne_zero_iff.mpr (hwpos y)
  have hWtop : ∀ y, W y ≠ ⊤ := fun y => by simp [W]
  have hm : Measurable (fun p : X × X => ‖K p.1 p.2‖ₑ) := hKm.eNorm
  have hWfun : Measurable (fun x : X => W x) := hWmeas
  have hF2 : AEMeasurable
      (fun p : X × X => W p.1 * (‖K p.1 p.2‖ₑ * (W p.2)⁻¹ * ‖f p.2‖ₑ ^ 2))
      (μ.prod μ) := by
    have hW1 : Measurable (fun p : X × X => W p.1) := hWmeas.comp measurable_fst
    have hW2 : Measurable (fun p : X × X => (W p.2)⁻¹) :=
      hWmeas.inv.comp measurable_snd
    have hf2 : AEMeasurable (fun p : X × X => ‖f p.2‖ₑ ^ 2) (μ.prod μ) :=
      (hf.eNorm.comp_snd).pow_const 2
    exact hW1.aemeasurable.mul ((hm.aemeasurable.mul hW2.aemeasurable).mul hf2)
  have hFsym : AEMeasurable
      (fun p : X × X => (‖K p.1 p.2‖ₑ * W p.1) * ((W p.2)⁻¹ * ‖f p.2‖ₑ ^ 2))
      (μ.prod μ) := by
    have hW1 : Measurable (fun p : X × X => W p.1) := hWmeas.comp measurable_fst
    have hW2 : Measurable (fun p : X × X => (W p.2)⁻¹) :=
      hWmeas.inv.comp measurable_snd
    have hf2 : AEMeasurable (fun p : X × X => ‖f p.2‖ₑ ^ 2) (μ.prod μ) :=
      (hf.eNorm.comp_snd).pow_const 2
    have hK_W : AEMeasurable (fun p : X × X => ‖K p.1 p.2‖ₑ * W p.1) (μ.prod μ) :=
      hm.aemeasurable.mul hW1.aemeasurable
    have hW2f : AEMeasurable (fun p : X × X => (W p.2)⁻¹ * ‖f p.2‖ₑ ^ 2) (μ.prod μ) :=
      hW2.aemeasurable.mul hf2
    exact hK_W.mul hW2f
  have h1 : ∫⁻ x, W x * (∫⁻ y, ‖K x y‖ₑ * (W y)⁻¹ * ‖f y‖ₑ ^ 2 ∂μ) ∂μ =
      ∫⁻ x, ∫⁻ y, W x * (‖K x y‖ₑ * (W y)⁻¹ * ‖f y‖ₑ ^ 2) ∂μ ∂μ := by
    refine lintegral_congr fun x => ?_
    exact (lintegral_const_mul' (W x)
      (fun y => ‖K x y‖ₑ * (W y)⁻¹ * ‖f y‖ₑ ^ 2) (hWtop x)).symm
  rw [h1]
  calc ∫⁻ x, ∫⁻ y, W x * (‖K x y‖ₑ * (W y)⁻¹ * ‖f y‖ₑ ^ 2) ∂μ ∂μ
      = ∫⁻ p : X × X, W p.1 * (‖K p.1 p.2‖ₑ * (W p.2)⁻¹ * ‖f p.2‖ₑ ^ 2)
          ∂(μ.prod μ) :=
        (lintegral_prod _ hF2).symm
    _ = ∫⁻ p : X × X, (‖K p.1 p.2‖ₑ * W p.1) * ((W p.2)⁻¹ * ‖f p.2‖ₑ ^ 2)
          ∂(μ.prod μ) := by
        refine lintegral_congr fun p => ?_
        ring
    _ = ∫⁻ y, ∫⁻ x, (‖K x y‖ₑ * W x) * ((W y)⁻¹ * ‖f y‖ₑ ^ 2) ∂μ ∂μ :=
        lintegral_prod_symm _ hFsym
    _ ≤ ∫⁻ y, (Cc : ENNReal) * ‖f y‖ₑ ^ 2 ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hcol] with y hy
        have hKrow : Measurable (fun x => ‖K x y‖ₑ) :=
          hm.comp (measurable_id.prodMk measurable_const)
        have hy' : ∫⁻ x, ‖K x y‖ₑ * W x ∂μ ≤ (Cc : ENNReal) * W y := by
          simpa [W] using hy
        calc ∫⁻ x, (‖K x y‖ₑ * W x) * ((W y)⁻¹ * ‖f y‖ₑ ^ 2) ∂μ
            = (∫⁻ x, ‖K x y‖ₑ * W x ∂μ) * ((W y)⁻¹ * ‖f y‖ₑ ^ 2) := by
                exact lintegral_mul_const'' _ (hKrow.mul hWfun).aemeasurable
          _ ≤ ((Cc : ENNReal) * W y) * ((W y)⁻¹ * ‖f y‖ₑ ^ 2) := by
                exact mul_le_mul_of_nonneg_right hy' bot_le
          _ = (Cc : ENNReal) * ‖f y‖ₑ ^ 2 := by
                rw [mul_assoc, ENNReal.mul_inv_cancel_left (hW0 y) (hWtop y)]
    _ = (Cc : ENNReal) * ∫⁻ y, ‖f y‖ₑ ^ 2 ∂μ := by
        rw [lintegral_const_mul' (Cc : ENNReal) (fun y => ‖f y‖ₑ ^ 2)
          ENNReal.coe_ne_top]

/-- Under the weighted Schur bounds, the kernel integral exists a.e. for every
`L²` function. -/
theorem ws_integrable_ae {μ : Measure X} [SFinite μ] {K : X → X → ℝ} {w : X → ℝ}
    (hKm : Measurable (Function.uncurry K)) (hwpos : ∀ y, 0 < w y)
    (hwmeas : Measurable w) {Cr Cc : NNReal}
    (hrow : ∀ᵐ x ∂μ, ∫⁻ y, ‖K x y‖ₑ * ENNReal.ofReal (w y) ∂μ ≤
      (Cr : ENNReal) * ENNReal.ofReal (w x))
    (hcol : ∀ᵐ y ∂μ, ∫⁻ x, ‖K x y‖ₑ * ENNReal.ofReal (w x) ∂μ ≤
      (Cc : ENNReal) * ENNReal.ofReal (w y))
    (f : Lp ℝ 2 μ) :
    ∀ᵐ x ∂μ, Integrable (fun y => K x y * (f : X → ℝ) y) μ := by
  let W : X → ENNReal := fun y => ENNReal.ofReal (w y)
  have hWmeas : Measurable W := hwmeas.ennreal_ofReal
  have hW0 : ∀ y, W y ≠ 0 := fun y => by
    dsimp [W]
    exact ENNReal.ofReal_ne_zero_iff.mpr (hwpos y)
  have hWtop : ∀ y, W y ≠ ⊤ := fun y => by simp [W]
  have hm : Measurable (fun p : X × X => ‖K p.1 p.2‖ₑ) := hKm.eNorm
  have hfa : AEMeasurable (f : X → ℝ) μ := (Lp.aestronglyMeasurable f).aemeasurable
  have hG_meas : AEMeasurable
      (fun x : X => ∫⁻ y, ‖K x y‖ₑ * (W y)⁻¹ * ‖(f : X → ℝ) y‖ₑ ^ 2 ∂μ) μ := by
    have hH : AEMeasurable (fun p : X × X =>
        ‖K p.1 p.2‖ₑ * (W p.2)⁻¹ * ‖(f : X → ℝ) p.2‖ₑ ^ 2) (μ.prod μ) := by
      have hW2 : Measurable (fun p : X × X => (W p.2)⁻¹) :=
        hWmeas.inv.comp measurable_snd
      have hf2 : AEMeasurable (fun p : X × X => ‖(f : X → ℝ) p.2‖ₑ ^ 2) (μ.prod μ) :=
        (hfa.eNorm.comp_snd).pow_const 2
      exact (hm.aemeasurable.mul hW2.aemeasurable).mul hf2
    exact hH.lintegral_prod_right'
  have hWG_meas : AEMeasurable (fun x : X =>
      W x * (∫⁻ y, ‖K x y‖ₑ * (W y)⁻¹ * ‖(f : X → ℝ) y‖ₑ ^ 2 ∂μ)) μ :=
    hWmeas.aemeasurable.mul hG_meas
  have hWG_le := ws_G_bound (μ := μ) hKm hwpos hwmeas hcol (f : X → ℝ) hfa
  have hWG_lt : ∫⁻ x, W x *
      (∫⁻ y, ‖K x y‖ₑ * (W y)⁻¹ * ‖(f : X → ℝ) y‖ₑ ^ 2 ∂μ) ∂μ < ⊤ := by
    refine lt_of_le_of_lt hWG_le ?_
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (pr_lp_sq_lt_top f)
  have hWG_ae : ∀ᵐ x ∂μ, W x *
      (∫⁻ y, ‖K x y‖ₑ * (W y)⁻¹ * ‖(f : X → ℝ) y‖ₑ ^ 2 ∂μ) < ⊤ :=
    ae_lt_top' hWG_meas hWG_lt.ne
  filter_upwards [hrow, hWG_ae] with x hxrow hxfin
  have hxG : ∫⁻ y, ‖K x y‖ₑ * (W y)⁻¹ * ‖(f : X → ℝ) y‖ₑ ^ 2 ∂μ < ⊤ := by
    by_contra hcon
    have htop : ∫⁻ y, ‖K x y‖ₑ * (W y)⁻¹ * ‖(f : X → ℝ) y‖ₑ ^ 2 ∂μ = ⊤ :=
      eq_top_iff.mpr (not_lt.mp hcon)
    have hprod : W x * ⊤ = ⊤ := by
      exact ENNReal.mul_top (hW0 x)
    rw [htop, hprod] at hxfin
    exact lt_irrefl _ hxfin
  have hrowlt : ∫⁻ y, ‖K x y‖ₑ * W y ∂μ < ⊤ := by
    refine lt_of_le_of_lt hxrow ?_
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top
  have hcs := ws_lint_cs (μ := μ) hKm hwpos hwmeas (f : X → ℝ) hfa x
  have hsqlt : (∫⁻ y, ‖K x y‖ₑ * ‖(f : X → ℝ) y‖ₑ ∂μ) ^ 2 < ⊤ := by
    refine lt_of_le_of_lt hcs ?_
    exact ENNReal.mul_lt_top hrowlt hxG
  have hlintlt : ∫⁻ y, ‖K x y‖ₑ * ‖(f : X → ℝ) y‖ₑ ∂μ < ⊤ := by
    by_contra hcon
    have htop : ∫⁻ y, ‖K x y‖ₑ * ‖(f : X → ℝ) y‖ₑ ∂μ = ⊤ :=
      eq_top_iff.mpr (not_lt.mp hcon)
    rw [htop] at hsqlt
    exact lt_irrefl _ hsqlt
  refine ⟨(hKm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable.mul
    (Lp.aestronglyMeasurable f), ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  simpa only [eNorm_mul] using hlintlt

/-- The weighted integral section `x ↦ ∫ K x y * f y dμ(y)`. -/
noncomputable def wsFun {μ : Measure X} (K : X → X → ℝ) (f : Lp ℝ 2 μ) : X → ℝ :=
  fun x => ∫ y, K x y * (f : X → ℝ) y ∂μ

theorem wsFun_aesm {μ : Measure X} [SFinite μ] {K : X → X → ℝ}
    (hKm : Measurable (Function.uncurry K)) (f : Lp ℝ 2 μ) :
    AEStronglyMeasurable (wsFun K f) μ := by
  have hF : AEStronglyMeasurable (fun p : X × X => K p.1 p.2 * (f : X → ℝ) p.2)
      (μ.prod μ) :=
    hKm.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f).comp_snd
  exact hF.integral_prod_right'

theorem wsFun_memLp {μ : Measure X} [SFinite μ] {K : X → X → ℝ} {w : X → ℝ}
    (hKm : Measurable (Function.uncurry K)) (hwpos : ∀ y, 0 < w y)
    (hwmeas : Measurable w) {Cr Cc : NNReal}
    (hrow : ∀ᵐ x ∂μ, ∫⁻ y, ‖K x y‖ₑ * ENNReal.ofReal (w y) ∂μ ≤
      (Cr : ENNReal) * ENNReal.ofReal (w x))
    (hcol : ∀ᵐ y ∂μ, ∫⁻ x, ‖K x y‖ₑ * ENNReal.ofReal (w x) ∂μ ≤
      (Cc : ENNReal) * ENNReal.ofReal (w y))
    (f : Lp ℝ 2 μ) :
    MemLp (wsFun K f) 2 μ := by
  refine (memLp_two_iff_integrable_sq (wsFun_aesm hKm f)).2
    ⟨(wsFun_aesm hKm f).pow 2, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun z => sq_nonneg _)]
  simp only [← op_enorm_sq]
  refine lt_of_le_of_lt (ws_lintegral_sq hKm hwpos hwmeas hrow hcol
    (f : X → ℝ) (Lp.aestronglyMeasurable f).aemeasurable) ?_
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top
    (ENNReal.mul_lt_top ENNReal.coe_lt_top (pr_lp_sq_lt_top f))

theorem wsFun_congr {μ : Measure X} {K : X → X → ℝ} (f f' : Lp ℝ 2 μ)
    (h : (f : X → ℝ) =ᵐ[μ] (f' : X → ℝ)) : wsFun K f = wsFun K f' := by
  funext x
  unfold wsFun
  exact integral_congr_ae (h.mono fun y hy => by dsimp only; rw [hy])

theorem wsFun_add {μ : Measure X} [SFinite μ] {K : X → X → ℝ} {w : X → ℝ}
    (hKm : Measurable (Function.uncurry K)) (hwpos : ∀ y, 0 < w y)
    (hwmeas : Measurable w) {Cr Cc : NNReal}
    (hrow : ∀ᵐ x ∂μ, ∫⁻ y, ‖K x y‖ₑ * ENNReal.ofReal (w y) ∂μ ≤
      (Cr : ENNReal) * ENNReal.ofReal (w x))
    (hcol : ∀ᵐ y ∂μ, ∫⁻ x, ‖K x y‖ₑ * ENNReal.ofReal (w x) ∂μ ≤
      (Cc : ENNReal) * ENNReal.ofReal (w y))
    (f f' : Lp ℝ 2 μ) :
    wsFun K (f + f') =ᵐ[μ] wsFun K f + wsFun K f' := by
  filter_upwards [ws_integrable_ae hKm hwpos hwmeas hrow hcol f,
    ws_integrable_ae hKm hwpos hwmeas hrow hcol f'] with x hf hf'
  have hsum : (fun y => K x y * ((f + f' : Lp ℝ 2 μ) : X → ℝ) y) =ᵐ[μ]
      fun y => K x y * (f : X → ℝ) y + K x y * (f' : X → ℝ) y := by
    filter_upwards [Lp.coeFn_add f f'] with y hy
    rw [hy, Pi.add_apply, mul_add]
  show ∫ y, K x y * ((f + f' : Lp ℝ 2 μ) : X → ℝ) y ∂μ =
    (∫ y, K x y * (f : X → ℝ) y ∂μ) + ∫ y, K x y * (f' : X → ℝ) y ∂μ
  rw [integral_congr_ae hsum, integral_add hf hf']

theorem wsFun_smul {μ : Measure X} {K : X → X → ℝ} (c : ℝ) (f : Lp ℝ 2 μ) :
    wsFun K (c • f) = c • wsFun K f := by
  funext x
  have hae : (fun y => K x y * ((c • f : Lp ℝ 2 μ) : X → ℝ) y) =ᵐ[μ]
      fun y => c * (K x y * (f : X → ℝ) y) := by
    filter_upwards [Lp.coeFn_smul c f] with y hy
    simp only [hy, Pi.smul_apply, smul_eq_mul]
    ring
  show ∫ y, K x y * ((c • f : Lp ℝ 2 μ) : X → ℝ) y ∂μ =
    c • ∫ y, K x y * (f : X → ℝ) y ∂μ
  rw [integral_congr_ae hae, integral_const_mul, smul_eq_mul]

/-- The weighted Schur linear map on `L²(μ)`. -/
noncomputable def wsLinear {μ : Measure X} [SFinite μ] {K : X → X → ℝ} {w : X → ℝ}
    (hKm : Measurable (Function.uncurry K)) (hwpos : ∀ y, 0 < w y)
    (hwmeas : Measurable w) {Cr Cc : NNReal}
    (hrow : ∀ᵐ x ∂μ, ∫⁻ y, ‖K x y‖ₑ * ENNReal.ofReal (w y) ∂μ ≤
      (Cr : ENNReal) * ENNReal.ofReal (w x))
    (hcol : ∀ᵐ y ∂μ, ∫⁻ x, ‖K x y‖ₑ * ENNReal.ofReal (w x) ∂μ ≤
      (Cc : ENNReal) * ENNReal.ofReal (w y)) :
    Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ where
  toFun f := (wsFun_memLp hKm hwpos hwmeas hrow hcol f).toLp (wsFun K f)
  map_add' f f' := by
    refine Lp.ext ?_
    filter_upwards [MemLp.coeFn_toLp (wsFun_memLp hKm hwpos hwmeas hrow hcol (f + f')),
      Lp.coeFn_add ((wsFun_memLp hKm hwpos hwmeas hrow hcol f).toLp (wsFun K f))
        ((wsFun_memLp hKm hwpos hwmeas hrow hcol f').toLp (wsFun K f')),
      MemLp.coeFn_toLp (wsFun_memLp hKm hwpos hwmeas hrow hcol f),
      MemLp.coeFn_toLp (wsFun_memLp hKm hwpos hwmeas hrow hcol f'),
      wsFun_add hKm hwpos hwmeas hrow hcol f f'] with x h1 h2 h3 h4 h5
    rw [h1, h5, Pi.add_apply, h2, Pi.add_apply, h3, h4]
  map_smul' c f := by
    refine Lp.ext ?_
    filter_upwards [MemLp.coeFn_toLp (wsFun_memLp hKm hwpos hwmeas hrow hcol (c • f)),
      Lp.coeFn_smul c ((wsFun_memLp hKm hwpos hwmeas hrow hcol f).toLp (wsFun K f)),
      MemLp.coeFn_toLp (wsFun_memLp hKm hwpos hwmeas hrow hcol f)] with x h1 h2 h3
    rw [h1, RingHom.id_apply, wsFun_smul, Pi.smul_apply, h2, Pi.smul_apply, h3]

theorem wsLinear_bound {μ : Measure X} [SFinite μ] {K : X → X → ℝ} {w : X → ℝ}
    (hKm : Measurable (Function.uncurry K)) (hwpos : ∀ y, 0 < w y)
    (hwmeas : Measurable w) {Cr Cc : NNReal}
    (hrow : ∀ᵐ x ∂μ, ∫⁻ y, ‖K x y‖ₑ * ENNReal.ofReal (w y) ∂μ ≤
      (Cr : ENNReal) * ENNReal.ofReal (w x))
    (hcol : ∀ᵐ y ∂μ, ∫⁻ x, ‖K x y‖ₑ * ENNReal.ofReal (w x) ∂μ ≤
      (Cc : ENNReal) * ENNReal.ofReal (w y))
    (f : Lp ℝ 2 μ) :
    ‖wsLinear hKm hwpos hwmeas hrow hcol f‖ ≤
      Real.sqrt ((Cr : ℝ) * Cc) * ‖f‖ := by
  have hF := wsFun_memLp hKm hwpos hwmeas hrow hcol f
  have hle := ws_lintegral_sq hKm hwpos hwmeas hrow hcol
    (f : X → ℝ) (Lp.aestronglyMeasurable f).aemeasurable
  have hB : ∫⁻ y, ‖(f : X → ℝ) y‖ₑ ^ 2 ∂μ ≠ ⊤ := (pr_lp_sq_lt_top f).ne
  have h1 : ‖wsLinear hKm hwpos hwmeas hrow hcol f‖ ^ 2 ≤
      ((Cr : ℝ) * Cc) * ‖f‖ ^ 2 := by
    have e1 : ‖wsLinear hKm hwpos hwmeas hrow hcol f‖ =
        (eLpNorm (wsFun K f) 2 μ).toReal := by
      exact pr_norm_toLp _ hF
    have e2 : ‖f‖ = (eLpNorm (f : X → ℝ) 2 μ).toReal := Lp.norm_def f
    rw [e1, e2, pr_eLpNorm_sq _ hF, pr_eLpNorm_sq _ (Lp.memLp f)]
    calc (∫⁻ x, ‖wsFun K f x‖ₑ ^ 2 ∂μ).toReal
        ≤ ((Cr : ENNReal) * ((Cc : ENNReal) * ∫⁻ y, ‖(f : X → ℝ) y‖ₑ ^ 2 ∂μ)).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top
            (ENNReal.mul_ne_top ENNReal.coe_ne_top hB)) hle
      _ = (Cr : ℝ) * (Cc * (∫⁻ y, ‖(f : X → ℝ) y‖ₑ ^ 2 ∂μ).toReal) := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_mul]
          simp
      _ = ((Cr : ℝ) * Cc) * (∫⁻ y, ‖(f : X → ℝ) y‖ₑ ^ 2 ∂μ).toReal := by ring
  have hs : 0 ≤ Real.sqrt ((Cr : ℝ) * Cc) * ‖f‖ := by positivity
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) hs two_ne_zero, mul_pow,
    Real.sq_sqrt (by positivity)]
  exact h1

/-- Weighted Schur operator on `L²(μ)`. -/
noncomputable def wsOp {μ : Measure X} [SFinite μ] {K : X → X → ℝ} {w : X → ℝ}
    (hKm : Measurable (Function.uncurry K)) (hwpos : ∀ y, 0 < w y)
    (hwmeas : Measurable w) {Cr Cc : NNReal}
    (hrow : ∀ᵐ x ∂μ, ∫⁻ y, ‖K x y‖ₑ * ENNReal.ofReal (w y) ∂μ ≤
      (Cr : ENNReal) * ENNReal.ofReal (w x))
    (hcol : ∀ᵐ y ∂μ, ∫⁻ x, ‖K x y‖ₑ * ENNReal.ofReal (w x) ∂μ ≤
      (Cc : ENNReal) * ENNReal.ofReal (w y)) :
    Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  (wsLinear hKm hwpos hwmeas hrow hcol).mkContinuous
    (Real.sqrt ((Cr : ℝ) * Cc))
    (fun f => wsLinear_bound hKm hwpos hwmeas hrow hcol f)

/-- Weighted Schur test: a measurable kernel satisfying the two weighted
Schur bounds defines a bounded operator representing it, with norm at most
`√(Cr Cc)`. -/
theorem ws_exists_operator {μ : Measure X} [SFinite μ] {K : X → X → ℝ} {w : X → ℝ}
    (hKm : Measurable (Function.uncurry K)) (hwpos : ∀ y, 0 < w y)
    (hwmeas : Measurable w) {Cr Cc : NNReal}
    (hrow : ∀ᵐ x ∂μ, ∫⁻ y, ‖K x y‖ₑ * ENNReal.ofReal (w y) ∂μ ≤
      (Cr : ENNReal) * ENNReal.ofReal (w x))
    (hcol : ∀ᵐ y ∂μ, ∫⁻ x, ‖K x y‖ₑ * ENNReal.ofReal (w x) ∂μ ≤
      (Cc : ENNReal) * ENNReal.ofReal (w y)) :
    ∃ T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ,
      RepresentsIntegralOperator K T ∧ ‖T‖ ≤ Real.sqrt ((Cr : ℝ) * Cc) := by
  refine ⟨wsOp hKm hwpos hwmeas hrow hcol, ?_, ?_⟩
  · intro f
    have hc : (wsOp hKm hwpos hwmeas hrow hcol f : X → ℝ) =ᵐ[μ] wsFun K f :=
      MemLp.coeFn_toLp (wsFun_memLp hKm hwpos hwmeas hrow hcol f)
    filter_upwards [hc] with x hx
    exact hx
  · exact ContinuousLinearMap.opNorm_le_bound _
      (Real.sqrt_nonneg _) (fun f => wsLinear_bound hKm hwpos hwmeas hrow hcol f)

/-- Weighted Schur norm bound for an already-represented operator. -/
theorem ws_norm_of_rep {μ : Measure Phase} [SFinite μ] {K : Phase → Phase → ℝ} {w : Phase → ℝ}
    {T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}
    (hT : RepresentsIntegralOperator K T)
    (hKm : Measurable (Function.uncurry K)) (hwpos : ∀ y, 0 < w y)
    (hwmeas : Measurable w) {Cr Cc : NNReal}
    (hrow : ∀ᵐ x ∂μ, ∫⁻ y, ‖K x y‖ₑ * ENNReal.ofReal (w y) ∂μ ≤
      (Cr : ENNReal) * ENNReal.ofReal (w x))
    (hcol : ∀ᵐ y ∂μ, ∫⁻ x, ‖K x y‖ₑ * ENNReal.ofReal (w x) ∂μ ≤
      (Cc : ENNReal) * ENNReal.ofReal (w y)) :
    ‖T‖ ≤ Real.sqrt ((Cr : ℝ) * Cc) := by
  refine T.opNorm_le_bound (Real.sqrt_nonneg _) fun f => ?_
  have hle := ws_lintegral_sq hKm hwpos hwmeas hrow hcol
    (f : Phase → ℝ) (Lp.aestronglyMeasurable f).aemeasurable
  have hB : ∫⁻ y : Phase, ‖(f : Phase → ℝ) y‖ₑ ^ 2 ∂μ ≠ ⊤ := (pr_lp_sq_lt_top f).ne
  have h1 : ‖T f‖ ^ 2 ≤ ((Cr : ℝ) * Cc) * ‖f‖ ^ 2 := by
    have e1 : ‖T f‖ = (eLpNorm (T f : Phase → ℝ) 2 μ).toReal := Lp.norm_def (T f)
    have e2 : ‖f‖ = (eLpNorm (f : Phase → ℝ) 2 μ).toReal := Lp.norm_def f
    rw [e1, e2, pr_eLpNorm_sq _ (Lp.memLp (T f)), pr_eLpNorm_sq _ (Lp.memLp f)]
    have hTf : ∫⁻ x : Phase, ‖(T f : Phase → ℝ) x‖ₑ ^ 2 ∂μ =
        ∫⁻ x : Phase, ‖∫ y : Phase, K x y * (f : Phase → ℝ) y ∂μ‖ₑ ^ 2 ∂μ := by
      refine lintegral_congr_ae ?_
      filter_upwards [hT f] with x hx
      rw [hx]
    rw [hTf]
    calc (∫⁻ x : Phase, ‖∫ y : Phase, K x y * (f : Phase → ℝ) y ∂μ‖ₑ ^ 2 ∂μ).toReal
        ≤ ((Cr : ENNReal) * ((Cc : ENNReal) *
            ∫⁻ y : Phase, ‖(f : Phase → ℝ) y‖ₑ ^ 2 ∂μ)).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top
            (ENNReal.mul_ne_top ENNReal.coe_ne_top hB)) hle
      _ = (Cr : ℝ) * (Cc * (∫⁻ y : Phase, ‖(f : Phase → ℝ) y‖ₑ ^ 2 ∂μ).toReal) := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_mul]
          simp
      _ = ((Cr : ℝ) * Cc) * (∫⁻ y : Phase, ‖(f : Phase → ℝ) y‖ₑ ^ 2 ∂μ).toReal := by ring
  have hs : 0 ≤ Real.sqrt ((Cr : ℝ) * Cc) * ‖f‖ := by positivity
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) hs two_ne_zero, mul_pow,
    Real.sq_sqrt (by positivity)]
  exact h1

end RieszChaos.FlatM4
