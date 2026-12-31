module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.OuterMeasure.AE
public import Mathlib.Analysis.Normed.Module.Basic

/-!
# A2: abstract Calderón–Zygmund weak-`(1,1)` assembly

This file isolates the measure-theoretic endpoint argument for a Calderón–Zygmund
decomposition, independently of the concrete kernel `trkA2_DKQ`.

An operator `T` on functions `X → E` over a measure space `(X, μ)` is assumed to satisfy
a squared `L²` bound (`trkA2_L2SqBound`) and to provide a generic Calderón–Zygmund
decomposition (`trkA2_CZData`).  The decomposition data provide, at every level
`lam > 0`, a good and a bad part, the good-part `L²` bound, the measure of the bad set,
and the integrated bad-part estimate outside that set.  Combining these with Markov's
inequality yields the weak-`(1,1)` distribution bound with the explicit constant
`2 * (Cgood * A₂^2 + Cset + Ctail) / t`.

No project-specific kernel or operator is mentioned here.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace VPFPChaos.Tracking.A2

/-- Squared `L²` bound for an abstract operator `T`, in `lintegral` form, together with
a.e. measurability of the pointwise norm of `T` on `L²` fields. -/
def trkA2_L2SqBound {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [MeasurableSpace E]
    (μ : Measure X) (T : (X → E) → (X → E)) (A₂ : ℝ) : Prop :=
  0 ≤ A₂ ∧ ∀ G : X → E, Measurable G →
    (∫⁻ x, ENNReal.ofReal (‖G x‖ ^ 2) ∂μ) ≠ ⊤ →
      AEMeasurable (fun y : X => ‖T G y‖) μ ∧
      (∫⁻ x, ENNReal.ofReal (‖T G x‖ ^ 2) ∂μ) ≤
        ENNReal.ofReal (A₂ ^ 2) * ∫⁻ x, ENNReal.ofReal (‖G x‖ ^ 2) ∂μ

/-- Abstract Calderón–Zygmund decomposition data for an operator `T` over `(X, μ)`. -/
structure trkA2_CZData {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [MeasurableSpace E]
    (μ : Measure X) (T : (X → E) → (X → E)) where
  /-- Constant for the good-part `L²` bound. -/
  Cgood : ℝ
  /-- Constant for the measure of the exceptional set. -/
  Cset : ℝ
  /-- Constant for the integrated bad-part tail estimate. -/
  Ctail : ℝ
  hCgood : 0 ≤ Cgood
  hCset : 0 ≤ Cset
  hCtail : 0 ≤ Ctail
  decomp : ∀ (Q : X → E), Measurable Q →
    (∫⁻ x, ENNReal.ofReal ‖Q x‖ ∂μ) ≠ ⊤ → ∀ (lam : ℝ), 0 < lam →
      ∃ (g b : X → E) (Ebad : Set X),
        Measurable g ∧ Measurable b ∧ MeasurableSet Ebad ∧
        AEMeasurable (fun y : X => ‖T g y‖) μ ∧
        AEMeasurable (fun y : X => ‖T b y‖) μ ∧
        (∀ᵐ y ∂μ, T Q y = T g y + T b y) ∧
        (∫⁻ x, ENNReal.ofReal (‖g x‖ ^ 2) ∂μ ≤
          ENNReal.ofReal (Cgood * lam) * ∫⁻ x, ENNReal.ofReal ‖Q x‖ ∂μ) ∧
        (μ Ebad ≤ ENNReal.ofReal (Cset / lam) * ∫⁻ x, ENNReal.ofReal ‖Q x‖ ∂μ) ∧
        (∫⁻ y in Ebadᶜ, ENNReal.ofReal ‖T b y‖ ∂μ ≤
          ENNReal.ofReal Ctail * ∫⁻ x, ENNReal.ofReal ‖Q x‖ ∂μ)

/-- Auxiliary division lemma in `ℝ≥0∞`: if `a ≤ c * b` and `0 < b < ⊤`, then
`a / b ≤ c`. -/
lemma trkA2_ennreal_div_le_of_mul_le {a b c : ℝ≥0∞} (hb0 : b ≠ 0) (hbt : b ≠ ⊤)
    (h : a ≤ c * b) : a / b ≤ c :=
  (ENNReal.div_le_iff_le_mul (Or.inl hb0) (Or.inl hbt)).mpr h

/-- **Abstract weak-`(1,1)` endpoint.**  From a squared `L²` bound and generic
Calderón–Zygmund decomposition data one obtains the distribution estimate
`μ {y | t < ‖T Q y‖} ≤ (A / t) ∫⁻ ‖Q‖` with `A = 2 (Cgood A₂² + Cset + Ctail)`. -/
theorem trkA2_weak11_of_czData {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [MeasurableSpace E] (μ : Measure X) (T : (X → E) → (X → E))
    {A₂ : ℝ} (hL2 : trkA2_L2SqBound μ T A₂)
    (D : trkA2_CZData μ T)
    (hpos : 0 < D.Cgood * A₂ ^ 2 + D.Cset + D.Ctail)
    (Q : X → E) (hQm : Measurable Q) {t : ℝ} (ht : 0 < t) :
    μ {y : X | t < ‖T Q y‖} ≤
      ENNReal.ofReal ((2 * (D.Cgood * A₂ ^ 2 + D.Cset + D.Ctail)) / t) *
        ∫⁻ x, ENNReal.ofReal ‖Q x‖ ∂μ := by
  classical
  set L : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal ‖Q x‖ ∂μ with hLdef
  have hA₂ : 0 ≤ A₂ := hL2.1
  by_cases hLtop : L = ⊤
  · rw [hLtop]
    have hcoef_pos : 0 < (2 * (D.Cgood * A₂ ^ 2 + D.Cset + D.Ctail)) / t := by
      have : 0 < 2 * (D.Cgood * A₂ ^ 2 + D.Cset + D.Ctail) := by positivity
      exact div_pos this ht
    have hcoef_ne : ENNReal.ofReal ((2 * (D.Cgood * A₂ ^ 2 + D.Cset + D.Ctail)) / t) ≠ 0 :=
      ENNReal.ofReal_ne_zero_iff.mpr hcoef_pos
    rw [ENNReal.mul_top hcoef_ne]
    exact le_top
  · set lam : ℝ := t / 2 with hlamdef
    have hlam : 0 < lam := by positivity
    obtain ⟨g, b, Ebad, hg_meas, hb_meas, hE_meas, hTg_ae, hTb_ae, hTQ_eq,
      hg2, hEbad, hTb_tail⟩ := D.decomp Q hQm hLtop lam hlam
    have hgood_nonneg : 0 ≤ (2 * (D.Cgood * A₂ ^ 2)) / t :=
      div_nonneg (mul_nonneg (by norm_num) (mul_nonneg D.hCgood (sq_nonneg A₂))) ht.le
    have hset_nonneg : 0 ≤ (2 * D.Cset) / t :=
      div_nonneg (mul_nonneg (by norm_num) D.hCset) ht.le
    have htail_nonneg : 0 ≤ (2 * D.Ctail) / t :=
      div_nonneg (mul_nonneg (by norm_num) D.hCtail) ht.le
    -- finiteness of the `L²` integral of the good part
    have hg2_fin : (∫⁻ x, ENNReal.ofReal (‖g x‖ ^ 2) ∂μ) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ hg2
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hLtop
    -- good part: Markov at threshold `lam²`
    let E1 : Set X := {y : X | lam < ‖T g y‖}
    let E2 : Set X := Ebadᶜ ∩ {y : X | lam < ‖T b y‖}
    have hsub : {y : X | t < ‖T Q y‖} ≤ᵐ[μ] (Ebad ∪ E1) ∪ E2 := by
      filter_upwards [hTQ_eq] with y hy hmem
      have htri : t < ‖T g y‖ + ‖T b y‖ := by
        calc t < ‖T Q y‖ := hmem
          _ = ‖T g y + T b y‖ := by rw [hy]
          _ ≤ ‖T g y‖ + ‖T b y‖ := norm_add_le _ _
      by_cases hE : y ∈ Ebad
      · exact Or.inl (Or.inl hE)
      · by_cases h1 : y ∈ E1
        · exact Or.inl (Or.inr h1)
        · refine Or.inr ⟨hE, ?_⟩
          have hle1 : ‖T g y‖ ≤ lam := le_of_not_gt h1
          have hb_gt : lam < ‖T b y‖ := by
            by_contra hnot
            have hble : ‖T b y‖ ≤ lam := le_of_not_gt hnot
            have hlam' : lam = t / 2 := rfl
            linarith
          exact hb_gt
    have hE1_bound : μ E1 ≤ ENNReal.ofReal ((2 * (D.Cgood * A₂ ^ 2)) / t) * L := by
      let ε2 : ℝ≥0∞ := ENNReal.ofReal (lam ^ 2)
      have hε2_pos : 0 < lam ^ 2 := by positivity
      have hε2_ne0 : ε2 ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hε2_pos
      have hε2_ne_top : ε2 ≠ ⊤ := ENNReal.ofReal_ne_top
      have hf_ae : AEMeasurable (fun y : X => ENNReal.ofReal (‖T g y‖ ^ 2)) μ :=
        ENNReal.measurable_ofReal.comp_aemeasurable (hTg_ae.pow_const (2 : ℕ))
      have hset : E1 ⊆ {y : X | ε2 ≤ ENNReal.ofReal (‖T g y‖ ^ 2)} := by
        intro y hy
        have hsq : lam ^ 2 ≤ ‖T g y‖ ^ 2 :=
          pow_le_pow_left₀ hlam.le hy.le 2
        exact ENNReal.ofReal_le_ofReal hsq
      have hmark : μ E1 ≤
          (∫⁻ y : X, ENNReal.ofReal (‖T g y‖ ^ 2) ∂μ) / ε2 :=
        (measure_mono hset).trans (MeasureTheory.meas_ge_le_lintegral_div hf_ae hε2_ne0 hε2_ne_top)
      have hIntTg2 : (∫⁻ y : X, ENNReal.ofReal (‖T g y‖ ^ 2) ∂μ) ≤
          ENNReal.ofReal (A₂ ^ 2) * ∫⁻ x, ENNReal.ofReal (‖g x‖ ^ 2) ∂μ :=
        (hL2.2 g hg_meas hg2_fin).2
      have hIntTg2' : (∫⁻ y : X, ENNReal.ofReal (‖T g y‖ ^ 2) ∂μ) ≤
          ENNReal.ofReal (A₂ ^ 2) *
            (ENNReal.ofReal (D.Cgood * lam) * L) := by
        refine hIntTg2.trans ?_
        gcongr
      have htarget_mul :
          ENNReal.ofReal ((2 * (D.Cgood * A₂ ^ 2)) / t) * L * ε2 =
            ENNReal.ofReal (A₂ ^ 2) *
              (ENNReal.ofReal (D.Cgood * lam) * L) := by
        have hcoef : (2 * (D.Cgood * A₂ ^ 2) / t) * lam ^ 2 =
            A₂ ^ 2 * (D.Cgood * lam) := by
          dsimp [lam]
          field_simp [ht.ne']
        calc ENNReal.ofReal ((2 * (D.Cgood * A₂ ^ 2)) / t) * L * ε2
            = (ENNReal.ofReal ((2 * (D.Cgood * A₂ ^ 2)) / t) * ε2) * L := by
              rw [mul_assoc, mul_comm L ε2, ← mul_assoc]
          _ = ENNReal.ofReal ((2 * (D.Cgood * A₂ ^ 2)) / t) *
                ENNReal.ofReal (lam ^ 2) * L := rfl
          _ = ENNReal.ofReal (((2 * (D.Cgood * A₂ ^ 2)) / t) * lam ^ 2) * L := by
              rw [← ENNReal.ofReal_mul hgood_nonneg]
          _ = ENNReal.ofReal (A₂ ^ 2 * (D.Cgood * lam)) * L := by rw [hcoef]
          _ = (ENNReal.ofReal (A₂ ^ 2) * ENNReal.ofReal (D.Cgood * lam)) * L := by
              rw [ENNReal.ofReal_mul (sq_nonneg A₂)]
          _ = ENNReal.ofReal (A₂ ^ 2) *
                (ENNReal.ofReal (D.Cgood * lam) * L) := by rw [mul_assoc]
      have hIntTg2'' : (∫⁻ y : X, ENNReal.ofReal (‖T g y‖ ^ 2) ∂μ) ≤
          ENNReal.ofReal ((2 * (D.Cgood * A₂ ^ 2)) / t) * L * ε2 := by
        rwa [htarget_mul]
      calc μ E1 ≤ (∫⁻ y : X, ENNReal.ofReal (‖T g y‖ ^ 2) ∂μ) / ε2 := hmark
        _ ≤ ENNReal.ofReal ((2 * (D.Cgood * A₂ ^ 2)) / t) * L :=
          trkA2_ennreal_div_le_of_mul_le hε2_ne0 hε2_ne_top hIntTg2''
    -- bad set measure: rewrite `Cset / lam` as `2 * Cset / t`
    have hEbad_bound : μ Ebad ≤ ENNReal.ofReal ((2 * D.Cset) / t) * L := by
      have hcoe : D.Cset / lam = (2 * D.Cset) / t := by
        dsimp [lam]
        field_simp [ht.ne']
      rwa [hcoe] at hEbad
    -- bad tail: Markov on the complement of `Ebad`
    have hE2_bound : μ E2 ≤ ENNReal.ofReal ((2 * D.Ctail) / t) * L := by
      let ε1 : ℝ≥0∞ := ENNReal.ofReal lam
      have hε1_ne0 : ε1 ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hlam
      have hε1_ne_top : ε1 ≠ ⊤ := ENNReal.ofReal_ne_top
      let f : X → ℝ≥0∞ := (Ebadᶜ).indicator (fun y : X => ENNReal.ofReal ‖T b y‖)
      have hf_ae : AEMeasurable f μ :=
        (ENNReal.measurable_ofReal.comp_aemeasurable hTb_ae).indicator hE_meas.compl
      have hsub2 : E2 ⊆ {y : X | ε1 ≤ f y} := by
        intro y hy
        have hyE : y ∈ Ebadᶜ := hy.1
        have hylam : lam < ‖T b y‖ := hy.2
        have hfval : f y = ENNReal.ofReal ‖T b y‖ :=
          Set.indicator_of_mem hyE _
        show ε1 ≤ f y
        rw [hfval]
        exact ENNReal.ofReal_le_ofReal hylam.le
      have hmark2 : μ E2 ≤ (∫⁻ y : X, f y ∂μ) / ε1 :=
        (measure_mono hsub2).trans
          (MeasureTheory.meas_ge_le_lintegral_div hf_ae hε1_ne0 hε1_ne_top)
      have hIntf : (∫⁻ y : X, f y ∂μ) =
          ∫⁻ y in Ebadᶜ, ENNReal.ofReal ‖T b y‖ ∂μ := by
        dsimp [f]
        exact lintegral_indicator hE_meas.compl _
      have hIntf_le : (∫⁻ y : X, f y ∂μ) ≤ ENNReal.ofReal D.Ctail * L := by
        rw [hIntf]
        exact hTb_tail
      have htarget_mul :
          ENNReal.ofReal ((2 * D.Ctail) / t) * L * ε1 =
            ENNReal.ofReal D.Ctail * L := by
        have hcoef : ((2 * D.Ctail) / t) * lam = D.Ctail := by
          dsimp [lam]
          field_simp [ht.ne']
        calc ENNReal.ofReal ((2 * D.Ctail) / t) * L * ε1
            = (ENNReal.ofReal ((2 * D.Ctail) / t) * ε1) * L := by
              rw [mul_assoc, mul_comm L ε1, ← mul_assoc]
          _ = ENNReal.ofReal ((2 * D.Ctail) / t) * ENNReal.ofReal lam * L := rfl
          _ = ENNReal.ofReal (((2 * D.Ctail) / t) * lam) * L := by
              rw [← ENNReal.ofReal_mul htail_nonneg]
          _ = ENNReal.ofReal D.Ctail * L := by rw [hcoef]
      have hIntf_le' : (∫⁻ y : X, f y ∂μ) ≤
          ENNReal.ofReal ((2 * D.Ctail) / t) * L * ε1 := by
        rwa [htarget_mul]
      calc μ E2 ≤ (∫⁻ y : X, f y ∂μ) / ε1 := hmark2
        _ ≤ ENNReal.ofReal ((2 * D.Ctail) / t) * L :=
          trkA2_ennreal_div_le_of_mul_le hε1_ne0 hε1_ne_top hIntf_le'
    -- assemble the three pieces
    have hunion : μ ((Ebad ∪ E1) ∪ E2) ≤
        ENNReal.ofReal ((2 * (D.Cgood * A₂ ^ 2 + D.Cset + D.Ctail)) / t) * L := by
      have h1 : μ ((Ebad ∪ E1) ∪ E2) ≤ μ Ebad + μ E1 + μ E2 := by
        calc μ ((Ebad ∪ E1) ∪ E2) ≤ μ (Ebad ∪ E1) + μ E2 :=
              measure_union_le _ _
          _ ≤ (μ Ebad + μ E1) + μ E2 := by
              gcongr
              exact measure_union_le _ _
      have hsum : μ Ebad + μ E1 + μ E2 ≤
          ENNReal.ofReal ((2 * (D.Cgood * A₂ ^ 2 + D.Cset + D.Ctail)) / t) * L := by
        have hcombine :
            ENNReal.ofReal ((2 * D.Cset) / t) * L +
              ENNReal.ofReal ((2 * (D.Cgood * A₂ ^ 2)) / t) * L +
              ENNReal.ofReal ((2 * D.Ctail) / t) * L =
            ENNReal.ofReal ((2 * (D.Cgood * A₂ ^ 2 + D.Cset + D.Ctail)) / t) * L := by
          rw [← add_mul, ← add_mul, ← ENNReal.ofReal_add hset_nonneg hgood_nonneg,
            ← ENNReal.ofReal_add (add_nonneg hset_nonneg hgood_nonneg) htail_nonneg]
          congr 2
          ring
        calc μ Ebad + μ E1 + μ E2
            ≤ ENNReal.ofReal ((2 * D.Cset) / t) * L +
                ENNReal.ofReal ((2 * (D.Cgood * A₂ ^ 2)) / t) * L +
                ENNReal.ofReal ((2 * D.Ctail) / t) * L := by
              gcongr
          _ = _ := hcombine
      exact h1.trans hsum
    calc μ {y : X | t < ‖T Q y‖} ≤ μ ((Ebad ∪ E1) ∪ E2) := measure_mono_ae hsub
      _ ≤ ENNReal.ofReal ((2 * (D.Cgood * A₂ ^ 2 + D.Cset + D.Ctail)) / t) * L := hunion

end VPFPChaos.Tracking.A2
