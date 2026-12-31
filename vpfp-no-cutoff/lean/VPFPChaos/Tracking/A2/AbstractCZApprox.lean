module

public import VPFPChaos.Tracking.A2.AbstractCZ

/-!
# A2: abstract weak-`(1,1)` endpoint with approximate decompositions

The dyadic construction on a finite box does not give an exact Calderón–Zygmund
decomposition at once: the good-part `L²` bound and the bad tail carry an error which
tends to zero as the truncation parameters grow.  This file isolates the limiting
argument in an abstract form.

If for every `lam > 0` and every `eps > 0` there is an approximate decomposition with
all three estimates holding up to an additive error `eps`, then the weak-`(1,1)`
distribution bound holds exactly, by `ENNReal.le_of_forall_pos_le_add`.  The explicit
constant is again `2 (Cgood A₂² + Cset + Ctail)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace VPFPChaos.Tracking.A2

/-- Approximate Calderón–Zygmund decomposition data: every estimate is allowed an
additive error `eps > 0`. -/
structure trkA2_ApproxCZData {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [MeasurableSpace E] (μ : Measure X) (T : (X → E) → (X → E)) where
  Cgood : ℝ
  Cset : ℝ
  Ctail : ℝ
  hCgood : 0 ≤ Cgood
  hCset : 0 ≤ Cset
  hCtail : 0 ≤ Ctail
  decomp : ∀ (Q : X → E), Measurable Q →
    (∫⁻ x, ENNReal.ofReal ‖Q x‖ ∂μ) ≠ ⊤ → ∀ (lam : ℝ), 0 < lam →
      ∀ eps : ℝ, 0 < eps →
      ∃ (g b : X → E) (Ebad : Set X),
        Measurable g ∧ Measurable b ∧ MeasurableSet Ebad ∧
        AEMeasurable (fun y : X => ‖T g y‖) μ ∧
        AEMeasurable (fun y : X => ‖T b y‖) μ ∧
        (∀ᵐ y ∂μ, T Q y = T g y + T b y) ∧
        (∫⁻ x, ENNReal.ofReal (‖g x‖ ^ 2) ∂μ ≤
          ENNReal.ofReal (Cgood * lam) * ∫⁻ x, ENNReal.ofReal ‖Q x‖ ∂μ +
            ENNReal.ofReal eps) ∧
        (μ Ebad ≤ ENNReal.ofReal (Cset / lam) * ∫⁻ x, ENNReal.ofReal ‖Q x‖ ∂μ +
          ENNReal.ofReal eps) ∧
        (∫⁻ y in Ebadᶜ, ENNReal.ofReal ‖T b y‖ ∂μ ≤
          ENNReal.ofReal Ctail * ∫⁻ x, ENNReal.ofReal ‖Q x‖ ∂μ +
            ENNReal.ofReal eps)

/-- **Weak-`(1,1)` endpoint from approximate CZ data.**  The error terms are absorbed
by taking `eps` arbitrarily small in `ENNReal.le_of_forall_pos_le_add`. -/
theorem trkA2_weak11_of_approxCZData {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [MeasurableSpace E]
    (μ : Measure X) (T : (X → E) → (X → E))
    {A₂ : ℝ} (hL2 : trkA2_L2SqBound μ T A₂)
    (D : trkA2_ApproxCZData μ T)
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
  · set A : ℝ := 2 * (D.Cgood * A₂ ^ 2 + D.Cset + D.Ctail)
    have hA_pos : 0 < A := by
      have : 0 < D.Cgood * A₂ ^ 2 + D.Cset + D.Ctail := hpos
      dsimp [A]
      positivity
    have hbase_fin : ENNReal.ofReal (A / t) * L < ⊤ := by
      refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
      exact lt_top_iff_ne_top.mpr hLtop
    apply ENNReal.le_of_forall_pos_le_add
    intro δ hδ hbfin
    set Kerr : ℝ := 4 * A₂ ^ 2 / t ^ 2 + 1 + 2 / t
    have hKerr_pos : 0 < Kerr := by
      have hsq : 0 ≤ A₂ ^ 2 := sq_nonneg A₂
      dsimp [Kerr]
      positivity
    set epsR : ℝ := (δ : ℝ) / (2 * Kerr) with hepsR
    have hepsR_pos : 0 < epsR := by
      dsimp [epsR]
      positivity
    have hKerr_eps : Kerr * epsR ≤ (δ : ℝ) := by
      have hδ0 : (0 : ℝ) ≤ δ := δ.coe_nonneg
      have hmul : Kerr * epsR = (δ : ℝ) / 2 := by
        dsimp [epsR]
        field_simp [hKerr_pos.ne']
      rw [hmul]
      linarith
    set lam : ℝ := t / 2 with hlamdef
    have hlam : 0 < lam := by positivity
    obtain ⟨g, b, Ebad, hg_meas, hb_meas, hE_meas, hTg_ae, hTb_ae, hTQ_eq,
      hg2, hEbad, hTb_tail⟩ := D.decomp Q hQm hLtop lam hlam epsR hepsR_pos
    have hgood_nonneg : 0 ≤ (2 * (D.Cgood * A₂ ^ 2)) / t :=
      div_nonneg (mul_nonneg (by norm_num) (mul_nonneg D.hCgood (sq_nonneg A₂))) ht.le
    have hset_nonneg : 0 ≤ (2 * D.Cset) / t :=
      div_nonneg (mul_nonneg (by norm_num) D.hCset) ht.le
    have htail_nonneg : 0 ≤ (2 * D.Ctail) / t :=
      div_nonneg (mul_nonneg (by norm_num) D.hCtail) ht.le
    have herr1_nonneg : 0 ≤ 4 * A₂ ^ 2 / t ^ 2 * epsR := by
      have hsq : 0 ≤ A₂ ^ 2 := sq_nonneg A₂
      positivity
    have herr3_nonneg : 0 ≤ 2 / t * epsR := by positivity
    have hg2_fin : (∫⁻ x, ENNReal.ofReal (‖g x‖ ^ 2) ∂μ) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ hg2
      exact ENNReal.add_ne_top.mpr
        ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hLtop, ENNReal.ofReal_ne_top⟩
    -- pointwise good/bad split on the complement of `Ebad`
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
    -- good part: Markov at `lam²`, split off the error
    have hE1_bound : μ E1 ≤
        ENNReal.ofReal ((2 * (D.Cgood * A₂ ^ 2)) / t) * L +
          ENNReal.ofReal ((4 * A₂ ^ 2 / t ^ 2) * epsR) := by
      let ε2 : ℝ≥0∞ := ENNReal.ofReal (lam ^ 2)
      have hε2_pos : 0 < lam ^ 2 := by positivity
      have hε2_ne0 : ε2 ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hε2_pos
      have hε2_ne_top : ε2 ≠ ⊤ := ENNReal.ofReal_ne_top
      have hf_ae : AEMeasurable (fun y : X => ENNReal.ofReal (‖T g y‖ ^ 2)) μ :=
        ENNReal.measurable_ofReal.comp_aemeasurable (hTg_ae.pow_const (2 : ℕ))
      have hset : E1 ⊆ {y : X | ε2 ≤ ENNReal.ofReal (‖T g y‖ ^ 2)} := by
        intro y hy
        have hsq : lam ^ 2 ≤ ‖T g y‖ ^ 2 := pow_le_pow_left₀ hlam.le hy.le 2
        exact ENNReal.ofReal_le_ofReal hsq
      have hmark : μ E1 ≤
          (∫⁻ y : X, ENNReal.ofReal (‖T g y‖ ^ 2) ∂μ) / ε2 :=
        (measure_mono hset).trans (MeasureTheory.meas_ge_le_lintegral_div hf_ae hε2_ne0 hε2_ne_top)
      have hIntTg2 : (∫⁻ y : X, ENNReal.ofReal (‖T g y‖ ^ 2) ∂μ) ≤
          ENNReal.ofReal (A₂ ^ 2) * ∫⁻ x, ENNReal.ofReal (‖g x‖ ^ 2) ∂μ :=
        (hL2.2 g hg_meas hg2_fin).2
      have hIntTg2_split : (∫⁻ y : X, ENNReal.ofReal (‖T g y‖ ^ 2) ∂μ) ≤
          ENNReal.ofReal (A₂ ^ 2) *
              (ENNReal.ofReal (D.Cgood * lam) * L) +
            ENNReal.ofReal (A₂ ^ 2) * ENNReal.ofReal epsR := by
        refine hIntTg2.trans ?_
        have h := mul_le_mul_of_nonneg_left hg2
          (by positivity : (0 : ℝ≥0∞) ≤ ENNReal.ofReal (A₂ ^ 2))
        rwa [mul_add] at h
      have hbase_mul :
          ENNReal.ofReal ((2 * (D.Cgood * A₂ ^ 2)) / t) * L * ε2 =
            ENNReal.ofReal (A₂ ^ 2) * (ENNReal.ofReal (D.Cgood * lam) * L) := by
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
      have herr_mul :
          ENNReal.ofReal ((4 * A₂ ^ 2 / t ^ 2) * epsR) * ε2 =
            ENNReal.ofReal (A₂ ^ 2) * ENNReal.ofReal epsR := by
        have hcoef : (4 * A₂ ^ 2 / t ^ 2 * epsR) * lam ^ 2 = A₂ ^ 2 * epsR := by
          dsimp [lam]
          field_simp [ht.ne']
          ring
        calc ENNReal.ofReal ((4 * A₂ ^ 2 / t ^ 2) * epsR) * ε2
            = ENNReal.ofReal ((4 * A₂ ^ 2 / t ^ 2) * epsR) *
                ENNReal.ofReal (lam ^ 2) := rfl
          _ = ENNReal.ofReal (((4 * A₂ ^ 2 / t ^ 2) * epsR) * lam ^ 2) := by
              rw [ENNReal.ofReal_mul herr1_nonneg]
          _ = ENNReal.ofReal (A₂ ^ 2 * epsR) := by rw [hcoef]
          _ = ENNReal.ofReal (A₂ ^ 2) * ENNReal.ofReal epsR := by
              rw [ENNReal.ofReal_mul (sq_nonneg A₂)]
      calc μ E1 ≤ (∫⁻ y : X, ENNReal.ofReal (‖T g y‖ ^ 2) ∂μ) / ε2 := hmark
        _ ≤ (ENNReal.ofReal (A₂ ^ 2) *
              (ENNReal.ofReal (D.Cgood * lam) * L) +
            ENNReal.ofReal (A₂ ^ 2) * ENNReal.ofReal epsR) / ε2 := by
            gcongr
        _ = (ENNReal.ofReal (A₂ ^ 2) *
              (ENNReal.ofReal (D.Cgood * lam) * L)) / ε2 +
            (ENNReal.ofReal (A₂ ^ 2) * ENNReal.ofReal epsR) / ε2 :=
            ENNReal.add_div
        _ ≤ ENNReal.ofReal ((2 * (D.Cgood * A₂ ^ 2)) / t) * L +
            ENNReal.ofReal ((4 * A₂ ^ 2 / t ^ 2) * epsR) := by
            refine add_le_add ?_ ?_
            · exact trkA2_ennreal_div_le_of_mul_le hε2_ne0 hε2_ne_top
                (le_of_eq hbase_mul.symm)
            · exact trkA2_ennreal_div_le_of_mul_le hε2_ne0 hε2_ne_top
                (le_of_eq herr_mul.symm)
    -- exceptional set measure
    have hEbad_bound : μ Ebad ≤ ENNReal.ofReal ((2 * D.Cset) / t) * L +
        ENNReal.ofReal epsR := by
      have hcoe : D.Cset / lam = (2 * D.Cset) / t := by
        dsimp [lam]
        field_simp [ht.ne']
      rwa [hcoe] at hEbad
    -- bad tail
    have hE2_bound : μ E2 ≤ ENNReal.ofReal ((2 * D.Ctail) / t) * L +
        ENNReal.ofReal ((2 / t) * epsR) := by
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
        have hfval : f y = ENNReal.ofReal ‖T b y‖ := Set.indicator_of_mem hyE _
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
      have hIntf_le : (∫⁻ y : X, f y ∂μ) ≤
          ENNReal.ofReal D.Ctail * L + ENNReal.ofReal epsR := by
        rw [hIntf]
        exact hTb_tail
      have hbase_mul :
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
      have herr_mul :
          ENNReal.ofReal ((2 / t) * epsR) * ε1 = ENNReal.ofReal epsR := by
        have hcoef : ((2 / t) * epsR) * lam = epsR := by
          dsimp [lam]
          field_simp [ht.ne']
        calc ENNReal.ofReal ((2 / t) * epsR) * ε1
            = ENNReal.ofReal ((2 / t) * epsR) * ENNReal.ofReal lam := rfl
          _ = ENNReal.ofReal (((2 / t) * epsR) * lam) := by
              rw [← ENNReal.ofReal_mul herr3_nonneg]
          _ = ENNReal.ofReal epsR := by rw [hcoef]
      calc μ E2 ≤ (∫⁻ y : X, f y ∂μ) / ε1 := hmark2
        _ ≤ (ENNReal.ofReal D.Ctail * L + ENNReal.ofReal epsR) / ε1 := by gcongr
        _ = (ENNReal.ofReal D.Ctail * L) / ε1 + ENNReal.ofReal epsR / ε1 := by
            rw [ENNReal.add_div]
        _ ≤ ENNReal.ofReal ((2 * D.Ctail) / t) * L + ENNReal.ofReal ((2 / t) * epsR) := by
            refine add_le_add ?_ ?_
            · exact trkA2_ennreal_div_le_of_mul_le hε1_ne0 hε1_ne_top
                (le_of_eq hbase_mul.symm)
            · exact trkA2_ennreal_div_le_of_mul_le hε1_ne0 hε1_ne_top
                (le_of_eq herr_mul.symm)
    -- assemble the pieces, including the three error terms
    have hunion : μ ((Ebad ∪ E1) ∪ E2) ≤
        ENNReal.ofReal (A / t) * L + ENNReal.ofReal (Kerr * epsR) := by
      have h1 : μ ((Ebad ∪ E1) ∪ E2) ≤ μ Ebad + μ E1 + μ E2 := by
        calc μ ((Ebad ∪ E1) ∪ E2) ≤ μ (Ebad ∪ E1) + μ E2 :=
              measure_union_le _ _
          _ ≤ (μ Ebad + μ E1) + μ E2 := by
              gcongr
              exact measure_union_le _ _
      have hsum : μ Ebad + μ E1 + μ E2 ≤
          ENNReal.ofReal (A / t) * L + ENNReal.ofReal (Kerr * epsR) := by
        have hAK : A / t = (2 * (D.Cgood * A₂ ^ 2 + D.Cset + D.Ctail)) / t := rfl
        have hcombine :
            ENNReal.ofReal ((2 * D.Cset) / t) * L +
              ENNReal.ofReal ((2 * (D.Cgood * A₂ ^ 2)) / t) * L +
              ENNReal.ofReal ((2 * D.Ctail) / t) * L +
              (ENNReal.ofReal ((4 * A₂ ^ 2 / t ^ 2) * epsR) +
                ENNReal.ofReal epsR + ENNReal.ofReal ((2 / t) * epsR)) =
            ENNReal.ofReal (A / t) * L + ENNReal.ofReal (Kerr * epsR) := by
          have hbase :
              ENNReal.ofReal ((2 * D.Cset) / t) * L +
                ENNReal.ofReal ((2 * (D.Cgood * A₂ ^ 2)) / t) * L +
                ENNReal.ofReal ((2 * D.Ctail) / t) * L =
              ENNReal.ofReal (A / t) * L := by
            rw [hAK, ← add_mul, ← add_mul,
              ← ENNReal.ofReal_add hset_nonneg hgood_nonneg,
              ← ENNReal.ofReal_add (add_nonneg hset_nonneg hgood_nonneg) htail_nonneg]
            congr 2
            ring
          have herrs :
              ENNReal.ofReal ((4 * A₂ ^ 2 / t ^ 2) * epsR) +
                ENNReal.ofReal epsR + ENNReal.ofReal ((2 / t) * epsR) =
              ENNReal.ofReal (Kerr * epsR) := by
            rw [← ENNReal.ofReal_add herr1_nonneg (by positivity),
              ← ENNReal.ofReal_add (add_nonneg herr1_nonneg (by positivity)) herr3_nonneg]
            congr 2
            dsimp [Kerr]
            ring
          rw [← hbase, ← herrs]
        calc μ Ebad + μ E1 + μ E2
            ≤ (ENNReal.ofReal ((2 * D.Cset) / t) * L + ENNReal.ofReal epsR) +
                (ENNReal.ofReal ((2 * (D.Cgood * A₂ ^ 2)) / t) * L +
                  ENNReal.ofReal ((4 * A₂ ^ 2 / t ^ 2) * epsR)) +
                (ENNReal.ofReal ((2 * D.Ctail) / t) * L +
                  ENNReal.ofReal ((2 / t) * epsR)) := by
              gcongr
          _ = _ := by
              rw [← hcombine]
              abel
      exact h1.trans hsum
    have hmono := measure_mono_ae hsub
    have hfinal : μ {y : X | t < ‖T Q y‖} ≤
        ENNReal.ofReal (A / t) * L + ENNReal.ofReal (δ : ℝ) := by
      refine (hmono.trans hunion).trans ?_
      gcongr
    simpa [ENNReal.ofReal_coe_nnreal] using hfinal

end VPFPChaos.Tracking.A2
