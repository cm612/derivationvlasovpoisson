module

public import RieszChaos.Proofs.BeStaticHS

/-!
# Centred long-range kernel `Lb` and its `L²` bounds (FILE 3)

`Lb(x,z) = Kb(x,z) - ∫ Kb(x,·)` with `Kb = Kf - Ks`, and the `L²` bounds
`∫ ‖Lb(x,·)‖² ≤ 4B/δ` (row) and `∫ ‖Lb(·,k)‖² ≤ 4B/δ` (column).
-/

@[expose] public section

open MeasureTheory Finset

namespace RieszChaos.Proofs

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {δ : ℝ}

/-- The long-range kernel `Kb = Kf - Ks`. -/
noncomputable abbrev bsKb (S : BsData μ δ) (x z : X) : Pos := S.Kf x z - S.Ks x z

/-- The centred long-range kernel. -/
noncomputable abbrev bsLb (S : BsData μ δ) (x z : X) : Pos := bsCen μ (bsKb S) x z

theorem bsKb_row_int (S : BsData μ δ) (x : X) : Integrable (fun z => bsKb S x z) μ :=
  (S.hKf_row x).sub (S.hKs_row x)

theorem bsLb_integrable (S : BsData μ δ) (x : X) : Integrable (fun z => bsLb S x z) μ :=
  (bsKb_row_int S x).sub (integrable_const _)

theorem bsLb_cent (S : BsData μ δ) (x : X) : ∫ z, bsLb S x z ∂μ = 0 := by
  simp [bsLb, bsCen, integral_sub (bsKb_row_int S x) (integrable_const _)]

/-- Pointwise `‖a - m‖² ≤ 2‖a‖² + 2‖m‖²`. -/
theorem bs_sq_sub_le (a m : Pos) : ‖a - m‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖m‖ ^ 2 := by
  have h := norm_sub_le a m
  have h0 := norm_nonneg (a - m)
  nlinarith [sq_nonneg (‖a‖ - ‖m‖), mul_le_mul h h h0 (by positivity)]

/-- Row `L²` bound of the centred long-range kernel. -/
theorem bsLb_row_L2 (S : BsData μ δ) (x : X) : ∫ z, ‖bsLb S x z‖ ^ 2 ∂μ ≤ 4 * (S.B / δ) := by
  have hm : ‖∫ z, bsKb S x z ∂μ‖ ^ 2 ≤ S.B / δ :=
    (bs_norm_integral_sq_le (bsKb_row_int S x) (S.hKb_row x)).trans (S.hrow_b x)
  have hpt : ∀ z, ‖bsLb S x z‖ ^ 2 ≤ 2 * ‖bsKb S x z‖ ^ 2 + 2 * ‖∫ z', bsKb S x z' ∂μ‖ ^ 2 :=
    fun z => bs_sq_sub_le _ _
  have hI : Integrable (fun z => 2 * ‖bsKb S x z‖ ^ 2 + 2 * ‖∫ z', bsKb S x z' ∂μ‖ ^ 2) μ :=
    ((S.hKb_row x).const_mul 2).add (integrable_const _ |>.const_mul 2)
  calc ∫ z, ‖bsLb S x z‖ ^ 2 ∂μ
      ≤ ∫ z, (2 * ‖bsKb S x z‖ ^ 2 + 2 * ‖∫ z', bsKb S x z' ∂μ‖ ^ 2) ∂μ :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun z => sq_nonneg _) hI
          (Filter.Eventually.of_forall hpt)
    _ = 2 * ∫ z, ‖bsKb S x z‖ ^ 2 ∂μ + 2 * ‖∫ z', bsKb S x z' ∂μ‖ ^ 2 := by
        rw [integral_add ((S.hKb_row x).const_mul 2) (integrable_const _ |>.const_mul 2),
          integral_const_mul, integral_const_mul, integral_const]
        simp
    _ ≤ 2 * (S.B / δ) + 2 * (S.B / δ) := by
        have := S.hrow_b x
        nlinarith
    _ = 4 * (S.B / δ) := by ring


theorem bsKb_prod_sq_int (S : BsData μ δ) : Integrable (fun p : X × X => ‖bsKb S p.1 p.2‖ ^ 2) (μ.prod μ) :=
  S.hKb_prod

/-- Column `L²` bound of the centred long-range kernel: `∫ ‖Lb(·,k)‖² ≤ 4 B/δ`. -/
theorem bsLb_col_L2 (S : BsData μ δ) (k : X) : ∫ w, ‖bsLb S w k‖ ^ 2 ∂μ ≤ 4 * (S.B / δ) := by
  have hM2I : Integrable (fun w => ∫ z, ‖bsKb S w z‖ ^ 2 ∂μ) μ := S.hKb_prod.integral_prod_left
  have hM2 : ∫ w, (∫ z, ‖bsKb S w z‖ ^ 2 ∂μ) ∂μ ≤ S.B / δ := by
    rw [integral_integral_swap (f := fun w z => ‖bsKb S w z‖ ^ 2) S.hKb_prod]
    calc ∫ z, ∫ w, ‖bsKb S w z‖ ^ 2 ∂μ ∂μ ≤ ∫ _z, S.B / δ ∂μ :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun z => integral_nonneg fun w => sq_nonneg _)
            (integrable_const _) (Filter.Eventually.of_forall S.hcol_b)
      _ = S.B / δ := by simp
  have hpt : ∀ w, ‖bsLb S w k‖ ^ 2 ≤ 2 * ‖bsKb S w k‖ ^ 2 + 2 * ∫ z, ‖bsKb S w z‖ ^ 2 ∂μ := by
    intro w
    have hm : ‖∫ z, bsKb S w z ∂μ‖ ^ 2 ≤ ∫ z, ‖bsKb S w z‖ ^ 2 ∂μ :=
      bs_norm_integral_sq_le (bsKb_row_int S w) (S.hKb_row w)
    exact (bs_sq_sub_le _ _).trans (by linarith)
  have hcolI : Integrable (fun w => ‖bsKb S w k‖ ^ 2) μ := (S.hKb_col k)
  calc ∫ w, ‖bsLb S w k‖ ^ 2 ∂μ
      ≤ ∫ w, (2 * ‖bsKb S w k‖ ^ 2 + 2 * ∫ z, ‖bsKb S w z‖ ^ 2 ∂μ) ∂μ :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun w => sq_nonneg _)
          ((hcolI.const_mul 2).add (hM2I.const_mul 2)) (Filter.Eventually.of_forall hpt)
    _ = 2 * ∫ w, ‖bsKb S w k‖ ^ 2 ∂μ + 2 * ∫ w, (∫ z, ‖bsKb S w z‖ ^ 2 ∂μ) ∂μ := by
        rw [integral_add (hcolI.const_mul 2) (hM2I.const_mul 2), integral_const_mul, integral_const_mul]
    _ ≤ 2 * (S.B / δ) + 2 * (S.B / δ) := by
        have := S.hcol_b k
        nlinarith
    _ = 4 * (S.B / δ) := by ring

/-- The long-range triple kernel `hB(w,j,k) = ⟪g(w,j), Lb(w,k)⟫`. -/
noncomputable def bsHBt (S : BsData μ δ) (a b c : X) : ℝ := inner ℝ (S.g a b) (bsLb S a c)

/-- The averaged long-range kernel `HB(j,k) = ∫ hB(w,j,k) dμ(w)`. -/
noncomputable def bsHB (S : BsData μ δ) (j k : X) : ℝ := ∫ w, bsHBt S w j k ∂μ

/-- The centred long-range triple kernel `φB(x,y,z) = hB(x,y,z) - HB(y,z)`. -/
noncomputable def bsPhiB (S : BsData μ δ) (x y z : X) : ℝ := bsHBt S x y z - bsHB S y z

theorem bsLb_meas_pair (S : BsData μ δ) : Measurable (fun p : X × X => bsLb S p.1 p.2) :=
  (S.hmeas_Kf.sub S.hmeas_Ks).sub ((S.hmeas_Kf.sub S.hmeas_Ks).stronglyMeasurable.integral_prod_right' (ν := μ)
    |>.measurable.comp measurable_fst)

theorem bsHBt_meas (S : BsData μ δ) :
    Measurable (fun q : X × (X × X) => bsHBt S q.1 q.2.1 q.2.2) :=
  bs_measurable_inner (S.hmeas_g.comp (measurable_fst.prodMk measurable_snd.fst))
    ((bsLb_meas_pair S).comp (measurable_fst.prodMk measurable_snd.snd))

theorem bsHB_meas (S : BsData μ δ) : Measurable (fun p : X × X => bsHB S p.1 p.2) := by
  have hf : Measurable (fun q : (X × X) × X => bsHBt S q.2 q.1.1 q.1.2) :=
    bs_measurable_inner (S.hmeas_g.comp (measurable_snd.prodMk (measurable_fst.fst)))
      ((bsLb_meas_pair S).comp (measurable_snd.prodMk (measurable_fst.snd)))
  exact (hf.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable


theorem bsM2_int (S : BsData μ δ) : Integrable (fun w => ∫ z, ‖bsKb S w z‖ ^ 2 ∂μ) μ :=
  S.hKb_prod.integral_prod_left

theorem bsLb_sq_pt (S : BsData μ δ) (w k : X) :
    ‖bsLb S w k‖ ^ 2 ≤ 2 * ‖bsKb S w k‖ ^ 2 + 2 * ∫ z, ‖bsKb S w z‖ ^ 2 ∂μ := by
  have hm : ‖∫ z, bsKb S w z ∂μ‖ ^ 2 ≤ ∫ z, ‖bsKb S w z‖ ^ 2 ∂μ :=
    bs_norm_integral_sq_le (bsKb_row_int S w) (S.hKb_row w)
  exact (bs_sq_sub_le _ _).trans (by linarith)

theorem bsLb_col_norm_int (S : BsData μ δ) (k : X) : Integrable (fun w => ‖bsLb S w k‖) μ := by
  have hmL : Measurable (fun w => ‖bsLb S w k‖) :=
    ((bsLb_meas_pair S).comp (measurable_id.prodMk measurable_const)).norm
  have hsq : Integrable (fun w => ‖bsLb S w k‖ ^ 2) μ :=
    Integrable.mono' (((S.hKb_col k).const_mul 2).add ((bsM2_int S).const_mul 2))
      (hmL.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact bsLb_sq_pt S w k)
  refine Integrable.mono' (integrable_const (1 : ℝ) |>.add hsq) hmL.aestronglyMeasurable
    (Filter.Eventually.of_forall fun w => ?_)
  show ‖‖bsLb S w k‖‖ ≤ 1 + ‖bsLb S w k‖ ^ 2
  rw [norm_norm]
  nlinarith [sq_nonneg (‖bsLb S w k‖ - 1 / 2)]

theorem bsLb_prod_norm_int (S : BsData μ δ) : Integrable (fun p : X × X => ‖bsLb S p.1 p.2‖) (μ.prod μ) := by
  have hsq : Integrable (fun p : X × X => ‖bsLb S p.1 p.2‖ ^ 2) (μ.prod μ) :=
    Integrable.mono' ((S.hKb_prod.const_mul 2).add (((bsM2_int S).comp_fst μ).const_mul 2))
      ((bsLb_meas_pair S).norm.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact bsLb_sq_pt S p.1 p.2)
  refine Integrable.mono' (integrable_const (1 : ℝ) |>.add hsq)
    (bsLb_meas_pair S).norm.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
  show ‖‖bsLb S p.1 p.2‖‖ ≤ 1 + ‖bsLb S p.1 p.2‖ ^ 2
  rw [norm_norm]
  nlinarith [sq_nonneg (‖bsLb S p.1 p.2‖ - 1 / 2)]

/-- `∫_y hB(x,y,z) = 0`. -/
theorem bsHBt_cent_y (S : BsData μ δ) (x z : X) : ∫ y, bsHBt S x y z ∂μ = 0 := by
  have h1 : ∫ y, bsHBt S x y z ∂μ = ∫ y, inner ℝ (bsLb S x z) (S.g x y) ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall fun y => real_inner_comm _ _)
  rw [h1, bs_integral_inner_left (ν := μ) (bsLb S x z) (bs_g_row_int S x), S.hg_cent x, inner_zero_right]

/-- `∫_z hB(x,y,z) = 0`. -/
theorem bsHBt_cent_z (S : BsData μ δ) (x y : X) : ∫ z, bsHBt S x y z ∂μ = 0 := by
  have h := bs_integral_inner_left (ν := μ) (S.g x y) (bsLb_integrable S x)
  rw [bsLb_cent S x, inner_zero_right] at h
  unfold bsHBt
  exact h

/-- `∫_y HB(y,z) = 0` by Fubini and `∫_y hB(w,y,z) = 0`. -/
theorem bsHB_cent_y (S : BsData μ δ) (z : X) : ∫ y, bsHB S y z ∂μ = 0 := by
  have hF : Integrable (fun p : X × X => bsHBt S p.1 p.2 z) (μ.prod μ) := by
    refine Integrable.mono' ((bsLb_col_norm_int S z).comp_fst μ |>.const_mul S.Cg) ?_
      (Filter.Eventually.of_forall fun p => ?_)
    · have hm : Measurable (fun p : X × X => bsHBt S p.1 p.2 z) :=
        bs_measurable_inner (S.hmeas_g.comp (measurable_fst.prodMk measurable_snd))
          ((bsLb_meas_pair S).comp (measurable_fst.prodMk measurable_const))
      exact hm.aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (S.hgB _ _) (norm_nonneg _))
  unfold bsHB
  rw [← integral_integral_swap (μ := μ) (ν := μ) (f := fun w y => bsHBt S w y z) hF]
  simp only [bsHBt_cent_y, integral_zero]

/-- `∫_z HB(y,z) = 0` by Fubini and `∫_z hB(w,y,z) = 0`. -/
theorem bsHB_cent_z (S : BsData μ δ) (y : X) : ∫ z, bsHB S y z ∂μ = 0 := by
  have hF : Integrable (fun p : X × X => bsHBt S p.1 y p.2) (μ.prod μ) := by
    refine Integrable.mono' ((bsLb_prod_norm_int S).const_mul S.Cg) ?_
      (Filter.Eventually.of_forall fun p => ?_)
    · have hm : Measurable (fun p : X × X => bsHBt S p.1 y p.2) :=
        bs_measurable_inner (S.hmeas_g.comp (measurable_fst.prodMk measurable_const))
          ((bsLb_meas_pair S))
      exact hm.aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (S.hgB _ _) (norm_nonneg _))
  unfold bsHB
  rw [← integral_integral_swap (μ := μ) (ν := μ) (f := fun w z => bsHBt S w y z) hF]
  simp only [bsHBt_cent_z, integral_zero]

end RieszChaos.Proofs
