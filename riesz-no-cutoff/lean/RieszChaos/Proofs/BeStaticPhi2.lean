module

public import RieszChaos.Proofs.BeStaticPhi

/-!
# Centring of `φB` and the triple second-moment bound (FILE 3)

`φB` is centred in each of its three arguments, is integrable on the triple product, and
`∫ φB² ≤ 16 Cg² B/δ` on `μ ⊗ (μ ⊗ μ)`.
-/

@[expose] public section

open MeasureTheory Finset

namespace RieszChaos.Proofs

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {δ : ℝ}

theorem bsHB_norm_le (S : BsData μ δ) (y z : X) :
    ‖bsHB S y z‖ ≤ S.Cg * ∫ w, ‖bsLb S w z‖ ∂μ := by
  unfold bsHB
  have hgI : Integrable (fun w => S.Cg * ‖bsLb S w z‖) μ := (bsLb_col_norm_int S z).const_mul _
  have := norm_integral_le_of_norm_le hgI
    (Filter.Eventually.of_forall fun w => by
      show ‖bsHBt S w y z‖ ≤ S.Cg * ‖bsLb S w z‖
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (S.hgB w y) (norm_nonneg _)))
  rwa [integral_const_mul] at this

theorem bsHBt_int_x (S : BsData μ δ) (y z : X) : Integrable (fun x => bsHBt S x y z) μ :=
  Integrable.mono' ((bsLb_col_norm_int S z).const_mul S.Cg)
    (bs_measurable_inner (S.hmeas_g.comp (measurable_id.prodMk measurable_const))
      ((bsLb_meas_pair S).comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by
      show ‖bsHBt S x y z‖ ≤ S.Cg * ‖bsLb S x z‖
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (S.hgB x y) (norm_nonneg _)))

theorem bsHBt_int_y (S : BsData μ δ) (x z : X) : Integrable (fun y => bsHBt S x y z) μ :=
  Integrable.mono' (integrable_const (S.Cg * ‖bsLb S x z‖))
    (bs_measurable_inner (S.hmeas_g.comp (measurable_const.prodMk measurable_id))
      (measurable_const)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => by
      show ‖bsHBt S x y z‖ ≤ S.Cg * ‖bsLb S x z‖
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (S.hgB x y) (norm_nonneg _)))

theorem bsPhiB_cent_x (S : BsData μ δ) (y z : X) : ∫ x, bsPhiB S x y z ∂μ = 0 := by
  unfold bsPhiB
  rw [integral_sub (bsHBt_int_x S y z) (integrable_const _), integral_const]
  simp [bsHB]

theorem bsPhiB_cent_y (S : BsData μ δ) (x z : X) : ∫ y, bsPhiB S x y z ∂μ = 0 := by
  unfold bsPhiB
  have hHB : Integrable (fun y => bsHB S y z) μ := by
    refine Integrable.mono' (integrable_const (S.Cg * ∫ w, ‖bsLb S w z‖ ∂μ))
      ((bsHB_meas S).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => ?_)
    exact bsHB_norm_le S y z
  rw [integral_sub (bsHBt_int_y S x z) hHB, bsHBt_cent_y S x z, bsHB_cent_y S z]
  simp

theorem bsPhiB_cent_z (S : BsData μ δ) (x y : X) : ∫ z, bsPhiB S x y z ∂μ = 0 := by
  unfold bsPhiB
  have hHB : Integrable (fun z => bsHB S y z) μ := by
    refine Integrable.mono' ((((bsLb_prod_norm_int S).integral_prod_right).const_mul S.Cg))
      ((bsHB_meas S).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => bsHB_norm_le S y z)
  have hhB : Integrable (fun z => bsHBt S x y z) μ := by
    refine Integrable.mono' ((bsLb_integrable S x).norm.const_mul S.Cg)
      (bs_measurable_inner (S.hmeas_g.comp (measurable_const.prodMk measurable_const))
        ((bsLb_meas_pair S).comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (S.hgB x y) (norm_nonneg _))
  rw [integral_sub hhB hHB, bsHBt_cent_z S x y, bsHB_cent_z S y]
  simp


theorem bsMz_meas (S : BsData μ δ) : Measurable (fun z => bsMz S z) := by
  have hf : StronglyMeasurable (fun p : X × X => ‖bsLb S p.2 p.1‖ ^ 2) :=
    (((bsLb_meas_pair S).comp measurable_swap).norm.pow_const 2).stronglyMeasurable
  exact (hf.integral_prod_right' (ν := μ)).measurable

/-- The triple second moment of the centred long-range kernel `φB`:
`∫ φB² dμ⊗(μ⊗μ) ≤ 16 Cg² B/δ`. -/
theorem bsPhiB_triple_L2 (S : BsData μ δ) :
    ∫ q, bsPhiB S q.1 q.2.1 q.2.2 ^ 2 ∂(μ.prod (μ.prod μ)) ≤ 16 * S.Cg ^ 2 * (S.B / δ) := by
  have hsqm : Measurable (fun p : X × X => ‖bsLb S p.1 p.2‖ ^ 2) :=
    (bsLb_meas_pair S).norm.pow_const 2
  have hI1 : Integrable (fun q : X × (X × X) => ‖bsLb S q.1 q.2.2‖ ^ 2) (μ.prod (μ.prod μ)) :=
    bs_integrable_triple_of_pair (G := fun x z => ‖bsLb S x z‖ ^ 2) hsqm (bsLb_prod_sq_int S)
  have hMm : Measurable (fun p : X × X => bsMz S p.2) := (bsMz_meas S).comp measurable_snd
  have hI2 : Integrable (fun q : X × (X × X) => bsMz S q.2.2) (μ.prod (μ.prod μ)) :=
    bs_integrable_triple_of_pair (G := fun _ z => bsMz S z) hMm ((bsMz_int S).comp_snd μ)
  have hD : Integrable (fun q : X × (X × X) => 2 * S.Cg ^ 2 * (‖bsLb S q.1 q.2.2‖ ^ 2 + bsMz S q.2.2))
      (μ.prod (μ.prod μ)) := (hI1.add hI2).const_mul _
  have hint : ∫ q, bsPhiB S q.1 q.2.1 q.2.2 ^ 2 ∂(μ.prod (μ.prod μ))
      ≤ ∫ q, 2 * S.Cg ^ 2 * (‖bsLb S q.1 q.2.2‖ ^ 2 + bsMz S q.2.2) ∂(μ.prod (μ.prod μ)) :=
    integral_mono_of_nonneg (Filter.Eventually.of_forall fun q => sq_nonneg _) hD
      (Filter.Eventually.of_forall fun q => bsPhiB_sq_le S q.1 q.2.1 q.2.2)
  have hA : ∫ q, ‖bsLb S q.1 q.2.2‖ ^ 2 ∂(μ.prod (μ.prod μ)) ≤ 4 * (S.B / δ) := by
    have h := bs_triple_integral_pair (μ := μ) (G := fun x z => ‖bsLb S x z‖ ^ 2) hsqm
      (bsLb_prod_sq_int S)
    rw [h, integral_prod _ (bsLb_prod_sq_int S)]
    calc ∫ x, ∫ z, ‖bsLb S x z‖ ^ 2 ∂μ ∂μ ≤ ∫ _x, 4 * (S.B / δ) ∂μ :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => integral_nonneg fun z => sq_nonneg _)
            (integrable_const _) (Filter.Eventually.of_forall fun x => bsLb_row_L2 S x)
      _ = 4 * (S.B / δ) := by simp
  have hB : ∫ q, bsMz S q.2.2 ∂(μ.prod (μ.prod μ)) ≤ 4 * (S.B / δ) := by
    have h := bs_triple_integral_pair (μ := μ) (G := fun _ z => bsMz S z) hMm
      ((bsMz_int S).comp_snd μ)
    rw [h]
    have h2 : ∫ p : X × X, bsMz S p.2 ∂(μ.prod μ) = ∫ z, bsMz S z ∂μ := by
      rw [integral_fun_snd (μ := μ) (ν := μ) (fun z => bsMz S z)]
      simp
    rw [h2]
    exact bsMz_integral_le S
  have hC : 0 ≤ 2 * S.Cg ^ 2 := by positivity
  calc ∫ q, bsPhiB S q.1 q.2.1 q.2.2 ^ 2 ∂(μ.prod (μ.prod μ))
      ≤ ∫ q, 2 * S.Cg ^ 2 * (‖bsLb S q.1 q.2.2‖ ^ 2 + bsMz S q.2.2) ∂(μ.prod (μ.prod μ)) := hint
    _ = 2 * S.Cg ^ 2 * (∫ q, ‖bsLb S q.1 q.2.2‖ ^ 2 ∂(μ.prod (μ.prod μ))
          + ∫ q, bsMz S q.2.2 ∂(μ.prod (μ.prod μ))) := by
        rw [integral_const_mul, integral_add hI1 hI2]
    _ ≤ 2 * S.Cg ^ 2 * (4 * (S.B / δ) + 4 * (S.B / δ)) := mul_le_mul_of_nonneg_left (add_le_add hA hB) hC
    _ = 16 * S.Cg ^ 2 * (S.B / δ) := by ring

end RieszChaos.Proofs
