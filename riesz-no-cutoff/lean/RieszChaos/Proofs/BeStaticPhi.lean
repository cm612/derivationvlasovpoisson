module

public import RieszChaos.Proofs.BeStaticTrip

/-!
# Centred long-range triple kernel `φB` and its second moment (FILE 3)

`φB(x,y,z) = hB(x,y,z) - HB(y,z)` is centred in each argument, and
`∫ φB² dμ⊗μ⊗μ ≤ 16 Cg² B/δ`.
-/

@[expose] public section

open MeasureTheory Finset

namespace RieszChaos.Proofs

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {δ : ℝ}

theorem bsLb_col_sq_int (S : BsData μ δ) (k : X) : Integrable (fun w => ‖bsLb S w k‖ ^ 2) μ := by
  have hmL : Measurable (fun w => ‖bsLb S w k‖) :=
    ((bsLb_meas_pair S).comp (measurable_id.prodMk measurable_const)).norm
  exact Integrable.mono' (((S.hKb_col k).const_mul 2).add ((bsM2_int S).const_mul 2))
    (hmL.pow_const 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact bsLb_sq_pt S w k)

theorem bsLb_prod_sq_int (S : BsData μ δ) :
    Integrable (fun p : X × X => ‖bsLb S p.1 p.2‖ ^ 2) (μ.prod μ) :=
  Integrable.mono' ((S.hKb_prod.const_mul 2).add (((bsM2_int S).comp_fst μ).const_mul 2))
    ((bsLb_meas_pair S).norm.pow_const 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact bsLb_sq_pt S p.1 p.2)

/-- The column second moment of `Lb`, as a function of the second argument. -/
noncomputable def bsMz (S : BsData μ δ) (z : X) : ℝ := ∫ w, ‖bsLb S w z‖ ^ 2 ∂μ

theorem bsMz_int (S : BsData μ δ) : Integrable (fun z => bsMz S z) μ :=
  (bsLb_prod_sq_int S).integral_prod_right

theorem bsMz_integral_le (S : BsData μ δ) : ∫ z, bsMz S z ∂μ ≤ 4 * (S.B / δ) := by
  unfold bsMz
  rw [← integral_integral_swap (f := fun w z => ‖bsLb S w z‖ ^ 2) (bsLb_prod_sq_int S)]
  calc ∫ w, ∫ z, ‖bsLb S w z‖ ^ 2 ∂μ ∂μ ≤ ∫ _w, 4 * (S.B / δ) ∂μ :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun w => integral_nonneg fun z => sq_nonneg _)
          (integrable_const _) (Filter.Eventually.of_forall fun w => bsLb_row_L2 S w)
    _ = 4 * (S.B / δ) := by simp

/-- Triple integral of a function of `(x, z)`: the middle variable integrates out. -/
theorem bs_triple_integral_pair {G : X → X → ℝ} (hG : Measurable (fun p : X × X => G p.1 p.2))
    (hGI : Integrable (fun p : X × X => G p.1 p.2) (μ.prod μ)) :
    ∫ q, G q.1 q.2.2 ∂(μ.prod (μ.prod μ)) = ∫ p, G p.1 p.2 ∂(μ.prod μ) := by
  rw [integral_prod _ (bs_integrable_triple_of_pair hG hGI)]
  have hin : ∀ x, ∫ p : X × X, G x p.2 ∂(μ.prod μ) = ∫ z, G x z ∂μ := fun x => by
    rw [integral_fun_snd (μ := μ) (ν := μ) (fun z => G x z)]
    simp
  simp only [hin]
  rw [integral_prod _ hGI]

/-- Pointwise domination `φB² ≤ 2 Cg² (‖Lb(x,z)‖² + M(z))`. -/
theorem bsPhiB_sq_le (S : BsData μ δ) (x y z : X) :
    bsPhiB S x y z ^ 2 ≤ 2 * S.Cg ^ 2 * (‖bsLb S x z‖ ^ 2 + bsMz S z) := by
  have hh : bsHBt S x y z ^ 2 ≤ S.Cg ^ 2 * ‖bsLb S x z‖ ^ 2 := by
    have h1 : |bsHBt S x y z| ≤ S.Cg * ‖bsLb S x z‖ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (S.hgB x y) (norm_nonneg _))
    have h2 : bsHBt S x y z ^ 2 = |bsHBt S x y z| ^ 2 := (sq_abs _).symm
    rw [h2]
    exact (pow_le_pow_left₀ (abs_nonneg _) h1 2).trans (by rw [mul_pow])
  have hHB : bsHB S y z ^ 2 ≤ S.Cg ^ 2 * bsMz S z := by
    have hint : ‖bsHB S y z‖ ≤ S.Cg * ∫ w, ‖bsLb S w z‖ ∂μ := by
      unfold bsHB
      have hgI : Integrable (fun w => S.Cg * ‖bsLb S w z‖) μ := (bsLb_col_norm_int S z).const_mul _
      have := norm_integral_le_of_norm_le hgI
        (Filter.Eventually.of_forall fun w => by
          show ‖bsHBt S w y z‖ ≤ S.Cg * ‖bsLb S w z‖
          exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (S.hgB w y) (norm_nonneg _)))
      rw [integral_const_mul] at this
      exact this
    have hjen : (∫ w, ‖bsLb S w z‖ ∂μ) ^ 2 ≤ bsMz S z :=
      bs_sq_integral_le (bsLb_col_norm_int S z) (bsLb_col_sq_int S z)
    have hsq : bsHB S y z ^ 2 ≤ (S.Cg * ∫ w, ‖bsLb S w z‖ ∂μ) ^ 2 := by
      have h0 : 0 ≤ S.Cg * ∫ w, ‖bsLb S w z‖ ∂μ :=
        mul_nonneg S.hCg0 (integral_nonneg fun w => norm_nonneg _)
      have := pow_le_pow_left₀ (norm_nonneg _) hint 2
      rwa [Real.norm_eq_abs, sq_abs] at this
    calc bsHB S y z ^ 2 ≤ (S.Cg * ∫ w, ‖bsLb S w z‖ ∂μ) ^ 2 := hsq
      _ = S.Cg ^ 2 * (∫ w, ‖bsLb S w z‖ ∂μ) ^ 2 := by ring
      _ ≤ S.Cg ^ 2 * bsMz S z := mul_le_mul_of_nonneg_left hjen (sq_nonneg _)
  have hfin : bsPhiB S x y z ^ 2 ≤ 2 * bsHBt S x y z ^ 2 + 2 * bsHB S y z ^ 2 := by
    unfold bsPhiB
    nlinarith [sq_nonneg (bsHBt S x y z + bsHB S y z)]
  calc bsPhiB S x y z ^ 2 ≤ 2 * bsHBt S x y z ^ 2 + 2 * bsHB S y z ^ 2 := hfin
    _ ≤ 2 * (S.Cg ^ 2 * ‖bsLb S x z‖ ^ 2) + 2 * (S.Cg ^ 2 * bsMz S z) :=
        add_le_add (mul_le_mul_of_nonneg_left hh (by norm_num))
          (mul_le_mul_of_nonneg_left hHB (by norm_num))
    _ = 2 * S.Cg ^ 2 * (‖bsLb S x z‖ ^ 2 + bsMz S z) := by ring

end RieszChaos.Proofs
