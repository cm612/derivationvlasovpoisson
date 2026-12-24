module

public import RieszChaos.Proofs.BeStaticComp
public import RieszChaos.Proofs.BeStaticBounds
public import RieszChaos.Proofs.BeStaticAlg
public import RieszChaos.Proofs.BeStaticPhi2

/-!
# The static error identity (FILE 3)

The error functional `bsErr` (the spec's `𝓔_s[Q](Z)`) equals the decomposition of `bs_identity`.
-/

@[expose] public section

open MeasureTheory Finset

namespace RieszChaos.Proofs

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {δ : ℝ}

/-- `Ls + Lb = Kf - E` (the centred kernels add up to the full kernel minus its mean). -/
theorem bsL_sum (S : BsData μ δ) (a c : X) : bsLs S a c + bsLb S a c = S.Kf a c - S.E a := by
  have hE := S.hE_def a
  have hI : ∫ z, (S.Kf a z - S.Ks a z) ∂μ = (∫ z, S.Kf a z ∂μ) - ∫ z, S.Ks a z ∂μ :=
    integral_sub (S.hKf_row a) (S.hKs_row a)
  simp only [bsLs, bsLb, bsCen, bsKb]
  rw [hI, hE]
  abel

theorem bsLs_col_norm_int (S : BsData μ δ) (k : X) : Integrable (fun w => ‖bsLs S w k‖) μ := by
  have hmI : Integrable (fun w => ∫ z, ‖S.Ks w z‖ ∂μ) μ := S.hKs_prod.norm.integral_prod_left
  exact Integrable.mono' ((S.hKs_col k).norm.add hmI) (bsLs_meas_col S k).norm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun w => by rw [norm_norm]; exact bsLs_pt S w k)

/-- `HS(j,k) + HB(j,k) = -QT(j,k)`. -/
theorem bsHS_add_HB (S : BsData μ δ) (j k : X) : bsHS S j k + bsHB S j k = -S.QT j k := by
  unfold bsHS bsHB bsHBt
  have hA : Integrable (fun w => inner ℝ (S.g w j) (bsLs S w k)) μ := by
    refine Integrable.mono' ((bsLs_col_norm_int S k).const_mul S.Cg)
      (bs_measurable_inner (S.hmeas_g.comp (measurable_id.prodMk measurable_const))
        ((bsLs_meas_col S k))).aestronglyMeasurable (Filter.Eventually.of_forall fun w => ?_)
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (S.hgB w j) (norm_nonneg _))
  have hB : Integrable (fun w => inner ℝ (S.g w j) (bsLb S w k)) μ := by
    refine Integrable.mono' ((bsLb_col_norm_int S k).const_mul S.Cg)
      (bs_measurable_inner (S.hmeas_g.comp (measurable_id.prodMk measurable_const))
        ((bsLb_meas_pair S).comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun w => ?_)
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (S.hgB w j) (norm_nonneg _))
  rw [← integral_add hA hB]
  have hsum : ∀ w, inner ℝ (S.g w j) (bsLs S w k) + inner ℝ (S.g w j) (bsLb S w k)
      = inner ℝ (S.g w j) (S.Kf w k - S.E w) := by
    intro w
    rw [← inner_add_right, bsL_sum]
  simp only [hsum]
  exact S.hI2 j k


theorem bsMS_MB_pt (S : BsData μ δ) (x y : X) :
    bsMSf S x y + bsMBf S x y
      = inner ℝ (S.g x y) (S.Kf x y) - 2 * inner ℝ (S.g x y) (S.E x) := by
  unfold bsMSf bsMBf
  have hv : S.Ks x y + (S.Kf x y - S.Ks x y - (2 : ℝ) • S.E x) = S.Kf x y - (2 : ℝ) • S.E x := by
    abel
  rw [← inner_add_right, hv, inner_sub_right, real_inner_smul_right]

theorem bsE_pair_int (S : BsData μ δ) :
    Integrable (fun q : X × X => inner ℝ (S.g q.1 q.2) (S.E q.1)) (μ.prod μ) :=
  bs_bdd_pair_int (bs_measurable_inner S.hmeas_g (S.hmeas_E.comp measurable_fst)) (C := S.Cg * S.Ce)
    fun q => by
      rw [abs_le]
      constructor
      · have := abs_real_inner_le_norm (S.g q.1 q.2) (S.E q.1)
        have h2 : ‖S.g q.1 q.2‖ * ‖S.E q.1‖ ≤ S.Cg * S.Ce :=
          mul_le_mul (S.hgB _ _) (S.hEB _) (norm_nonneg _) S.hCg0
        linarith [abs_le.mp (this.trans h2)]
      · have := abs_real_inner_le_norm (S.g q.1 q.2) (S.E q.1)
        have h2 : ‖S.g q.1 q.2‖ * ‖S.E q.1‖ ≤ S.Cg * S.Ce :=
          mul_le_mul (S.hgB _ _) (S.hEB _) (norm_nonneg _) S.hCg0
        linarith [abs_le.mp (this.trans h2)]

theorem bsE_pair_zero (S : BsData μ δ) :
    ∫ q, inner ℝ (S.g q.1 q.2) (S.E q.1) ∂(μ.prod μ) = 0 := by
  have hin : ∀ x : X, ∫ y, inner ℝ (S.g x y) (S.E x) ∂μ = 0 := fun x => by
    have h1 : ∫ y, inner ℝ (S.g x y) (S.E x) ∂μ = ∫ y, inner ℝ (S.E x) (S.g x y) ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall fun y => real_inner_comm _ _)
    rw [h1, bs_integral_inner_left (ν := μ) (S.E x) (bs_g_row_int S x), S.hg_cent x, inner_zero_right]
  rw [integral_prod (fun q : X × X => inner ℝ (S.g q.1 q.2) (S.E q.1)) (bsE_pair_int S)]
  simp only [hin, integral_zero]

/-- `Ms + Mb = -M`: the iterated integrals of the short and long pair kernels. -/
theorem bs_hMM (S : BsData μ δ) :
    (∫ x, ∫ y, bsMSf S x y ∂μ ∂μ) + (∫ x, ∫ y, bsMBf S x y ∂μ ∂μ)
      = -S.P0 := by
  have hMSI := bsMSf_int S
  have hMBI := bsMBf_int S
  have hEI := bsE_pair_int S
  have hAI : Integrable (fun q : X × X => inner ℝ (S.g q.1 q.2) (S.Kf q.1 q.2)) (μ.prod μ) := by
    refine ((hMSI.add hMBI).add (hEI.const_mul 2)).congr (Filter.Eventually.of_forall fun q => ?_)
    show bsMSf S q.1 q.2 + bsMBf S q.1 q.2 + 2 * inner ℝ (S.g q.1 q.2) (S.E q.1)
      = inner ℝ (S.g q.1 q.2) (S.Kf q.1 q.2)
    rw [bsMS_MB_pt]
    ring
  have e1 : (∫ x, ∫ y, bsMSf S x y ∂μ ∂μ) = ∫ q, bsMSf S q.1 q.2 ∂(μ.prod μ) :=
    (integral_prod (fun q : X × X => bsMSf S q.1 q.2) hMSI).symm
  have e2 : (∫ x, ∫ y, bsMBf S x y ∂μ ∂μ) = ∫ q, bsMBf S q.1 q.2 ∂(μ.prod μ) :=
    (integral_prod (fun q : X × X => bsMBf S q.1 q.2) hMBI).symm
  rw [e1, e2, ← integral_add hMSI hMBI]
  have hsplit : ∫ q, (bsMSf S q.1 q.2 + bsMBf S q.1 q.2) ∂(μ.prod μ)
      = ∫ q, inner ℝ (S.g q.1 q.2) (S.Kf q.1 q.2) ∂(μ.prod μ)
        - 2 * ∫ q, inner ℝ (S.g q.1 q.2) (S.E q.1) ∂(μ.prod μ) := by
    rw [← integral_const_mul, ← integral_sub hAI (hEI.const_mul 2)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun q => by
      show bsMSf S q.1 q.2 + bsMBf S q.1 q.2 = _
      rw [bsMS_MB_pt]
      )
  rw [hsplit, bsE_pair_zero S, S.hI1]
  ring

end RieszChaos.Proofs
