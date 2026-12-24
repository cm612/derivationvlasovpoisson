module

public import RieszChaos.Proofs.BeStaticTriple

/-!
# Centred kernels and the averaged triple kernel `HS` (FILE 3)

`Ls = Ks - ∫Ks` in the second argument, `hS(w,j,k) = ⟪g(w,j), Ls(w,k)⟫`, and
`HS(j,k) = ∫ hS(w,j,k) dμ(w)`. Bounds `|HS| ≤ 2 Cg A δ` and centring in both arguments.
-/

@[expose] public section

open MeasureTheory Finset

namespace RieszChaos.Proofs

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {δ : ℝ}

/-- `⟪f, ∫ v⟫` commutes with the integral. -/
theorem bs_integral_inner_left {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [IsProbabilityMeasure ν] (v : Pos) {f : Y → Pos} (hf : Integrable f ν) :
    ∫ y, inner ℝ v (f y) ∂ν = inner ℝ v (∫ y, f y ∂ν) := by
  have := ContinuousLinearMap.integral_comp_comm (innerSL ℝ v) hf
  simpa using this

/-- The centred column kernel `Ls(x,z) = Ks(x,z) - ∫ Ks(x,·)`. -/
noncomputable abbrev bsLs (S : BsData μ δ) (x z : X) : Pos := bsCen μ S.Ks x z

/-- `∫ Ks(x,·)` is bounded by `A δ` in norm. -/
theorem bs_row_mean_norm_le (S : BsData μ δ) (x : X) : ‖∫ z, S.Ks x z ∂μ‖ ≤ S.A * δ :=
  (norm_integral_le_integral_norm _).trans (S.hrow_s x)

theorem bsLs_integrable (S : BsData μ δ) (x : X) : Integrable (fun z => bsLs S x z) μ :=
  (S.hKs_row x).sub (integrable_const _)

theorem bsLs_cent (S : BsData μ δ) (x : X) : ∫ z, bsLs S x z ∂μ = 0 := by
  simp [bsLs, bsCen, integral_sub (S.hKs_row x) (integrable_const _)]

/-- Row `L¹` bound of the centred column kernel: `∫ ‖Ls(x,·)‖ ≤ 2 A δ`. -/
theorem bsLs_row_norm_le (S : BsData μ δ) (x : X) : ∫ z, ‖bsLs S x z‖ ∂μ ≤ 2 * (S.A * δ) := by
  have hpt : ∀ z, ‖bsLs S x z‖ ≤ ‖S.Ks x z‖ + S.A * δ := fun z => by
    simp only [bsLs, bsCen]
    refine (norm_sub_le _ _).trans ?_
    exact add_le_add le_rfl (bs_row_mean_norm_le S x)
  have hI : Integrable (fun z => ‖S.Ks x z‖ + S.A * δ) μ :=
    (S.hKs_row x).norm.add (integrable_const _)
  calc ∫ z, ‖bsLs S x z‖ ∂μ ≤ ∫ z, (‖S.Ks x z‖ + S.A * δ) ∂μ :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun z => norm_nonneg _) hI
          (Filter.Eventually.of_forall hpt)
    _ ≤ 2 * (S.A * δ) := by
        rw [integral_add (S.hKs_row x).norm (integrable_const _), integral_const]
        have := S.hrow_s x
        simp
        linarith

/-- Column bound of the centred kernel, in the first argument:
`∫ ‖Ls(w,k)‖ dμ(w) ≤ 2 A δ`. -/
theorem bsLs_col_norm_le (S : BsData μ δ) (k : X) : ∫ w, ‖bsLs S w k‖ ∂μ ≤ 2 * (S.A * δ) := by
  have hmI : Integrable (fun w => ∫ z, ‖S.Ks w z‖ ∂μ) μ := S.hKs_prod.norm.integral_prod_left
  have hmint : ∫ w, (∫ z, ‖S.Ks w z‖ ∂μ) ∂μ ≤ S.A * δ := by
    rw [integral_integral_swap (f := fun w z => ‖S.Ks w z‖) S.hKs_prod.norm]
    calc ∫ z, ∫ w, ‖S.Ks w z‖ ∂μ ∂μ ≤ ∫ _z, S.A * δ ∂μ :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun z => integral_nonneg fun w => norm_nonneg _)
            (integrable_const _) (Filter.Eventually.of_forall S.hcol_s)
      _ = S.A * δ := by simp
  have hpt : ∀ w, ‖bsLs S w k‖ ≤ ‖S.Ks w k‖ + ∫ z, ‖S.Ks w z‖ ∂μ := fun w => by
    simp only [bsLs, bsCen]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl (norm_integral_le_integral_norm _))
  have hcolI : Integrable (fun w => ‖S.Ks w k‖) μ := (S.hKs_col k).norm
  calc ∫ w, ‖bsLs S w k‖ ∂μ ≤ ∫ w, (‖S.Ks w k‖ + ∫ z, ‖S.Ks w z‖ ∂μ) ∂μ :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun w => norm_nonneg _)
          (hcolI.add hmI) (Filter.Eventually.of_forall hpt)
    _ = ∫ w, ‖S.Ks w k‖ ∂μ + ∫ w, (∫ z, ‖S.Ks w z‖ ∂μ) ∂μ := integral_add hcolI hmI
    _ ≤ 2 * (S.A * δ) := by linarith [S.hcol_s k]


theorem bsMean_meas (S : BsData μ δ) : Measurable (fun w => ∫ z, S.Ks w z ∂μ) :=
  (S.hmeas_Ks.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable

theorem bsLs_meas_pair (S : BsData μ δ) : Measurable (fun p : X × X => bsLs S p.1 p.2) :=
  S.hmeas_Ks.sub ((bsMean_meas S).comp measurable_fst)

theorem bsLs_meas_col (S : BsData μ δ) (k : X) : Measurable (fun w => bsLs S w k) :=
  (bsLs_meas_pair S).comp (measurable_id.prodMk measurable_const)

theorem bsLs_pt (S : BsData μ δ) (w k : X) :
    ‖bsLs S w k‖ ≤ ‖S.Ks w k‖ + ∫ z, ‖S.Ks w z‖ ∂μ := by
  simp only [bsLs, bsCen]
  exact (norm_sub_le _ _).trans (add_le_add le_rfl (norm_integral_le_integral_norm _))

theorem bsLs_prod_int (S : BsData μ δ) : Integrable (fun p : X × X => ‖bsLs S p.1 p.2‖) (μ.prod μ) := by
  have hbnd : Integrable (fun p : X × X => ‖S.Ks p.1 p.2‖ + ∫ z, ‖S.Ks p.1 z‖ ∂μ) (μ.prod μ) :=
    S.hKs_prod.norm.add (S.hKs_prod.norm.integral_prod_left.comp_fst μ)
  refine Integrable.mono' hbnd (bsLs_meas_pair S).norm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun p => ?_)
  rw [norm_norm]
  exact bsLs_pt S p.1 p.2

/-- Row-mean integral: `∫_w ∫_z ‖Ks(w,z)‖ ≤ A δ`. -/
theorem bsRowNorm_int (S : BsData μ δ) : ∫ w, (∫ z, ‖S.Ks w z‖ ∂μ) ∂μ ≤ S.A * δ := by
  rw [integral_integral_swap (f := fun w z => ‖S.Ks w z‖) S.hKs_prod.norm]
  calc ∫ z, ∫ w, ‖S.Ks w z‖ ∂μ ∂μ ≤ ∫ _z, S.A * δ ∂μ :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun z => integral_nonneg fun w => norm_nonneg _)
          (integrable_const _) (Filter.Eventually.of_forall S.hcol_s)
    _ = S.A * δ := by simp

/-- `Fubini` integrability of `(w,j) ↦ ⟪g(w,j), Ls(w,k)⟫` (first coordinate `w`). -/
theorem bsHS_int_first (S : BsData μ δ) (k : X) :
    Integrable (fun p : X × X => inner ℝ (S.g p.1 p.2) (bsLs S p.1 k)) (μ.prod μ) := by
  have hmI : Integrable (fun w => ∫ z, ‖S.Ks w z‖ ∂μ) μ := S.hKs_prod.norm.integral_prod_left
  have hφ : Integrable (fun w => ‖bsLs S w k‖) μ :=
    Integrable.mono' ((S.hKs_col k).norm.add hmI) (bsLs_meas_col S k).norm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun w => by rw [norm_norm]; exact bsLs_pt S w k)
  have hbnd : Integrable (fun p : X × X => S.Cg * ‖bsLs S p.1 k‖) (μ.prod μ) :=
    (hφ.comp_fst μ).const_mul S.Cg
  refine Integrable.mono' hbnd ?_ (Filter.Eventually.of_forall fun p => ?_)
  · exact (bs_measurable_inner S.hmeas_g ((bsLs_meas_col S k).comp measurable_fst)).aestronglyMeasurable
  · rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (S.hgB _ _) (norm_nonneg _))


/-- The averaged short-range triple kernel `HS(j,k) = ∫ ⟪g(w,j), Ls(w,k)⟫ dμ(w)`. -/
noncomputable def bsHS (S : BsData μ δ) (j k : X) : ℝ :=
  ∫ w, inner ℝ (S.g w j) (bsLs S w k) ∂μ

theorem bsHS_abs_le (S : BsData μ δ) (j k : X) : |bsHS S j k| ≤ S.Cg * (2 * (S.A * δ)) := by
  have hmI : Integrable (fun w => ∫ z, ‖S.Ks w z‖ ∂μ) μ := S.hKs_prod.norm.integral_prod_left
  have hcolI : Integrable (fun w => ‖S.Ks w k‖) μ := (S.hKs_col k).norm
  unfold bsHS
  calc |∫ w, inner ℝ (S.g w j) (bsLs S w k) ∂μ|
      ≤ ∫ w, |inner ℝ (S.g w j) (bsLs S w k)| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ w, S.Cg * (‖S.Ks w k‖ + ∫ z, ‖S.Ks w z‖ ∂μ) ∂μ :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun w => abs_nonneg _)
          ((hcolI.add hmI).const_mul S.Cg)
          (Filter.Eventually.of_forall fun w =>
            (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_right (S.hgB w j) (norm_nonneg _)).trans
              (mul_le_mul_of_nonneg_left (bsLs_pt S w k) S.hCg0)))
    _ = S.Cg * (∫ w, ‖S.Ks w k‖ ∂μ + ∫ w, (∫ z, ‖S.Ks w z‖ ∂μ) ∂μ) := by
        rw [integral_const_mul, integral_add hcolI hmI]
    _ ≤ S.Cg * (2 * (S.A * δ)) :=
        mul_le_mul_of_nonneg_left (by linarith [S.hcol_s k, bsRowNorm_int S]) S.hCg0

theorem bs_g_row_int (S : BsData μ δ) (w : X) : Integrable (fun j => S.g w j) μ :=
  Integrable.mono' (integrable_const S.Cg)
    (S.hmeas_g.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun j => S.hgB w j)

theorem bsHS_cent_j (S : BsData μ δ) (k : X) : ∫ j, bsHS S j k ∂μ = 0 := by
  unfold bsHS
  have hswap := integral_integral_swap (μ := μ) (ν := μ)
    (f := fun w j => inner ℝ (S.g w j) (bsLs S w k)) (bsHS_int_first S k)
  rw [← hswap]
  have hw : ∀ w, ∫ j, inner ℝ (S.g w j) (bsLs S w k) ∂μ = 0 := fun w => by
    have h1 : ∫ j, inner ℝ (S.g w j) (bsLs S w k) ∂μ = ∫ j, inner ℝ (bsLs S w k) (S.g w j) ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall fun j => real_inner_comm _ _)
    rw [h1, bs_integral_inner_left (ν := μ) (bsLs S w k) (bs_g_row_int S w), S.hg_cent w,
      inner_zero_right]
  simp only [hw, integral_zero]

theorem bsHS_cent_k (S : BsData μ δ) (j : X) : ∫ k, bsHS S j k ∂μ = 0 := by
  unfold bsHS
  have hF : Integrable (fun p : X × X => inner ℝ (S.g p.1 j) (bsLs S p.1 p.2)) (μ.prod μ) := by
    refine Integrable.mono' ((bsLs_prod_int S).const_mul S.Cg) ?_
      (Filter.Eventually.of_forall fun p => ?_)
    · have hg' : Measurable (fun p : X × X => S.g p.1 j) :=
        S.hmeas_g.comp (measurable_fst.prodMk measurable_const)
      exact (bs_measurable_inner hg' (bsLs_meas_pair S)).aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (S.hgB _ _) (norm_nonneg _))
  have hswap := integral_integral_swap (μ := μ) (ν := μ)
    (f := fun w k => inner ℝ (S.g w j) (bsLs S w k)) hF
  rw [← hswap]
  have hw : ∀ w, ∫ k, inner ℝ (S.g w j) (bsLs S w k) ∂μ = 0 := fun w => by
    have h := bs_integral_inner_left (ν := μ) (S.g w j) (bsLs_integrable S w)
    rw [bsLs_cent S w, inner_zero_right] at h
    exact h
  simp only [hw, integral_zero]


theorem bsHS_meas (S : BsData μ δ) : Measurable (fun p : X × X => bsHS S p.1 p.2) := by
  have hf : Measurable (fun q : (X × X) × X => inner ℝ (S.g q.2 q.1.1) (bsLs S q.2 q.1.2)) :=
    bs_measurable_inner (S.hmeas_g.comp (measurable_snd.prodMk (measurable_fst.fst)))
      ((bsLs_meas_pair S).comp (measurable_snd.prodMk (measurable_fst.snd)))
  exact (hf.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable

theorem bsHS_sq_int (S : BsData μ δ) :
    Integrable (fun p : X × X => bsHS S p.1 p.2 ^ 2) (μ.prod μ) := by
  refine Integrable.mono' (integrable_const ((S.Cg * (2 * (S.A * δ))) ^ 2))
    ((bsHS_meas S).pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have h := bsHS_abs_le S p.1 p.2
  calc bsHS S p.1 p.2 ^ 2 = |bsHS S p.1 p.2| ^ 2 := (sq_abs _).symm
    _ ≤ (S.Cg * (2 * (S.A * δ))) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2

end RieszChaos.Proofs
