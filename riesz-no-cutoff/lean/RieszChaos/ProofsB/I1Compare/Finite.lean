module

public import RieszChaos.ProofsB.I1Compare.Basis

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal NNReal InnerProduct InnerProductSpace

namespace RieszChaos.I1

attribute [local instance] Classical.propDecidable

open RieszChaos
open RieszChaos.ProofsB

universe u v

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {Ω : Type v} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {W : H → Ω → ℝ}
/-! ### Finite-rank operators and finite second chaos -/

/-- Finite second-chaos sum along a finite orthonormal family. -/
noncomputable def finiteChaos (W : H → Ω → ℝ) {ι : Type*} [Fintype ι]
    (b : ι → H) (lam : ι → ℝ) : Ω → ℝ :=
  fun ω => ∑ i : ι, lam i * ((W (b i) ω) ^ 2 - 1)

/-- Finite-rank self-adjoint operator associated to a finite orthonormal
family and real weights. -/
noncomputable def finiteOp {ι : Type*} [Fintype ι] (b : ι → H) (lam : ι → ℝ) :
    H →L[ℝ] H :=
  ∑ i : ι, lam i • InnerProductSpace.rankOne ℝ (b i) (b i)

lemma finiteOp_apply {ι : Type*} [Fintype ι] (b : ι → H) (lam : ι → ℝ) (x : H) :
    finiteOp b lam x = ∑ i : ι, lam i • (⟪b i, x⟫_ℝ • b i) := by
  classical
  simp [finiteOp, InnerProductSpace.rankOne_apply, smul_smul]

lemma finiteOp_isHilbertSchmidt {ι : Type*} [Fintype ι] (b : ι → H) (lam : ι → ℝ) :
    IsHilbertSchmidt (finiteOp b lam) := by
  classical
  unfold finiteOp
  refine Finset.sum_induction (s := Finset.univ)
    (fun i : ι => lam i • InnerProductSpace.rankOne ℝ (b i) (b i))
    (fun A => IsHilbertSchmidt A) ?_ ?_ ?_
  · intro A B hA hB
    exact RieszChaos.Proofs.hl_isHilbertSchmidt_add hA hB
  · exact isHilbertSchmidt_zero
  · intro i _
    exact isHilbertSchmidt_smul _ (isHilbertSchmidt_rankOne (b i) (b i)) (lam i)

lemma finiteOp_sub_isHilbertSchmidt {ι κ : Type*} [Fintype ι] [Fintype κ]
    (b : ι → H) (lam : ι → ℝ) (c : κ → H) (mu : κ → ℝ) :
    IsHilbertSchmidt (finiteOp b lam - finiteOp c mu) :=
  RieszChaos.Proofs.hl_isHilbertSchmidt_sub
    (finiteOp_isHilbertSchmidt b lam) (finiteOp_isHilbertSchmidt c mu)

/-- Matrix of a finite chaos sum in a common orthonormal basis. -/
noncomputable def chaosMatrix {d : ℕ} {ι : Type*} [Fintype ι]
    (v : Fin d → H) (b : ι → H) (lam : ι → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j => ∑ k : ι, lam k * ⟪v i, b k⟫_ℝ * ⟪v j, b k⟫_ℝ

lemma chaosMatrix_isHermitian {d : ℕ} {ι : Type*} [Fintype ι]
    (v : Fin d → H) (b : ι → H) (lam : ι → ℝ) :
    (chaosMatrix v b lam).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j => ?_
  simp only [chaosMatrix, star_trivial, Matrix.sub_apply]
  refine Finset.sum_congr rfl fun k _ => by ring

/-- Pointwise chaos of a finite symmetric matrix in an orthonormal family. -/
noncomputable def matrixChaos {d : ℕ} (W : H → Ω → ℝ) (v : Fin d → H)
    (M : Matrix (Fin d) (Fin d) ℝ) : Ω → ℝ :=
  fun ω => ∑ i : Fin d, ∑ j : Fin d,
    M i j * (W (v i) ω * W (v j) ω - if i = j then (1 : ℝ) else 0)

lemma matrixChaos_sub {d : ℕ} (W : H → Ω → ℝ) (v : Fin d → H)
    (M N : Matrix (Fin d) (Fin d) ℝ) (ω : Ω) :
    matrixChaos W v (M - N) ω = matrixChaos W v M ω - matrixChaos W v N ω := by
  classical
  simp only [matrixChaos, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]

lemma measurable_finiteChaos (hW : IsonormalProcess μ W) {ι : Type*} [Fintype ι]
    (b : ι → H) (lam : ι → ℝ) :
    Measurable (finiteChaos W b lam) := by
  classical
  unfold finiteChaos
  refine Finset.measurable_fun_sum _ fun i _ => ?_
  exact measurable_const.mul
    (((hW.measurable_coord (b i)).pow_const 2).sub measurable_const)

/-- Action of the matrix of a finite-rank operator in an orthonormal family. -/
noncomputable def matrixOpFun {d : ℕ} (v : Fin d → H)
    (M : Matrix (Fin d) (Fin d) ℝ) (x : H) : H :=
  ∑ q : Fin d, (∑ p : Fin d, M q p * ⟪v p, x⟫_ℝ) • v q
lemma finiteOp_apply_eq_matrixOpFun {d : ℕ} {ι : Type*} [Fintype ι]
    (v : Fin d → H) (hv : Orthonormal ℝ v) (f : ι → H) (lam : ι → ℝ)
    (hf : ∀ i : ι, f i = ∑ p : Fin d, ⟪v p, f i⟫_ℝ • v p) (x : H) :
    finiteOp f lam x = matrixOpFun v (chaosMatrix v f lam) x := by
  classical
  have hinner : ∀ i : ι, ⟪f i, x⟫_ℝ =
      ∑ p : Fin d, ⟪v p, f i⟫_ℝ * ⟪v p, x⟫_ℝ := by
    intro i
    conv_lhs => rw [hf i]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [real_inner_smul_left]
  rw [finiteOp_apply]
  simp only [matrixOpFun, chaosMatrix]
  calc ∑ i : ι, lam i • (⟪f i, x⟫_ℝ • f i)
      = ∑ i : ι, lam i •
          ((∑ p : Fin d, ⟪v p, f i⟫_ℝ * ⟪v p, x⟫_ℝ) •
            (∑ q : Fin d, ⟪v q, f i⟫_ℝ • v q)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1
        conv_lhs => rw [hf i]
        congr 1
        rw [sum_inner]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [real_inner_smul_left]
    _ = ∑ i : ι, ∑ q : Fin d, ∑ p : Fin d,
          ((lam i * (⟪v p, f i⟫_ℝ * ⟪v q, f i⟫_ℝ)) *
            ⟪v p, x⟫_ℝ) • v q := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.smul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_smul, Finset.smul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [smul_smul, smul_smul]
        congr 1
        ring
    _ = ∑ q : Fin d, ∑ p : Fin d,
          ((∑ i : ι, lam i * ⟪v q, f i⟫_ℝ * ⟪v p, f i⟫_ℝ) *
            ⟪v p, x⟫_ℝ) • v q := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [← Finset.sum_smul]
        congr 1
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
    _ = ∑ q : Fin d, (∑ p : Fin d,
          ((∑ i : ι, lam i * ⟪v q, f i⟫_ℝ * ⟪v p, f i⟫_ℝ) *
            ⟪v p, x⟫_ℝ)) • v q := by
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [← Finset.sum_smul]

lemma matrixOpFun_sub {d : ℕ} (v : Fin d → H) (M N : Matrix (Fin d) (Fin d) ℝ) (x : H) :
    matrixOpFun v (M - N) x = matrixOpFun v M x - matrixOpFun v N x := by
  classical
  simp only [matrixOpFun, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib,
    sub_smul, Finset.sum_sub_distrib]

/-- Hilbert--Schmidt norm of a diagonal finite second chaos operator. -/
lemma hsNorm_finiteOp_eq_sum_sq {m : ℕ} {e : Fin m → H} (he : Orthonormal ℝ e)
    (ν : Fin m → ℝ) (hC : IsHilbertSchmidt (finiteOp e ν)) :
    hsNorm (finiteOp e ν) hC ^ 2 = ∑ k : Fin m, (ν k) ^ 2 := by
  classical
  let ι := (hsBasisData (finiteOp e ν) hC).1
  let eG : HilbertBasis ι ℝ H := hsBasis (finiteOp e ν) hC
  have hnorm_i : ∀ i : ι, ‖finiteOp e ν (eG i)‖ ^ 2 =
      ∑ k : Fin m, (ν k) ^ 2 * (⟪e k, eG i⟫_ℝ) ^ 2 := by
    intro i
    rw [finiteOp_apply]
    have horth : ‖∑ k : Fin m, (ν k * ⟪e k, eG i⟫_ℝ) • e k‖ ^ 2 =
        ∑ k : Fin m, ‖(ν k * ⟪e k, eG i⟫_ℝ) • e k‖ ^ 2 :=
      norm_sum_sq_eq_sum_norm_sq_of_orthogonal
        (v := fun k : Fin m => (ν k * ⟪e k, eG i⟫_ℝ) • e k)
        (fun k l hkl => by
          rw [inner_smul_left, inner_smul_right, he.inner_eq_zero hkl]
          simp) Finset.univ
    have hEq : (∑ k : Fin m, ν k • (⟪e k, eG i⟫_ℝ • e k)) =
        ∑ k : Fin m, (ν k * ⟪e k, eG i⟫_ℝ) • e k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_smul]
    rw [hEq, horth]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [norm_smul, Real.norm_eq_abs, he.norm_eq_one k, mul_one, abs_mul, mul_pow, sq_abs]
    rw [sq_abs]
  calc hsNorm (finiteOp e ν) hC ^ 2
      = ∑' i : ι, ‖finiteOp e ν (eG i)‖ ^ 2 :=
        RieszChaos.ProofsB.hsNorm_sq_eq_tsum_basis eG hC
    _ = ∑' i : ι, ∑ k : Fin m, (ν k) ^ 2 * (⟪e k, eG i⟫_ℝ) ^ 2 := by
        exact tsum_congr fun i => hnorm_i i
    _ = ∑ k : Fin m, ∑' i : ι, (ν k) ^ 2 * (⟪e k, eG i⟫_ℝ) ^ 2 := by
        refine (Summable.tsum_finsetSum (s := Finset.univ) fun k _ => ?_)
        have hsum : Summable fun i : ι => ‖⟪eG i, e k⟫_ℝ‖ ^ 2 :=
          eG.summable_norm_inner_sq (e k)
        have hsum2 : Summable fun i : ι =>
            (ν k) ^ 2 * ‖⟪eG i, e k⟫_ℝ‖ ^ 2 := hsum.mul_left ((ν k) ^ 2)
        refine hsum2.congr fun i => ?_
        rw [Real.norm_eq_abs, sq_abs, real_inner_comm]
    _ = ∑ k : Fin m, (ν k) ^ 2 * ∑' i : ι, (⟪e k, eG i⟫_ℝ) ^ 2 := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [tsum_mul_left]
    _ = ∑ k : Fin m, (ν k) ^ 2 := by
        refine Finset.sum_congr rfl fun k _ => ?_
        have hts : (∑' i : ι, (⟪e k, eG i⟫_ℝ) ^ 2) = ‖e k‖ ^ 2 := by
          rw [← eG.tsum_norm_inner_sq (e k)]
          refine tsum_congr fun i => ?_
          rw [real_inner_comm, Real.norm_eq_abs, sq_abs]
        rw [hts, he.norm_eq_one k]
        ring

lemma integrable_sq_diff_of_fourth {f : Ω → ℝ} (hf : Measurable f)
    (h : Integrable (fun ω => |f ω| ^ 4) μ) :
    Integrable (fun ω => f ω ^ 2) μ := by
  have hdom : Integrable (fun ω => (1 : ℝ) + |f ω| ^ 4) μ :=
    (integrable_const 1).add h
  refine Integrable.mono' hdom (hf.pow_const 2).aestronglyMeasurable ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs]
  have hy : 0 ≤ f ω ^ 2 := sq_nonneg _
  rw [abs_of_nonneg hy]
  have h4 : |f ω| ^ 4 = (f ω ^ 2) ^ 2 := by
    rw [Even.pow_abs (by decide : Even 4) (f ω)]
    ring
  rw [h4]
  nlinarith [sq_nonneg (f ω ^ 2 - 1), sq_nonneg (f ω ^ 2)]

/-- Finite comparison of two finite second-chaos sums: their difference is
almost everywhere a diagonal second chaos, with the diagonal moment bounds. -/
lemma finite_chaos_compare_diag (hW : IsonormalProcess μ W)
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (b : ι → H) (hb : Orthonormal ℝ b) (lam : ι → ℝ)
    (c : κ → H) (hc : Orthonormal ℝ c) (mu : κ → ℝ) :
    ∃ (d : ℕ) (e : Fin d → H) (ν : Fin d → ℝ),
      Orthonormal ℝ e ∧
      (finiteOp b lam - finiteOp c mu = finiteOp e ν) ∧
      (fun ω => finiteChaos W b lam ω - finiteChaos W c mu ω) =ᵐ[μ]
        finiteChaos W e ν ∧
      Integrable (fun ω => (finiteChaos W b lam ω - finiteChaos W c mu ω) ^ 2) μ ∧
      (∫ ω, (finiteChaos W b lam ω - finiteChaos W c mu ω) ^ 2 ∂μ =
        unitSecondChaosSecondMoment * ∑ k : Fin d, (ν k) ^ 2) ∧
      Integrable (fun ω => |finiteChaos W b lam ω - finiteChaos W c mu ω| ^ 4) μ ∧
      (∫ ω, |finiteChaos W b lam ω - finiteChaos W c mu ω| ^ 4 ∂μ ≤
        secondChaosFourthConst * (∑ k : Fin d, (ν k) ^ 2) ^ 2) := by
  classical
  obtain ⟨d, v, hv, hb_exp, hc_exp⟩ := exists_orthonormal_envelope b c
  let Mb : Matrix (Fin d) (Fin d) ℝ := chaosMatrix v b lam
  let Mc : Matrix (Fin d) (Fin d) ℝ := chaosMatrix v c mu
  let M : Matrix (Fin d) (Fin d) ℝ := Mb - Mc
  have hMb : Mb.IsHermitian := chaosMatrix_isHermitian v b lam
  have hMc : Mc.IsHermitian := chaosMatrix_isHermitian v c mu
  have hM : M.IsHermitian := hMb.sub hMc
  obtain ⟨e, ν, he_orth, he_exp, hMdiag, he_span⟩ :=
    exists_diagonal_chaos_of_matrix v hv M hM
  have hQb_raw := weighted_chaos_eq_matrix hW v hv b hb hb_exp lam
  have hQb : finiteChaos W b lam =ᵐ[μ] matrixChaos W v Mb := by
    filter_upwards [hQb_raw] with ω hω
    simpa [finiteChaos, matrixChaos, chaosMatrix, Mb] using hω
  have hQc_raw := weighted_chaos_eq_matrix hW v hv c hc hc_exp mu
  have hQc : finiteChaos W c mu =ᵐ[μ] matrixChaos W v Mc := by
    filter_upwards [hQc_raw] with ω hω
    simpa [finiteChaos, matrixChaos, chaosMatrix, Mc] using hω
  have hmat_eq : chaosMatrix v e ν = M := by
    ext i j
    exact (hMdiag i j).symm
  have hQe_raw := weighted_chaos_eq_matrix hW v hv e he_orth he_exp ν
  have hQe : finiteChaos W e ν =ᵐ[μ] matrixChaos W v M := by
    filter_upwards [hQe_raw] with ω hω
    rw [← hmat_eq]
    simpa [finiteChaos, matrixChaos, chaosMatrix] using hω
  have hae : (fun ω => finiteChaos W b lam ω - finiteChaos W c mu ω) =ᵐ[μ]
      finiteChaos W e ν := by
    filter_upwards [hQb, hQc, hQe] with ω hωb hωc hωe
    calc finiteChaos W b lam ω - finiteChaos W c mu ω
        = matrixChaos W v Mb ω - matrixChaos W v Mc ω := by rw [hωb, hωc]
      _ = matrixChaos W v (Mb - Mc) ω := (matrixChaos_sub W v Mb Mc ω).symm
      _ = matrixChaos W v M ω := rfl
      _ = finiteChaos W e ν ω := hωe.symm
  have hdiag_fourth := diagonal_secondChaos_fourth_le hW he_orth ν
  have hdiag_fourth_int : Integrable (fun ω => (finiteChaos W e ν ω) ^ 4) μ := by
    have hfun : (fun ω : Ω => (finiteChaos W e ν ω) ^ 4) =
        fun ω => (∑ i : Fin d, ν i * ((W (e i) ω) ^ 2 - 1)) ^ 4 := rfl
    rw [hfun]
    exact hdiag_fourth.1
  have hdiag_abs_fourth_int : Integrable (fun ω => |finiteChaos W e ν ω| ^ 4) μ := by
    refine hdiag_fourth_int.congr (Filter.Eventually.of_forall fun ω => ?_)
    exact (Even.pow_abs (by decide : Even 4) (finiteChaos W e ν ω)).symm
  have hdiff_fourth_int : Integrable
      (fun ω => |finiteChaos W b lam ω - finiteChaos W c mu ω| ^ 4) μ := by
    refine hdiag_abs_fourth_int.congr ?_
    filter_upwards [hae] with ω hω
    rw [hω]
  have hdiff_meas : Measurable (fun ω =>
      finiteChaos W b lam ω - finiteChaos W c mu ω) :=
    (measurable_finiteChaos hW b lam).sub (measurable_finiteChaos hW c mu)
  have hdiff_sq_int : Integrable
      (fun ω => (finiteChaos W b lam ω - finiteChaos W c mu ω) ^ 2) μ :=
    integrable_sq_diff_of_fourth hdiff_meas hdiff_fourth_int
  have hint_fourth_eq : (∫ ω, |finiteChaos W b lam ω - finiteChaos W c mu ω| ^ 4 ∂μ) =
      ∫ ω, |finiteChaos W e ν ω| ^ 4 ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hae] with ω hω
    rw [hω]
  have hint_sq_eq : (∫ ω, (finiteChaos W b lam ω - finiteChaos W c mu ω) ^ 2 ∂μ) =
      ∫ ω, (finiteChaos W e ν ω) ^ 2 ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hae] with ω hω
    rw [hω]
  have hmat_sub_eq : chaosMatrix v e ν = Mb - Mc := by
    ext i j
    exact (hMdiag i j).symm
  have hop : finiteOp b lam - finiteOp c mu = finiteOp e ν := by
    ext x
    change finiteOp b lam x - finiteOp c mu x = finiteOp e ν x
    have hbapp := finiteOp_apply_eq_matrixOpFun v hv b lam hb_exp x
    have hcapp := finiteOp_apply_eq_matrixOpFun v hv c mu hc_exp x
    have heapp := finiteOp_apply_eq_matrixOpFun v hv e ν he_exp x
    rw [hbapp, hcapp, heapp]
    rw [← matrixOpFun_sub v Mb Mc x]
    rw [hmat_sub_eq]
  refine ⟨d, e, ν, he_orth, hop, hae, hdiff_sq_int, ?_, hdiff_fourth_int, ?_⟩
  · rw [hint_sq_eq]
    have hfun : (∫ ω : Ω, (finiteChaos W e ν ω) ^ 2 ∂μ) =
        ∫ ω : Ω, (∑ i : Fin d, ν i * ((W (e i) ω) ^ 2 - 1)) ^ 2 ∂μ := rfl
    rw [hfun]
    exact diagonal_secondChaos_second_moment hW he_orth ν
  · rw [hint_fourth_eq]
    have hfun : (∫ ω : Ω, |finiteChaos W e ν ω| ^ 4 ∂μ) =
        ∫ ω : Ω, (∑ i : Fin d, ν i * ((W (e i) ω) ^ 2 - 1)) ^ 4 ∂μ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
      simp only [finiteChaos]
      exact Even.pow_abs (by decide : Even 4) (∑ i : Fin d, ν i * ((W (e i) ω) ^ 2 - 1))
    rw [hfun]
    exact hdiag_fourth.2

/-- Finite comparison of two finite second-chaos sums with the Hilbert--Schmidt
norm of the difference of the corresponding finite-rank operators. -/
lemma finite_chaos_compare_hsNorm (hW : IsonormalProcess μ W)
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (b : ι → H) (hb : Orthonormal ℝ b) (lam : ι → ℝ)
    (c : κ → H) (hc : Orthonormal ℝ c) (mu : κ → ℝ)
    (hAB : IsHilbertSchmidt (finiteOp b lam - finiteOp c mu)) :
    Integrable (fun ω => (finiteChaos W b lam ω - finiteChaos W c mu ω) ^ 2) μ ∧
    (∫ ω, (finiteChaos W b lam ω - finiteChaos W c mu ω) ^ 2 ∂μ =
      unitSecondChaosSecondMoment *
        hsNorm (finiteOp b lam - finiteOp c mu) hAB ^ 2) ∧
    Integrable (fun ω => |finiteChaos W b lam ω - finiteChaos W c mu ω| ^ 4) μ ∧
    (∫ ω, |finiteChaos W b lam ω - finiteChaos W c mu ω| ^ 4 ∂μ ≤
      secondChaosFourthConst *
        (hsNorm (finiteOp b lam - finiteOp c mu) hAB ^ 2) ^ 2) := by
  classical
  obtain ⟨d, e, ν, he_orth, hop, hae, hint2, heq2, hint4, hbound4⟩ :=
    finite_chaos_compare_diag hW b hb lam c hc mu
  have hE : IsHilbertSchmidt (finiteOp e ν) := by
    rw [← hop]
    exact hAB
  have hsum : (∑ k : Fin d, (ν k) ^ 2) =
      hsNorm (finiteOp b lam - finiteOp c mu) hAB ^ 2 := by
    rw [← hsNorm_finiteOp_eq_sum_sq he_orth ν hE]
    exact congrArg (fun A => A ^ 2)
      (RieszChaos.ProofsB.hsNorm_congr_op hop hAB hE).symm
  refine ⟨hint2, ?_, hint4, ?_⟩
  · rw [heq2, hsum]
  · rw [← hsum]
    exact hbound4


end RieszChaos.I1
