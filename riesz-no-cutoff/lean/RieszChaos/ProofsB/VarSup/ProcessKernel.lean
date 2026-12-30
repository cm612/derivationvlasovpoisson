module

public import RieszChaos.ProofsB.VarSup.ProcessCriteria

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory
open scoped InnerProductSpace

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {hf : BaseProfile α T f}

/-- The finite-rank integral kernel of a spectral likelihood truncation. -/
noncomputable def varSupProcKernel (P : VarSupExperiment hf) (t : processTimeInterval T)
    (k : ℕ) (x y : Phase) : ℝ :=
  ∑ i ∈ thresholdFinset (varSupProcessRes P t) k,
    (varSupProcessRes P t).lam i * ((varSupProcessRes P t).b i x * (varSupProcessRes P t).b i y)

/-- The centered diagonal of the finite spectral likelihood kernel. -/
noncomputable def varSupProcDiag (P : VarSupExperiment hf) (t : processTimeInterval T)
    (k : ℕ) (x : Phase) : ℝ :=
  1 / 2 * ∑ i ∈ thresholdFinset (varSupProcessRes P t) k,
    (varSupProcessRes P t).lam i * (((varSupProcessRes P t).b i x)^2 - 1)

private theorem varSup_process_square_split {n : ℕ} (u : Fin n → ℝ) :
    (∑ i, u i)^2 = 2 * (∑ i, ∑ j, if i < j then u i * u j else 0) + ∑ i, u i ^ 2 := by
  classical
  have he (i j : Fin n) : u i * u j =
      (if i < j then u i * u j else 0) + (if j < i then u j * u i else 0) +
        (if i = j then u i ^ 2 else 0) := by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, h.ne, not_lt_of_ge h.le]
    · simp [pow_two]
    · simp [h, h.ne', not_lt_of_ge h.le, mul_comm]
  have hswap : (∑ i : Fin n, ∑ j : Fin n, if j < i then u j * u i else 0) =
      ∑ i : Fin n, ∑ j : Fin n, if i < j then u i * u j else 0 := Finset.sum_comm
  calc
    _ = ∑ i : Fin n, ∑ j : Fin n, u i * u j := by
      rw [pow_two, Finset.sum_mul]
      simp only [Finset.mul_sum]
    _ = ∑ i : Fin n, ∑ j : Fin n,
        ((if i < j then u i * u j else 0) + (if j < i then u j * u i else 0) +
          (if i = j then u i ^ 2 else 0)) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => he i j
    _ = _ := by
      simp only [Finset.sum_add_distrib]
      rw [hswap]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, two_mul]

/-- The polynomial equals its off-diagonal statistic, normalization, and
the sample mean of its centered diagonal. -/
theorem varSup_process_diag_identity (P : VarSupExperiment hf) (t : processTimeInterval T)
    (k : ℕ) {n : ℕ} (hn : 0 < n) (z : Config n) :
    varSupProcPolynomial P t k (fun x => varSupProcSum x z) =
      pairKernelAverage (varSupProcKernel P t k) z + m (A_t P.D.Ufam t) +
        (n : ℝ)⁻¹ * ∑ i, varSupProcDiag P t k (z i) := by
  classical
  let res := varSupProcessRes P t
  let F := thresholdFinset res k
  let a (i : res.ι) (j : Fin n) := res.b i (z j)
  let O (i : res.ι) : ℝ := ∑ j, ∑ l, if j < l then a i j * a i l else 0
  let D (i : res.ι) : ℝ := ∑ j, ((a i j)^2 - 1)
  have hpair : pairKernelAverage (varSupProcKernel P t k) z =
      (n : ℝ)⁻¹ * ∑ i ∈ F, res.lam i * O i := by
    unfold pairKernelAverage
    apply congrArg ((n : ℝ)⁻¹ * ·)
    change (∑ j : Fin n, ∑ l : Fin n,
      if j < l then (∑ i ∈ F, res.lam i * (a i j * a i l)) else 0) = _
    have hite (j l : Fin n) :
        (if j < l then (∑ i ∈ F, res.lam i * (a i j * a i l)) else 0) =
          ∑ i ∈ F, if j < l then res.lam i * (a i j * a i l) else 0 := by
      by_cases h : j < l <;> simp [h]
    simp_rw [hite]
    calc
      _ = ∑ j : Fin n, ∑ i ∈ F, ∑ l : Fin n, if j < l then res.lam i * (a i j * a i l) else 0 :=
        Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = ∑ i ∈ F, ∑ j : Fin n, ∑ l : Fin n, if j < l then res.lam i * (a i j * a i l) else 0 :=
        Finset.sum_comm
      _ = _ := by simp only [O, Finset.mul_sum, mul_ite, mul_zero]
  have hdiag : (∑ j, varSupProcDiag P t k (z j)) =
      ∑ i ∈ F, (1 / 2 : ℝ) * (res.lam i * D i) := by
    change (∑ j : Fin n, (1 / 2 : ℝ) * ∑ i ∈ F, res.lam i * ((a i j)^2 - 1)) = _
    simp only [Finset.mul_sum, D]
    exact Finset.sum_comm
  have hterm (i : res.ι) :
      (1 / 2 : ℝ) * (res.lam i * ((varSupProcSum (res.b i) z)^2 - 1)) =
        (n : ℝ)⁻¹ * (res.lam i * O i) +
        (n : ℝ)⁻¹ * ((1 / 2) * (res.lam i * D i)) := by
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    change (1 / 2 : ℝ) * (res.lam i * ((((Real.sqrt n)⁻¹ * ∑ j, a i j)^2) - 1)) = _
    rw [mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n), varSup_process_square_split]
    simp only [D, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    change (1 / 2 : ℝ) * (res.lam i * ((n : ℝ)⁻¹ *
      (2 * O i + ∑ j, (a i j)^2) - 1)) = _
    field_simp
    ring
  rw [hpair, hdiag]
  change (1 / 2 : ℝ) * (∑ i ∈ F, res.lam i * ((varSupProcSum (res.b i) z)^2 - 1)) +
    m (A_t P.D.Ufam t) = _
  simp only [Finset.mul_sum, hterm, Finset.sum_add_distrib]
  ring

/-- Orthonormality makes every finite centered spectral diagonal integrable
with zero mean under the initial law. -/
theorem varSup_process_diag_mean (P : VarSupExperiment hf) (t : processTimeInterval T) (k : ℕ) :
    Measurable (varSupProcDiag P t k) ∧ Integrable (varSupProcDiag P t k) (vlasovMeasure f 0) ∧
      (∫ x, varSupProcDiag P t k x ∂vlasovMeasure f 0) = 0 := by
  let μ := vlasovMeasure f 0
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_vlasovMeasure_zero hf
  let res := varSupProcessRes P t
  let F := thresholdFinset res k
  let D (i : res.ι) (x : Phase) := res.lam i * ((res.b i x)^2 - 1)
  have hmeas (i : res.ι) : Measurable (D i) :=
    measurable_const.mul (((Lp.stronglyMeasurable (res.b i)).measurable.pow_const 2).sub measurable_const)
  have hsq (i : res.ι) : Integrable (fun x => (res.b i x)^2) μ :=
    (Lp.memLp (res.b i)).integrable_sq
  have hi (i : res.ι) : Integrable (D i) μ := ((hsq i).sub (integrable_const 1)).const_mul _
  refine ⟨measurable_const.mul (Finset.measurable_sum F fun i _ => hmeas i),
    (integrable_finsetSum F fun i _ => hi i).const_mul _, ?_⟩
  have hmean (i : res.ι) : (∫ x, (res.b i x)^2 ∂μ) = 1 := by
    have hinner : ⟪res.b i, res.b i⟫_ℝ = (1 : ℝ) := by
      rw [real_inner_self_eq_norm_sq, res.b.orthonormal.norm_eq_one i, one_pow]
    rw [L2.inner_def] at hinner
    simpa only [RCLike.inner_apply, RCLike.conj_to_real, pow_two] using hinner
  have hDmean (i : res.ι) : (∫ x, D i x ∂μ) = 0 := by
    unfold D
    rw [integral_const_mul, integral_sub (hsq i) (integrable_const 1), hmean,
      integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self, mul_zero]
  change (∫ x, (1 / 2 : ℝ) * ∑ i ∈ F, D i x ∂μ) = 0
  rw [integral_const_mul, integral_finsetSum F (fun i _ => hi i)]
  simp only [hDmean, Finset.sum_const_zero, mul_zero]

end RieszChaos.ProofsB
