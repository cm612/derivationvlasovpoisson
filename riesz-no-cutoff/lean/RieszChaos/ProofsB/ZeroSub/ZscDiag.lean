module

public import RieszChaos.ProofsB.ZeroSub.ZscSpectral
public import RieszChaos.ProofsB.VarSup.ProcessLLN

/-! # The finite spectral diagonal and its negligible empirical mean -/

@[expose] public section

open MeasureTheory Filter Set
open scoped InnerProductSpace Topology ENNReal

namespace RieszChaos.ProofsB

variable {α T : ℝ} {f : ℝ → Phase → ℝ}

/-- The finite-rank integral kernel of a spectral likelihood truncation. -/
noncomputable def zsc_spectral_kernel (D : LinearisedData α T f)
    (rs : ∀ t, t ∈ profileTimeInterval T → HasSpectralResolution (A_t D.Ufam t)) (t : processTimeInterval T)
    (k : ℕ) (x y : Phase) : ℝ :=
  ∑ i ∈ thresholdFinset (zsc_res D rs t) k,
    (zsc_res D rs t).lam i * ((zsc_res D rs t).b i x * (zsc_res D rs t).b i y)

/-- The centered diagonal of the finite spectral likelihood kernel. -/
noncomputable def zsc_spectral_diag (D : LinearisedData α T f)
    (rs : ∀ t, t ∈ profileTimeInterval T → HasSpectralResolution (A_t D.Ufam t)) (t : processTimeInterval T)
    (k : ℕ) (x : Phase) : ℝ :=
  1 / 2 * ∑ i ∈ thresholdFinset (zsc_res D rs t) k,
    (zsc_res D rs t).lam i * (((zsc_res D rs t).b i x)^2 - 1)

private theorem zsc_square_split {n : ℕ} (u : Fin n → ℝ) :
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
theorem zsc_diag_identity (D : LinearisedData α T f)
    (rs : ∀ t, t ∈ profileTimeInterval T → HasSpectralResolution (A_t D.Ufam t)) (t : processTimeInterval T)
    (k : ℕ) {n : ℕ} (hn : 0 < n) (z : Config n) :
    zsc_polynomial D rs t k (fun x => varSupProcSum x z) =
      pairKernelAverage (zsc_spectral_kernel D rs t k) z + m (A_t D.Ufam t) +
        (n : ℝ)⁻¹ * ∑ i, zsc_spectral_diag D rs t k (z i) := by
  classical
  let res := zsc_res D rs t
  let F := thresholdFinset res k
  let a (i : res.ι) (j : Fin n) := res.b i (z j)
  let O (i : res.ι) : ℝ := ∑ j, ∑ l, if j < l then a i j * a i l else 0
  let diag (i : res.ι) : ℝ := ∑ j, ((a i j)^2 - 1)
  have hpair : pairKernelAverage (zsc_spectral_kernel D rs t k) z =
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
  have hdiag : (∑ j, zsc_spectral_diag D rs t k (z j)) =
      ∑ i ∈ F, (1 / 2 : ℝ) * (res.lam i * diag i) := by
    change (∑ j : Fin n, (1 / 2 : ℝ) * ∑ i ∈ F, res.lam i * ((a i j)^2 - 1)) = _
    simp only [Finset.mul_sum, diag]
    exact Finset.sum_comm
  have hterm (i : res.ι) :
      (1 / 2 : ℝ) * (res.lam i * ((varSupProcSum (res.b i) z)^2 - 1)) =
        (n : ℝ)⁻¹ * (res.lam i * O i) +
        (n : ℝ)⁻¹ * ((1 / 2) * (res.lam i * diag i)) := by
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    change (1 / 2 : ℝ) * (res.lam i * ((((Real.sqrt n)⁻¹ * ∑ j, a i j)^2) - 1)) = _
    rw [mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n), zsc_square_split]
    simp only [diag, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    change (1 / 2 : ℝ) * (res.lam i * ((n : ℝ)⁻¹ *
      (2 * O i + ∑ j, (a i j)^2) - 1)) = _
    field_simp
    ring
  rw [hpair, hdiag]
  change (1 / 2 : ℝ) * (∑ i ∈ F, res.lam i * ((varSupProcSum (res.b i) z)^2 - 1)) +
    m (A_t D.Ufam t) = _
  simp only [Finset.mul_sum, hterm, Finset.sum_add_distrib]
  ring

/-- Orthonormality makes every finite centered spectral diagonal integrable
with zero mean under the initial law. -/
theorem zsc_diag_mean (hf : FlatProfile α T f) (D : LinearisedData α T f)
    (rs : ∀ t, t ∈ profileTimeInterval T → HasSpectralResolution (A_t D.Ufam t)) (t : processTimeInterval T) (k : ℕ) :
    Measurable (zsc_spectral_diag D rs t k) ∧ Integrable (zsc_spectral_diag D rs t k) (vlasovMeasure f 0) ∧
      (∫ x, zsc_spectral_diag D rs t k x ∂vlasovMeasure f 0) = 0 := by
  let μ := vlasovMeasure f 0
  let _ : IsProbabilityMeasure μ := hf.isProbabilityMeasure_vlasovMeasure_zero
  let res := zsc_res D rs t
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

/-- The diagonal difference between the spectral polynomial and its
off-diagonal statistic vanishes in probability under the initial laws. -/
theorem zsc_diag_limit_base
    (hf : FlatProfile α T f) (D : LinearisedData α T f)
    (rs : ∀ t, t ∈ profileTimeInterval T → HasSpectralResolution (A_t D.Ufam t)) (t : processTimeInterval T) (k : ℕ)
    {ε : ℝ} (he : 0 < ε) {δ : ℝ≥0∞} (hd : 0 < δ) :
    ∀ᶠ n in atTop, initialProductLaw (f 0) n
      {z | ε < |zsc_polynomial D rs t k (fun x => varSupProcSum x z) -
        (pairKernelAverage (zsc_spectral_kernel D rs t k) z + RieszChaos.m (A_t D.Ufam t))|} ≤ δ := by
  let _ : IsProbabilityMeasure (vlasovMeasure f 0) := hf.isProbabilityMeasure_vlasovMeasure_zero
  obtain ⟨hm, hi, hz⟩ := zsc_diag_mean hf D rs t k
  have hl := varSup_process_lln hm hi hz he
  filter_upwards [eventually_ge_atTop (1 : ℕ), hl.eventually (gt_mem_nhds hd)] with n hn hb
  have heq (z : Config n) :
      zsc_polynomial D rs t k (fun x => varSupProcSum x z) -
          (pairKernelAverage (zsc_spectral_kernel D rs t k) z + RieszChaos.m (A_t D.Ufam t)) =
        (n : ℝ)⁻¹ * ∑ i, zsc_spectral_diag D rs t k (z i) := by
    rw [zsc_diag_identity D rs t k hn, add_sub_cancel_left]
  simp only [heq]
  exact hb.le

theorem zsc_diag_limit_mixture {F : ℕ → ℝ → Phase → ℝ}
    (hf : FlatProfile α T f) (H : ZsbFamily α T f F (rieszField α f))
    (D : LinearisedData α T f)
    (rs : ∀ t, t ∈ profileTimeInterval T → HasSpectralResolution (A_t D.Ufam t))
    (t : processTimeInterval T) (k : ℕ)
    {ε : ℝ} (he : 0 < ε) {δ : ℝ≥0∞} (hd : 0 < δ) :
    ∀ᶠ n in atTop, initialProductLaw (F n 0) n
      {z | ε < |zsc_polynomial D rs t k (fun x => varSupProcSum x z) -
        (pairKernelAverage (zsc_spectral_kernel D rs t k) z + m (A_t D.Ufam t))|} ≤ δ := by
  let _ : ∀ n, IsProbabilityMeasure (initialProductLaw (F n 0) n) :=
    fun n => zz_init_prob (H.prob n 0 (zov_zero_mem H.hT)) n
  let _ : ∀ n, IsProbabilityMeasure (initialProductLaw (f 0) n) :=
    fun _ => isProbabilityMeasure_initialProductLaw hf.isProbabilityMeasure_vlasovMeasure_zero
  have ht := ENNReal.tendsto_ofReal (zsb_initial_tv H)
  rw [ENNReal.ofReal_zero] at ht
  have hd' := ENNReal.half_pos hd.ne'
  filter_upwards [ht.eventually_lt_const hd', zsc_diag_limit_base hf D rs t k he hd'] with n hn hdiag
  refine (zsb_outer_le _ (initialProductLaw (f 0) n) _).trans ?_
  rw [tvDistPaper_comm]
  exact (add_le_add hdiag hn.le).trans_eq (ENNReal.add_halves _)

#print axioms zsc_square_split
#print axioms zsc_diag_identity
#print axioms zsc_diag_mean
#print axioms zsc_diag_limit_base
#print axioms zsc_diag_limit_mixture

end RieszChaos.ProofsB
