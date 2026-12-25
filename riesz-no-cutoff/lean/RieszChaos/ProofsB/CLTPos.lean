module

public import RieszChaos.ProofsB.GaussianCLTInstantiation

/-!
# Generalized Gaussian quadratic CLT with a uniform positive lower bound

The installed CLT cores assume convergence of `S = tr B^2` to a positive
limit.  For the path-loss assembly it is enough (and necessary) that `S` stay
bounded below by a positive constant; it may diverge.  The same proof goes
through with only a positive lower bound.  This file records that version.
-/

set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Matrix Set Complex
open scoped Topology InnerProductSpace RealInnerProductSpace ENNReal BigOperators Matrix.Norms.L2Operator

namespace RieszChaos.PathLossMixture

noncomputable section

variable {T : ℝ} {f : ℝ → Phase → ℝ}

/-- `hsum` for the standard Gaussian proxy, assuming only eventual positivity
of the matrix energy. -/
lemma stdGaussian_hsum_eventually_pos
    (l : ℕ → ℕ) (B : ∀ n : ℕ, Matrix (Fin (l n)) (Fin (l n)) ℝ)
    (hB : ∀ n : ℕ, (B n).IsHermitian)
    (hSpos : ∀ᶠ n : ℕ in atTop, 0 < gaussPLMatrixEnergy (B n))
    (d : ℕ → ℝ) (hd : ∀ᶠ n : ℕ in atTop, d n = Real.sqrt (2 * gaussPLMatrixEnergy (B n))) :
    Tendsto (fun n : ℕ =>
      (∑ i : Fin (l n), ((hB n).eigenvalues i) ^ 2) / (d n) ^ 2)
      atTop (𝓝 (1 / 2)) := by
  have heq : ∀ᶠ n : ℕ in atTop,
      (∑ i : Fin (l n), ((hB n).eigenvalues i) ^ 2) / (d n) ^ 2 = (1 / 2 : ℝ) := by
    filter_upwards [hSpos, hd] with n hSn hdn
    have hsum : (∑ i : Fin (l n), ((hB n).eigenvalues i) ^ 2) =
        gaussPLMatrixEnergy (B n) := (gaussPLMatrixEnergy_eq_sum_eigen_sq (B n) (hB n)).symm
    rw [hdn, hsum, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * gaussPLMatrixEnergy (B n))]
    have hne : gaussPLMatrixEnergy (B n) ≠ 0 := hSn.ne'
    field_simp [hne]
  exact (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 / 2 : ℝ)) atTop (𝓝 (1 / 2))).congr'
    (heq.mono fun n h => h.symm)

/-- `hmax` for the standard Gaussian proxy from an eventual positive lower
bound on `d`. -/
lemma stdGaussian_hmax_of_eventually_pos
    (l : ℕ → ℕ) (B : ∀ n : ℕ, Matrix (Fin (l n)) (Fin (l n)) ℝ)
    (hB : ∀ n : ℕ, (B n).IsHermitian)
    (d : ℕ → ℝ) (hd_lower : ∃ d0 : ℝ, 0 < d0 ∧ ∀ᶠ n : ℕ in atTop, d0 ≤ d n)
    (hev : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∀ i : Fin (l n), |(hB n).eigenvalues i| ≤ ε) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∀ i : Fin (l n), |(hB n).eigenvalues i| ≤ ε * d n := by
  intro ε hε
  obtain ⟨d0, hd0pos, hdle⟩ := hd_lower
  have hε' : 0 < ε * d0 := mul_pos hε hd0pos
  filter_upwards [hev (ε * d0) hε', hdle] with n hsmall hdn i
  have h1 : |(hB n).eigenvalues i| ≤ ε * d0 := hsmall i
  have h2 : ε * d0 ≤ ε * d n := mul_le_mul_of_nonneg_left hdn hε.le
  exact h1.trans h2

/-- `hsum` for the covariance-`1+B` spectral Gaussian proxy, assuming only
eventual positivity of the matrix energy. -/
lemma eigenGaussian_hsum_eventually_pos
    (l : ℕ → ℕ) (B : ∀ n : ℕ, Matrix (Fin (l n)) (Fin (l n)) ℝ)
    (hB : ∀ n : ℕ, (B n).IsHermitian)
    (hSpos : ∀ᶠ n : ℕ in atTop, 0 < gaussPLMatrixEnergy (B n))
    (d : ℕ → ℝ) (hd : ∀ᶠ n : ℕ in atTop, d n = Real.sqrt (2 * gaussPLMatrixEnergy (B n)))
    (hev : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∀ i : Fin (l n), |(hB n).eigenvalues i| ≤ ε) :
    Tendsto (fun n : ℕ =>
      (∑ i : Fin (l n),
        ((hB n).eigenvalues i * (1 + (hB n).eigenvalues i)) ^ 2) / (d n) ^ 2)
      atTop (𝓝 (1 / 2)) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  let ρ : ℝ := min (1 / 4) (δ / 2)
  have hρpos : 0 < ρ := by
    dsimp [ρ]
    exact lt_min (by norm_num) (by positivity)
  have hρle : ρ ≤ 1 / 2 := by
    dsimp [ρ]
    exact le_trans (min_le_left _ _) (by norm_num)
  have hρδ : 3 * ρ / 2 < δ := by
    have hle : ρ ≤ δ / 2 := min_le_right _ _
    nlinarith
  have hall : ∀ᶠ n : ℕ in atTop,
      0 < gaussPLMatrixEnergy (B n) ∧
      d n = Real.sqrt (2 * gaussPLMatrixEnergy (B n)) ∧
      ∀ i : Fin (l n), |(hB n).eigenvalues i| ≤ ρ := by
    filter_upwards [hSpos, hd, hev ρ hρpos] with n h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp hall
  refine ⟨N0, fun n hn => ?_⟩
  rcases hN0 n hn with ⟨hSn, hdn, hsmall⟩
  have hSn0 : 0 ≤ gaussPLMatrixEnergy (B n) := hSn.le
  have hdpos : 0 < d n := by
    rw [hdn, Real.sqrt_pos]
    positivity
  have hterm_lo : ∀ i : Fin (l n),
      (1 - 3 * ρ) * ((hB n).eigenvalues i) ^ 2 ≤
        ((hB n).eigenvalues i * (1 + (hB n).eigenvalues i)) ^ 2 := by
    intro i
    set x : ℝ := (hB n).eigenvalues i with hx
    have hxabs : |x| ≤ ρ := hsmall i
    have hxlo : -ρ ≤ x := (abs_le.mp hxabs).1
    have hxhi : x ≤ ρ := (abs_le.mp hxabs).2
    have hsquare_lo : 1 - 3 * ρ ≤ (1 + x) ^ 2 := by nlinarith [sq_nonneg x]
    have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
    calc (1 - 3 * ρ) * x ^ 2 ≤ (1 + x) ^ 2 * x ^ 2 :=
          mul_le_mul_of_nonneg_right hsquare_lo hx2
      _ = (x * (1 + x)) ^ 2 := by ring
  have hterm_hi : ∀ i : Fin (l n),
      ((hB n).eigenvalues i * (1 + (hB n).eigenvalues i)) ^ 2 ≤
        (1 + 3 * ρ) * ((hB n).eigenvalues i) ^ 2 := by
    intro i
    set x : ℝ := (hB n).eigenvalues i with hx
    have hxabs : |x| ≤ ρ := hsmall i
    have hxhi : x ≤ ρ := (abs_le.mp hxabs).2
    have hxsq : x ^ 2 ≤ ρ ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg x) hxabs 2
    have hsquare_hi : (1 + x) ^ 2 ≤ 1 + 3 * ρ := by
      have hρ2 : ρ ^ 2 ≤ ρ := by nlinarith
      nlinarith
    have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
    calc (x * (1 + x)) ^ 2 = (1 + x) ^ 2 * x ^ 2 := by ring
      _ ≤ (1 + 3 * ρ) * x ^ 2 := mul_le_mul_of_nonneg_right hsquare_hi hx2
  set S : ℝ := gaussPLMatrixEnergy (B n) with hSdef
  set T' : ℝ := ∑ i : Fin (l n),
    ((hB n).eigenvalues i * (1 + (hB n).eigenvalues i)) ^ 2 with hTdef
  have hsum_lam : (∑ i : Fin (l n), ((hB n).eigenvalues i) ^ 2) = S :=
    (gaussPLMatrixEnergy_eq_sum_eigen_sq (B n) (hB n)).symm
  have hTlo : (1 - 3 * ρ) * S ≤ T' := by
    calc (1 - 3 * ρ) * S
        = (1 - 3 * ρ) * (∑ i : Fin (l n), ((hB n).eigenvalues i) ^ 2) := by rw [hsum_lam]
      _ = ∑ i : Fin (l n),
            (1 - 3 * ρ) * ((hB n).eigenvalues i) ^ 2 := by rw [Finset.mul_sum]
      _ ≤ T' := by
          rw [hTdef]
          exact Finset.sum_le_sum fun i _ => hterm_lo i
  have hThi : T' ≤ (1 + 3 * ρ) * S := by
    calc T' = ∑ i : Fin (l n),
          ((hB n).eigenvalues i * (1 + (hB n).eigenvalues i)) ^ 2 := rfl
      _ ≤ ∑ i : Fin (l n),
            (1 + 3 * ρ) * ((hB n).eigenvalues i) ^ 2 :=
          Finset.sum_le_sum fun i _ => hterm_hi i
      _ = (1 + 3 * ρ) * (∑ i : Fin (l n), ((hB n).eigenvalues i) ^ 2) := by
          rw [Finset.mul_sum]
      _ = (1 + 3 * ρ) * S := by rw [hsum_lam]
  have hratio : T' / (d n) ^ 2 = T' / (2 * S) := by
    rw [hdn, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * S)]
  rw [Real.dist_eq, hratio]
  have hSne : S ≠ 0 := hSn.ne'
  have hdiff : T' / (2 * S) - 1 / 2 = (T' - S) / (2 * S) := by
    field_simp [hSne]
  rw [hdiff, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * S)]
  have habs : |T' - S| ≤ 3 * ρ * S := by
    rw [abs_le]
    constructor <;> nlinarith
  calc |T' - S| / (2 * S) ≤ (3 * ρ * S) / (2 * S) := by
        exact div_le_div_of_nonneg_right habs (by positivity)
    _ = 3 * ρ / 2 := by field_simp [hSne]
    _ < δ := hρδ

/-- `hmax` for the covariance-`1+B` spectral Gaussian proxy from an eventual
positive lower bound on `d`. -/
lemma eigenGaussian_hmax_of_eventually_pos
    (l : ℕ → ℕ) (B : ∀ n : ℕ, Matrix (Fin (l n)) (Fin (l n)) ℝ)
    (hB : ∀ n : ℕ, (B n).IsHermitian)
    (d : ℕ → ℝ) (hd_lower : ∃ d0 : ℝ, 0 < d0 ∧ ∀ᶠ n : ℕ in atTop, d0 ≤ d n)
    (hev : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∀ i : Fin (l n), |(hB n).eigenvalues i| ≤ ε) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ i : Fin (l n),
      |(hB n).eigenvalues i * (1 + (hB n).eigenvalues i)| ≤ ε * d n := by
  intro ε hε
  obtain ⟨d0, hd0pos, hdle⟩ := hd_lower
  have hρpos : 0 < min (1 : ℝ) (ε * d0 / 2) := by
    refine lt_min zero_lt_one ?_
    positivity
  let ρ : ℝ := min (1 : ℝ) (ε * d0 / 2)
  filter_upwards [hev ρ hρpos, hdle] with n hsmall hdn i
  have hρ1 : ρ ≤ 1 := min_le_left _ _
  have hρ2 : ρ ≤ ε * d0 / 2 := min_le_right _ _
  have hxabs : |(hB n).eigenvalues i| ≤ ρ := hsmall i
  have hxle : |(hB n).eigenvalues i| ≤ 1 := hxabs.trans hρ1
  have hone : 0 ≤ 1 + (hB n).eigenvalues i := by
    have := (abs_le.mp hxle).1
    linarith
  have hprod : |(hB n).eigenvalues i * (1 + (hB n).eigenvalues i)| ≤
      |(hB n).eigenvalues i| * 2 := by
    rw [abs_mul, abs_of_nonneg hone]
    have hle : 1 + (hB n).eigenvalues i ≤ 2 := by
      have := (abs_le.mp hxle).2
      linarith
    have hx0 : 0 ≤ |(hB n).eigenvalues i| := abs_nonneg _
    nlinarith
  have hsmall2 : |(hB n).eigenvalues i| * 2 ≤ ε * d0 := by nlinarith
  have hdle' : ε * d0 ≤ ε * d n := mul_le_mul_of_nonneg_left hdn hε.le
  exact hprod.trans (hsmall2.trans hdle')

end

end RieszChaos.PathLossMixture

namespace RieszChaos.PathLossMixture

noncomputable section

variable {T : ℝ} {f : ℝ → Phase → ℝ}

/-- `n`-indexed CLT for the `X` vector under the Gaussian reference law,
assuming only an eventual positive lower bound on the matrix energy. -/
theorem gaussianQuadraticCLTX_core_eventually
    (D : LinearisedPropagatorData 2 T f) (hT : 0 < T)
    [IsProbabilityMeasure (vlasovMeasure f 0)]
    (l : ℕ → ℕ) (φ : ∀ n : ℕ, Fin (l n) → Phase → ℝ)
    (hφ : ∀ n : ℕ, ∀ a : Fin (l n), IsCentredTest (vlasovMeasure f 0) (φ n a))
    (horth : ∀ n : ℕ, Orthonormal ℝ
      (fun a : Fin (l n) => centredTestClass (vlasovMeasure f 0) (φ n a) (hφ n a)))
    (τ : ℕ → ℝ) (hτ : ∀ᶠ n : ℕ in atTop, 0 < τ n ∧ τ n ≤ T)
    (hτ0 : Tendsto τ atTop (𝓝 0))
    (m : ℕ → ℕ) (C3 C6 : ℝ) (hC3 : 0 ≤ C3) (hC6 : 0 ≤ C6)
    (hm : ∀ᶠ n : ℕ in atTop,
      (1 : ℝ) ≤ (m n : ℝ) ∧ (m n : ℝ) ≤ 2 * (((n + 1 : ℕ) : ℝ)) ^ (1 / 500 : ℝ))
    (hCb : ∀ n : ℕ, ∀ a : Fin (l n), IsCbBound 3 (φ n a) (C3 * (m n : ℝ) ^ 6))
    (hl : ∀ᶠ n : ℕ in atTop, (l n : ℝ) ≤ C6 * (m n : ℝ) ^ 6)
    (S0 : ℝ) (hS0 : 0 < S0)
    (hS0le : ∀ᶠ n : ℕ in atTop,
      S0 ≤ gaussPLMatrixEnergy (gaussPLTubeCovMatrix D (τ n) (φ n) (hφ n)))
    (x : ℝ) :
    Tendsto (fun n : ℕ =>
      (referenceLaw f (fun _ => 0) (n + 1) .gaussian (τ n)).real
        {Z : Config (n + 1) |
          gaussPLQuadraticForm (gaussPLTubeCovMatrix D (τ n) (φ n) (hφ n))
            (gaussPLVectorX D.Φ (τ n) (φ n) Z) /
            Real.sqrt (2 * gaussPLMatrixEnergy
              (gaussPLTubeCovMatrix D (τ n) (φ n) (hφ n))) ≤ x})
      atTop (𝓝 (standardNormalCDF x)) := by
  classical
  let B : ∀ n : ℕ, Matrix (Fin (l n)) (Fin (l n)) ℝ :=
    fun n => gaussPLTubeCovMatrix D (τ n) (φ n) (hφ n)
  let hB : ∀ n : ℕ, (B n).IsHermitian :=
    fun n => gaussPLTubeCovMatrix_isHermitian D (τ n) (φ n) (hφ n)
  let S : ℕ → ℝ := fun n => gaussPLMatrixEnergy (B n)
  let d : ℕ → ℝ := fun n => Real.sqrt (2 * S n)
  let CB : ℕ → ℝ := fun n => ‖B n‖
  let μX : ∀ n : ℕ, Measure (Euc (l n)) := fun n => gaussPLXLaw f (φ n)
  let μG : ∀ n : ℕ, Measure (Euc (l n)) := fun n => stdGaussian (Euc (l n))
  let AX : ℝ := gaussPLXPolyConst C3 C6
  let AG : ℝ := gaussPLStdPolyConst C6
  let Aconst : ℝ := AX + AG
  have hAX0 : 0 ≤ AX := gaussPLXPolyConst_nonneg C3 C6 hC3 hC6
  have hAG0 : 0 ≤ AG := gaussPLStdPolyConst_nonneg C6 hC6
  have hAconst0 : 0 ≤ Aconst := add_nonneg hAX0 hAG0
  let M2 : ℕ → ℝ := fun n => Aconst * (m n : ℝ) ^ 18
  let M4 : ℕ → ℝ := fun n => Aconst * (m n : ℝ) ^ 36
  let M6 : ℕ → ℝ := fun n => Aconst * (m n : ℝ) ^ 54
  have hm0all : ∀ n : ℕ, (0 : ℝ) ≤ (m n : ℝ) := fun n => Nat.cast_nonneg _
  haveI hprobX : ∀ n : ℕ, IsProbabilityMeasure (μX n) := by
    intro n
    dsimp [μX, gaussPLXLaw]
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_testVec (φ n) (hφ n)).aemeasurable).2 inferInstance
  haveI hprobG : ∀ n : ℕ, IsProbabilityMeasure (μG n) := by
    intro n
    dsimp [μG]
    infer_instance
  have hSpos : ∀ᶠ n : ℕ in atTop, 0 < S n := by
    filter_upwards [hS0le] with n hn
    dsimp [S]
    linarith
  have hd_event : ∀ᶠ n : ℕ in atTop, 0 < d n := by
    filter_upwards [hSpos] with n hn
    dsimp [d]
    rw [Real.sqrt_pos]
    positivity
  have hd_lower : ∃ d0 : ℝ, 0 < d0 ∧ ∀ᶠ n : ℕ in atTop, d0 ≤ d n := by
    refine ⟨Real.sqrt (2 * S0), Real.sqrt_pos.mpr (by positivity), ?_⟩
    filter_upwards [hS0le] with n hn
    dsimp [d, S]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hCB_tend : Tendsto CB atTop (𝓝 0) := by
    simpa [CB, B] using tendsto_tubeCovMatrix_norm_zero D hT hτ hτ0 φ hφ horth
  have hCB_bound : ∀ᶠ n : ℕ in atTop, 0 ≤ CB n ∧ CB n ≤ 1 := by
    filter_upwards [(tendsto_order.mp hCB_tend).2 1 zero_lt_one] with n hn
    exact ⟨by dsimp [CB]; exact norm_nonneg _, le_of_lt hn⟩
  have hCBnn : ∀ n : ℕ, 0 ≤ CB n := fun n => by dsimp [CB]; exact norm_nonneg _
  have hCBop : ∀ n : ℕ, ∀ x : Euc (l n),
      ‖Matrix.toEuclideanCLM (n := Fin (l n)) (𝕜 := ℝ) (B n) x‖ ≤ CB n * ‖x‖ :=
    fun n x => toEuclideanCLM_norm_le_of_matrix_norm (B n) x
  have hev_eig : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∀ i : Fin (l n), |(hB n).eigenvalues i| ≤ ε := by
    intro ε hε
    simpa [B, hB] using
      eventually_abs_eigenvalue_tubeCovMatrix_le D hT hτ hτ0 φ hφ horth hε
  have hsum_std : Tendsto (fun n : ℕ =>
      (∑ i : Fin (l n), ((hB n).eigenvalues i) ^ 2) / (d n) ^ 2)
      atTop (𝓝 (1 / 2)) :=
    stdGaussian_hsum_eventually_pos l B hB hSpos d (Filter.Eventually.of_forall fun _ => rfl)
  have hmax_std : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∀ i : Fin (l n), |(hB n).eigenvalues i| ≤ ε * d n :=
    stdGaussian_hmax_of_eventually_pos l B hB d hd_lower hev_eig
  have hGauss : ∀ t : ℝ, Tendsto (fun n : ℕ =>
      charFun ((Measure.pi (fun _ : Fin (n + 1) => μG n)).map
        (fun X : Fin (n + 1) → Euc (l n) =>
          quadU (B n) (B n).trace (d n) (sumNorm_v3 n (empiricalScale n) X))) t)
      atTop (𝓝 (cexp (-((t : ℂ) ^ 2) * (1 / 2 : ℂ)))) := by
    intro t
    exact hGauss_std l B hB d hd_event hsum_std hmax_std t
  have hAtest0 : ∀ n : ℕ, 0 ≤ C3 * (m n : ℝ) ^ 6 := by
    intro n
    exact mul_nonneg hC3 (pow_nonneg (hm0all n) 6)
  have h2Z : ∀ n : ℕ, Integrable (fun z : Euc (l n) => ‖z‖ ^ 2) (μX n) := by
    intro n
    have h := (gaussPLXLaw_norm_pow_le (f := f) (φ n) (hφ n) (hAtest0 n) (hCb n) 1).1
    simpa [μX] using h
  have h4Z : ∀ n : ℕ, Integrable (fun z : Euc (l n) => ‖z‖ ^ 4) (μX n) := by
    intro n
    have h := (gaussPLXLaw_norm_pow_le (f := f) (φ n) (hφ n) (hAtest0 n) (hCb n) 2).1
    simpa [μX] using h
  have h6Z : ∀ n : ℕ, Integrable (fun z : Euc (l n) => ‖z‖ ^ 6) (μX n) := by
    intro n
    have h := (gaussPLXLaw_norm_pow_le (f := f) (φ n) (hφ n) (hAtest0 n) (hCb n) 3).1
    simpa [μX] using h
  have h2G : ∀ n : ℕ, Integrable (fun z : Euc (l n) => ‖z‖ ^ 2) (μG n) := by
    intro n
    have h := (stdGaussian_norm_pow2_moments (l := l n) 1 (by norm_num)).1
    simpa [μG] using h
  have h4G : ∀ n : ℕ, Integrable (fun z : Euc (l n) => ‖z‖ ^ 4) (μG n) := by
    intro n
    have h := (stdGaussian_norm_pow2_moments (l := l n) 2 (by norm_num)).1
    simpa [μG] using h
  have h6G : ∀ n : ℕ, Integrable (fun z : Euc (l n) => ‖z‖ ^ 6) (μG n) := by
    intro n
    have h := (stdGaussian_norm_pow2_moments (l := l n) 3 (by norm_num)).1
    simpa [μG] using h
  have hmeanZ : ∀ n : ℕ, ∀ a : Fin (l n),
      ∫ z : Euc (l n), z.ofLp a ∂(μX n) = 0 :=
    fun n a => gaussPLXLaw_integral_coord_zero (f := f) (φ n) (hφ n) a
  have hmeanG : ∀ n : ℕ, ∀ a : Fin (l n),
      ∫ z : Euc (l n), z.ofLp a ∂(μG n) = 0 :=
    fun n a => stdGaussian_integral_coord_zero (l n) a
  have hsecond : ∀ n : ℕ, ∀ a b : Fin (l n),
      ∫ z : Euc (l n), z.ofLp a * z.ofLp b ∂(μX n) =
        ∫ z : Euc (l n), z.ofLp a * z.ofLp b ∂(μG n) :=
    fun n a b => gaussPLXLaw_cov_eq_stdGaussian (f := f) (φ n) (hφ n) (horth n) a b
  have hmom : ∀ᶠ n : ℕ in atTop,
      0 ≤ M2 n ∧ 0 ≤ M4 n ∧ 0 ≤ M6 n ∧
      (∫ z : Euc (l n), ‖z‖ ^ 2 ∂(μX n)) ≤ M2 n ∧
      (∫ z : Euc (l n), ‖z‖ ^ 4 ∂(μX n)) ≤ M4 n ∧
      (∫ z : Euc (l n), ‖z‖ ^ 6 ∂(μX n)) ≤ M6 n ∧
      (∫ z : Euc (l n), ‖z‖ ^ 2 ∂(μG n)) ≤ M2 n ∧
      (∫ z : Euc (l n), ‖z‖ ^ 4 ∂(μG n)) ≤ M4 n ∧
      (∫ z : Euc (l n), ‖z‖ ^ 6 ∂(μG n)) ≤ M6 n := by
    filter_upwards [hm, hl] with n hmn hln
    rcases hmn with ⟨hm1, _⟩
    have hm0 : (0 : ℝ) ≤ (m n : ℝ) := hm0all n
    have hX := gaussPLXLaw_poly_moments (f := f) (φ n) (hφ n) (horth n)
      hC3 hC6 hm1 (hCb n) hln
    have hG := stdGaussian_poly_moments (l := l n) hC6 hm1 hln
    rcases hX with ⟨_, _, _, hX2, hX4, hX6⟩
    rcases hG with ⟨_, _, _, hG2, hG4, hG6⟩
    have hM2nn : 0 ≤ M2 n := mul_nonneg hAconst0 (pow_nonneg hm0 18)
    have hM4nn : 0 ≤ M4 n := mul_nonneg hAconst0 (pow_nonneg hm0 36)
    have hM6nn : 0 ≤ M6 n := mul_nonneg hAconst0 (pow_nonneg hm0 54)
    have hleX2 : (∫ z : Euc (l n), ‖z‖ ^ 2 ∂(μX n)) ≤ M2 n := by
      have hAXle : AX ≤ Aconst := by dsimp [Aconst]; linarith
      exact hX2.trans (mul_le_mul_of_nonneg_right hAXle (pow_nonneg hm0 18))
    have hleX4 : (∫ z : Euc (l n), ‖z‖ ^ 4 ∂(μX n)) ≤ M4 n := by
      have hAXle : AX ≤ Aconst := by dsimp [Aconst]; linarith
      exact hX4.trans (mul_le_mul_of_nonneg_right hAXle (pow_nonneg hm0 36))
    have hleX6 : (∫ z : Euc (l n), ‖z‖ ^ 6 ∂(μX n)) ≤ M6 n := by
      have hAXle : AX ≤ Aconst := by dsimp [Aconst]; linarith
      exact hX6.trans (mul_le_mul_of_nonneg_right hAXle (pow_nonneg hm0 54))
    have hleG2 : (∫ z : Euc (l n), ‖z‖ ^ 2 ∂(μG n)) ≤ M2 n := by
      have hAGle : AG ≤ Aconst := by dsimp [Aconst]; linarith
      exact hG2.trans (mul_le_mul_of_nonneg_right hAGle (pow_nonneg hm0 18))
    have hleG4 : (∫ z : Euc (l n), ‖z‖ ^ 4 ∂(μG n)) ≤ M4 n := by
      have hAGle : AG ≤ Aconst := by dsimp [Aconst]; linarith
      exact hG4.trans (mul_le_mul_of_nonneg_right hAGle (pow_nonneg hm0 36))
    have hleG6 : (∫ z : Euc (l n), ‖z‖ ^ 6 ∂(μG n)) ≤ M6 n := by
      have hAGle : AG ≤ Aconst := by dsimp [Aconst]; linarith
      exact hG6.trans (mul_le_mul_of_nonneg_right hAGle (pow_nonneg hm0 54))
    exact ⟨hM2nn, hM4nn, hM6nn, hleX2, hleX4, hleX6, hleG2, hleG4, hleG6⟩
  have hMnn : ∀ᶠ n : ℕ in atTop, 0 ≤ M2 n ∧ 0 ≤ M4 n ∧ 0 ≤ M6 n :=
    Filter.Eventually.of_forall fun n =>
      ⟨mul_nonneg hAconst0 (pow_nonneg (hm0all n) 18),
       mul_nonneg hAconst0 (pow_nonneg (hm0all n) 36),
       mul_nonneg hAconst0 (pow_nonneg (hm0all n) 54)⟩
  have hMpoly : ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n : ℕ in atTop,
      M2 n ≤ A * (m n : ℝ) ^ 18 ∧
      M4 n ≤ A * (m n : ℝ) ^ 36 ∧
      M6 n ≤ A * (m n : ℝ) ^ 54 := by
    refine ⟨Aconst, hAconst0, Filter.Eventually.of_forall fun n => ?_⟩
    exact ⟨le_rfl, le_rfl, le_rfl⟩
  have hrep : ∀ t : ℝ, Tendsto (fun n : ℕ =>
      quadRepError n (empiricalScale n) (d n) (CB n) (M2 n) (M4 n) (M6 n) t)
      atTop (𝓝 0) := by
    intro t
    exact quadRepError_tendsto_zero m d CB M2 M4 M6 t hd_lower ⟨1, zero_le_one, hCB_bound⟩ hMnn hm hMpoly
  have hprod := product_quadratic_CDF_tendsto_eventual l B hB (fun n => (B n).trace) d
    hd_event CB hCBnn hCBop μX μG h2Z h4Z h6Z h2G h4G h6G hmeanZ hmeanG hsecond
    M2 M4 M6 hmom hrep hGauss x
  rw [standardNormalCDF, ProbabilityTheory.cdf_eq_real]
  refine hprod.congr' ?_
  filter_upwards [hτ] with n hn
  have hmem : τ n ∈ profileTimeInterval T := ⟨le_of_lt hn.1, by linarith [hn.2]⟩
  have heq := measureReal_X_quadCDF_eq D (τ := τ n) hmem n (φ n) (hφ n) (B n) (d n) x
  simpa [B, S, d, μX] using heq.symm

end

end RieszChaos.PathLossMixture

namespace RieszChaos.PathLossMixture

noncomputable section

variable {T : ℝ} {f : ℝ → Phase → ℝ}

/-- `n`-indexed CLT for the `Y` vector under the initial product law,
assuming only an eventual positive lower bound on the matrix energy. -/
theorem gaussianQuadraticCLTY_core_eventually
    (D : LinearisedPropagatorData 2 T f) (hT : 0 < T)
    [IsProbabilityMeasure (vlasovMeasure f 0)]
    {Φ : ℝ → ℝ → Phase → Phase} (hback : GaussianBackwardTestAdjoint Φ D)
    (l : ℕ → ℕ) (φ : ∀ n : ℕ, Fin (l n) → Phase → ℝ)
    (hφ : ∀ n : ℕ, ∀ a : Fin (l n), IsCentredTest (vlasovMeasure f 0) (φ n a))
    (horth : ∀ n : ℕ, Orthonormal ℝ
      (fun a : Fin (l n) => centredTestClass (vlasovMeasure f 0) (φ n a) (hφ n a)))
    (τ : ℕ → ℝ) (hτ : ∀ n : ℕ, 0 < τ n ∧ τ n ≤ T)
    (hτ0 : Tendsto τ atTop (𝓝 0))
    (m : ℕ → ℕ) (C3 C6 : ℝ) (hC3 : 0 ≤ C3) (hC6 : 0 ≤ C6)
    (hm : ∀ᶠ n : ℕ in atTop,
      (1 : ℝ) ≤ (m n : ℝ) ∧ (m n : ℝ) ≤ 2 * (((n + 1 : ℕ) : ℝ)) ^ (1 / 500 : ℝ))
    (hCb : ∀ n : ℕ, ∀ a : Fin (l n), IsCbBound 3 (φ n a) (C3 * (m n : ℝ) ^ 6))
    (hl : ∀ᶠ n : ℕ in atTop, (l n : ℝ) ≤ C6 * (m n : ℝ) ^ 6)
    (S0 : ℝ) (hS0 : 0 < S0)
    (hS0le : ∀ᶠ n : ℕ in atTop,
      S0 ≤ gaussPLMatrixEnergy (gaussPLTubeCovMatrix D (τ n) (φ n) (hφ n)))
    (x : ℝ) :
    Tendsto (fun n : ℕ =>
      (initialProductLaw (f 0) (n + 1)).real
        {Z0 : Config (n + 1) |
          (gaussPLQuadraticForm (gaussPLTubeCovMatrix D (τ n) (φ n) (hφ n))
              (gaussPLVectorY D (τ n) (φ n) (hφ n) Z0) -
            gaussPLMatrixEnergy (gaussPLTubeCovMatrix D (τ n) (φ n) (hφ n))) /
            Real.sqrt (2 * gaussPLMatrixEnergy
              (gaussPLTubeCovMatrix D (τ n) (φ n) (hφ n))) ≤ x})
      atTop (𝓝 (standardNormalCDF x)) := by
  classical
  let B : ∀ n : ℕ, Matrix (Fin (l n)) (Fin (l n)) ℝ :=
    fun n => gaussPLTubeCovMatrix D (τ n) (φ n) (hφ n)
  let hB : ∀ n : ℕ, (B n).IsHermitian :=
    fun n => gaussPLTubeCovMatrix_isHermitian D (τ n) (φ n) (hφ n)
  let S : ℕ → ℝ := fun n => gaussPLMatrixEnergy (B n)
  let d : ℕ → ℝ := fun n => Real.sqrt (2 * S n)
  let CB : ℕ → ℝ := fun n => ‖B n‖
  let μY : ∀ n : ℕ, Measure (Euc (l n)) :=
    fun n => gaussPLYLaw D (τ := τ n) (φ n) (hφ n)
  let μG : ∀ n : ℕ, Measure (Euc (l n)) :=
    fun n => ProofsB.eigenGaussianLaw (B n) (hB n)
  obtain ⟨MU, hMU0, hMU⟩ := Ufam_norm_bound_gauss D hT
  let MB0 : ℝ := MU ^ 2 + 1
  have hMB0 : 1 ≤ MB0 := by dsimp [MB0]; nlinarith
  let AY : ℝ := gaussPLYPolyConst (Classical.choose hback) C3 C6
  let AGE : ℝ := gaussPLEigenPolyConst MB0 C6
  have hAY0 : 0 ≤ AY := by
    dsimp [AY, gaussPLYPolyConst]
    positivity
  have hAGE0 : 0 ≤ AGE := gaussPLEigenPolyConst_nonneg MB0 C6 hMB0 hC6
  let Aconst : ℝ := AY + AGE
  have hAconst0 : 0 ≤ Aconst := add_nonneg hAY0 hAGE0
  let M2 : ℕ → ℝ := fun n => Aconst * (m n : ℝ) ^ 18
  let M4 : ℕ → ℝ := fun n => Aconst * (m n : ℝ) ^ 36
  let M6 : ℕ → ℝ := fun n => Aconst * (m n : ℝ) ^ 54
  have hm0all : ∀ n : ℕ, (0 : ℝ) ≤ (m n : ℝ) := fun n => Nat.cast_nonneg _
  have hτmem : ∀ n : ℕ, τ n ∈ profileTimeInterval T :=
    fun n => ⟨le_of_lt (hτ n).1, by linarith [(hτ n).2]⟩
  have hprobY : ∀ n : ℕ, IsProbabilityMeasure (μY n) := by
    intro n
    dsimp [μY, gaussPLYLaw]
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_yVec D (τ := τ n) (φ n) (hφ n)).aemeasurable).2 inferInstance
  haveI : ∀ n : ℕ, IsProbabilityMeasure (μY n) := hprobY
  haveI : ∀ n : ℕ, IsProbabilityMeasure (μG n) := by
    intro n
    dsimp [μG]
    infer_instance
  have hSpos : ∀ᶠ n : ℕ in atTop, 0 < S n := by
    filter_upwards [hS0le] with n hn
    dsimp [S]
    linarith
  have hd_event : ∀ᶠ n : ℕ in atTop, 0 < d n := by
    filter_upwards [hSpos] with n hn
    dsimp [d]
    rw [Real.sqrt_pos]
    positivity
  have hd_lower : ∃ d0 : ℝ, 0 < d0 ∧ ∀ᶠ n : ℕ in atTop, d0 ≤ d n := by
    refine ⟨Real.sqrt (2 * S0), Real.sqrt_pos.mpr (by positivity), ?_⟩
    filter_upwards [hS0le] with n hn
    dsimp [d, S]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hCB_tend : Tendsto CB atTop (𝓝 0) := by
    simpa [CB, B] using tendsto_tubeCovMatrix_norm_zero D hT
      (Filter.Eventually.of_forall hτ) hτ0 φ hφ horth
  have hCB_bound : ∀ᶠ n : ℕ in atTop, 0 ≤ CB n ∧ CB n ≤ 1 := by
    filter_upwards [(tendsto_order.mp hCB_tend).2 1 zero_lt_one] with n hn
    exact ⟨by dsimp [CB]; exact norm_nonneg _, le_of_lt hn⟩
  have hCBnn : ∀ n : ℕ, 0 ≤ CB n := fun n => by dsimp [CB]; exact norm_nonneg _
  have hCBop : ∀ n : ℕ, ∀ x : Euc (l n),
      ‖Matrix.toEuclideanCLM (n := Fin (l n)) (𝕜 := ℝ) (B n) x‖ ≤ CB n * ‖x‖ :=
    fun n x => toEuclideanCLM_norm_le_of_matrix_norm (B n) x
  have hev_eig : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∀ i : Fin (l n), |(hB n).eigenvalues i| ≤ ε := by
    intro ε hε
    simpa [B, hB] using
      eventually_abs_eigenvalue_tubeCovMatrix_le D hT
        (Filter.Eventually.of_forall hτ) hτ0 φ hφ horth hε
  have hsum_eigen : Tendsto (fun n : ℕ =>
      (∑ i : Fin (l n),
        ((hB n).eigenvalues i * (1 + (hB n).eigenvalues i)) ^ 2) / (d n) ^ 2)
      atTop (𝓝 (1 / 2)) :=
    eigenGaussian_hsum_eventually_pos l B hB hSpos d (Filter.Eventually.of_forall fun _ => rfl) hev_eig
  have hmax_eigen : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ i : Fin (l n),
      |(hB n).eigenvalues i * (1 + (hB n).eigenvalues i)| ≤ ε * d n :=
    eigenGaussian_hmax_of_eventually_pos l B hB d hd_lower hev_eig
  have hpos : ∀ n : ℕ, ∀ i : Fin (l n), 0 ≤ 1 + (hB n).eigenvalues i :=
    fun n i => one_add_gaussPLTubeCovMatrix_eigenvalues_nonneg D (τ n) (φ n) (hφ n)
      (horth n) i
  have hGauss : ∀ t : ℝ, Tendsto (fun n : ℕ =>
      charFun ((Measure.pi (fun _ : Fin (n + 1) => μG n)).map
        (fun X : Fin (n + 1) → Euc (l n) =>
          quadU (B n) ((B n).trace + S n) (d n)
            (sumNorm_v3 n (empiricalScale n) X))) t)
      atTop (𝓝 (cexp (-((t : ℂ) ^ 2) * (1 / 2 : ℂ)))) := by
    intro t
    have h := hGauss_eigen l B hB hpos d hd_event hsum_eigen hmax_eigen t
    refine h.congr' (Filter.Eventually.of_forall fun n => ?_)
    have hc : (B n).trace + S n =
        (B n).trace + ∑ i : Fin (l n), ((hB n).eigenvalues i) ^ 2 := by
      rw [show S n = gaussPLMatrixEnergy (B n) from rfl,
        gaussPLMatrixEnergy_eq_sum_eigen_sq (B n) (hB n)]
    simp only [μG, hc]
  have hAtest0 : ∀ n : ℕ, 0 ≤ C3 * (m n : ℝ) ^ 6 := by
    intro n
    exact mul_nonneg hC3 (pow_nonneg (hm0all n) 6)
  have h6Yint : ∀ n : ℕ, Integrable (fun z : Euc (l n) => ‖z‖ ^ 6) (μY n) := by
    intro n
    obtain ⟨hyint, hybound⟩ :=
      yVec_norm_six_bound_of_backwardAdjoint D hback (φ n) (hφ n)
        (hAtest0 n) (hCb n) (hτmem n)
    have h := (gaussPLYLaw_norm_six_le D (τ := τ n) (φ n) (hφ n) hyint
      (M6 := (l n : ℝ) ^ 3 * ((2 * Classical.choose hback) *
        (C3 * (m n : ℝ) ^ 6)) ^ 6) hybound).1
    simpa [μY] using h
  have h2Y : ∀ n : ℕ, Integrable (fun z : Euc (l n) => ‖z‖ ^ 2) (μY n) :=
    fun n => integrable_norm_pow_le 2 6 (by norm_num) (h6Yint n)
  have h4Y : ∀ n : ℕ, Integrable (fun z : Euc (l n) => ‖z‖ ^ 4) (μY n) :=
    fun n => integrable_norm_pow_le 4 6 (by norm_num) (h6Yint n)
  have h2G : ∀ n : ℕ, Integrable (fun z : Euc (l n) => ‖z‖ ^ 2) (μG n) := by
    intro n
    let MBall : ℝ := 1 + ∑ i : Fin (l n), |(hB n).eigenvalues i|
    have hMBall1 : 1 ≤ MBall := by
      dsimp [MBall]
      have : 0 ≤ ∑ i : Fin (l n), |(hB n).eigenvalues i| :=
        Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith
    have hMBall : ∀ i : Fin (l n), |(hB n).eigenvalues i| ≤ MBall := by
      intro i
      dsimp [MBall]
      have hle : |(hB n).eigenvalues i| ≤
          ∑ j : Fin (l n), |(hB n).eigenvalues j| :=
        Finset.single_le_sum (fun j _ => abs_nonneg ((hB n).eigenvalues j))
          (Finset.mem_univ i)
      linarith
    have h := (eigenGaussianLaw_norm_pow2_moments (B n) (hB n) (hpos n)
      MBall hMBall1 hMBall 1 (by norm_num)).1
    simpa [μG] using h
  have h4G : ∀ n : ℕ, Integrable (fun z : Euc (l n) => ‖z‖ ^ 4) (μG n) := by
    intro n
    let MBall : ℝ := 1 + ∑ i : Fin (l n), |(hB n).eigenvalues i|
    have hMBall1 : 1 ≤ MBall := by
      dsimp [MBall]
      have : 0 ≤ ∑ i : Fin (l n), |(hB n).eigenvalues i| :=
        Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith
    have hMBall : ∀ i : Fin (l n), |(hB n).eigenvalues i| ≤ MBall := by
      intro i
      dsimp [MBall]
      have hle : |(hB n).eigenvalues i| ≤
          ∑ j : Fin (l n), |(hB n).eigenvalues j| :=
        Finset.single_le_sum (fun j _ => abs_nonneg ((hB n).eigenvalues j))
          (Finset.mem_univ i)
      linarith
    have h := (eigenGaussianLaw_norm_pow2_moments (B n) (hB n) (hpos n)
      MBall hMBall1 hMBall 2 (by norm_num)).1
    simpa [μG] using h
  have h6G : ∀ n : ℕ, Integrable (fun z : Euc (l n) => ‖z‖ ^ 6) (μG n) := by
    intro n
    let MBall : ℝ := 1 + ∑ i : Fin (l n), |(hB n).eigenvalues i|
    have hMBall1 : 1 ≤ MBall := by
      dsimp [MBall]
      have : 0 ≤ ∑ i : Fin (l n), |(hB n).eigenvalues i| :=
        Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith
    have hMBall : ∀ i : Fin (l n), |(hB n).eigenvalues i| ≤ MBall := by
      intro i
      dsimp [MBall]
      have hle : |(hB n).eigenvalues i| ≤
          ∑ j : Fin (l n), |(hB n).eigenvalues j| :=
        Finset.single_le_sum (fun j _ => abs_nonneg ((hB n).eigenvalues j))
          (Finset.mem_univ i)
      linarith
    have h := (eigenGaussianLaw_norm_pow2_moments (B n) (hB n) (hpos n)
      MBall hMBall1 hMBall 3 (by norm_num)).1
    simpa [μG] using h
  have hmeanY : ∀ n : ℕ, ∀ a : Fin (l n),
      ∫ z : Euc (l n), z.ofLp a ∂(μY n) = 0 :=
    fun n a => gaussPLYLaw_integral_coord_zero D hT (hτmem n) (φ n) (hφ n) a
  have hmeanG : ∀ n : ℕ, ∀ a : Fin (l n),
      ∫ z : Euc (l n), z.ofLp a ∂(μG n) = 0 :=
    fun n a => eigenGaussianLaw_integral_coord_zero (B n) (hB n) a
  have hMB_n : ∀ n : ℕ, ∀ i : Fin (l n), |(hB n).eigenvalues i| ≤ MB0 := by
    intro n i
    have h := (tubeCovMatrix_norm_bound D (τ := τ n) (φ n) (hφ n) (horth n)
      hMU0 (hMU (τ n) (hτmem n))).2 i
    simpa [B, hB, MB0] using h
  have hsecond : ∀ n : ℕ, ∀ a b : Fin (l n),
      ∫ z : Euc (l n), z.ofLp a * z.ofLp b ∂(μY n) =
        ∫ z : Euc (l n), z.ofLp a * z.ofLp b ∂(μG n) := by
    intro n a b
    exact gaussPLYLaw_cov_eq_eigenGaussianLaw D hT (hτmem n) (φ n) (hφ n)
      (horth n) hMB0 (hMB_n n) a b
  have hmom : ∀ᶠ n : ℕ in atTop,
      0 ≤ M2 n ∧ 0 ≤ M4 n ∧ 0 ≤ M6 n ∧
      (∫ z : Euc (l n), ‖z‖ ^ 2 ∂(μY n)) ≤ M2 n ∧
      (∫ z : Euc (l n), ‖z‖ ^ 4 ∂(μY n)) ≤ M4 n ∧
      (∫ z : Euc (l n), ‖z‖ ^ 6 ∂(μY n)) ≤ M6 n ∧
      (∫ z : Euc (l n), ‖z‖ ^ 2 ∂(μG n)) ≤ M2 n ∧
      (∫ z : Euc (l n), ‖z‖ ^ 4 ∂(μG n)) ≤ M4 n ∧
      (∫ z : Euc (l n), ‖z‖ ^ 6 ∂(μG n)) ≤ M6 n := by
    filter_upwards [hm, hl] with n hmn hln
    rcases hmn with ⟨hm1, _⟩
    have hm0 : (0 : ℝ) ≤ (m n : ℝ) := hm0all n
    have hY := gaussPLYLaw_poly_moments_of_backwardAdjoint D hback (φ n) (hφ n)
      hC3 hC6 hm1 (hCb n) hln (hτmem n)
    have hG := eigenGaussianLaw_poly_moments (B n) (hB n) (hpos n)
      hMB0 (hMB_n n) hC6 hm1 hln
    rcases hY with ⟨_, _, _, hY2, hY4, hY6⟩
    rcases hG with ⟨_, _, _, hG2, hG4, hG6⟩
    have hM2nn : 0 ≤ M2 n := mul_nonneg hAconst0 (pow_nonneg hm0 18)
    have hM4nn : 0 ≤ M4 n := mul_nonneg hAconst0 (pow_nonneg hm0 36)
    have hM6nn : 0 ≤ M6 n := mul_nonneg hAconst0 (pow_nonneg hm0 54)
    have hleY2 : (∫ z : Euc (l n), ‖z‖ ^ 2 ∂(μY n)) ≤ M2 n := by
      have hAYle : AY ≤ Aconst := by dsimp [Aconst]; linarith
      exact hY2.trans (mul_le_mul_of_nonneg_right hAYle (pow_nonneg hm0 18))
    have hleY4 : (∫ z : Euc (l n), ‖z‖ ^ 4 ∂(μY n)) ≤ M4 n := by
      have hAYle : AY ≤ Aconst := by dsimp [Aconst]; linarith
      exact hY4.trans (mul_le_mul_of_nonneg_right hAYle (pow_nonneg hm0 36))
    have hleY6 : (∫ z : Euc (l n), ‖z‖ ^ 6 ∂(μY n)) ≤ M6 n := by
      have hAYle : AY ≤ Aconst := by dsimp [Aconst]; linarith
      exact hY6.trans (mul_le_mul_of_nonneg_right hAYle (pow_nonneg hm0 54))
    have hleG2 : (∫ z : Euc (l n), ‖z‖ ^ 2 ∂(μG n)) ≤ M2 n := by
      have hAGle : AGE ≤ Aconst := by dsimp [Aconst]; linarith
      exact hG2.trans (mul_le_mul_of_nonneg_right hAGle (pow_nonneg hm0 18))
    have hleG4 : (∫ z : Euc (l n), ‖z‖ ^ 4 ∂(μG n)) ≤ M4 n := by
      have hAGle : AGE ≤ Aconst := by dsimp [Aconst]; linarith
      exact hG4.trans (mul_le_mul_of_nonneg_right hAGle (pow_nonneg hm0 36))
    have hleG6 : (∫ z : Euc (l n), ‖z‖ ^ 6 ∂(μG n)) ≤ M6 n := by
      have hAGle : AGE ≤ Aconst := by dsimp [Aconst]; linarith
      exact hG6.trans (mul_le_mul_of_nonneg_right hAGle (pow_nonneg hm0 54))
    exact ⟨hM2nn, hM4nn, hM6nn, hleY2, hleY4, hleY6, hleG2, hleG4, hleG6⟩
  have hMnn : ∀ᶠ n : ℕ in atTop, 0 ≤ M2 n ∧ 0 ≤ M4 n ∧ 0 ≤ M6 n :=
    Filter.Eventually.of_forall fun n =>
      ⟨mul_nonneg hAconst0 (pow_nonneg (hm0all n) 18),
       mul_nonneg hAconst0 (pow_nonneg (hm0all n) 36),
       mul_nonneg hAconst0 (pow_nonneg (hm0all n) 54)⟩
  have hMpoly : ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n : ℕ in atTop,
      M2 n ≤ A * (m n : ℝ) ^ 18 ∧
      M4 n ≤ A * (m n : ℝ) ^ 36 ∧
      M6 n ≤ A * (m n : ℝ) ^ 54 := by
    refine ⟨Aconst, hAconst0, Filter.Eventually.of_forall fun n => ?_⟩
    exact ⟨le_rfl, le_rfl, le_rfl⟩
  have hrep : ∀ t : ℝ, Tendsto (fun n : ℕ =>
      quadRepError n (empiricalScale n) (d n) (CB n) (M2 n) (M4 n) (M6 n) t)
      atTop (𝓝 0) := by
    intro t
    exact quadRepError_tendsto_zero m d CB M2 M4 M6 t hd_lower
      ⟨1, zero_le_one, hCB_bound⟩ hMnn hm hMpoly
  have hprod := product_quadratic_CDF_tendsto_eventual l B hB
    (fun n => (B n).trace + S n) d hd_event CB hCBnn hCBop μY μG
    h2Y h4Y h6Yint h2G h4G h6G hmeanY hmeanG hsecond
    M2 M4 M6 hmom hrep hGauss x
  rw [standardNormalCDF, ProbabilityTheory.cdf_eq_real]
  refine hprod.congr' ?_
  filter_upwards with n
  have heq := measureReal_Y_quadCDF_eq D (τ := τ n) n (φ n) (hφ n) (B n) (S n) (d n) x
  simpa [B, S, d, μY, μG] using heq.symm

end

end RieszChaos.PathLossMixture
