module

public import RieszChaos.ProofsB.GaussianCLTEventLaws

/-!
# Transfer lemmas for the Gaussian quadratic CLT

This module contains:
* the identification `tr(B²) = ∑ λ_i²`;
* the spectral characteristic-function hypotheses `hsum`/`hmax` for the two
  Gaussian proxies, derived from the positive limit of `S = tr(B²)` and the
  small-time eigenvalue bound;
* an eventual-hypothesis wrapper around `product_quadratic_CDF_tendsto`.
-/

set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Matrix Set Complex
open scoped Topology InnerProductSpace RealInnerProductSpace ENNReal BigOperators

namespace RieszChaos.PathLossMixture

noncomputable section

variable {T : ℝ} {f : ℝ → Phase → ℝ}

lemma gaussPLMatrixEnergy_eq_sum_eigen_sq {l : ℕ}
    (B : Matrix (Fin l) (Fin l) ℝ) (hB : B.IsHermitian) :
    gaussPLMatrixEnergy B = ∑ i : Fin l, (hB.eigenvalues i) ^ 2 := by
  rw [gaussPLMatrixEnergy, ← sum_eigen_sq_eq_frobenius B hB]

lemma gaussianMoment_nonneg (k : ℕ) : 0 ≤ gaussianMoment k := by
  unfold gaussianMoment
  refine integral_nonneg fun t => ?_
  have ht : t ^ (2 * k) = (t ^ k) ^ 2 := by rw [← pow_mul, mul_comm]
  rw [ht]
  positivity

lemma gaussPLXPolyConst_nonneg (C3 C6 : ℝ) (_hC3 : 0 ≤ C3) (hC6 : 0 ≤ C6) :
    0 ≤ gaussPLXPolyConst C3 C6 := by
  unfold gaussPLXPolyConst
  positivity

lemma gaussPLStdPolyConst_nonneg (C6 : ℝ) (hC6 : 0 ≤ C6) :
    0 ≤ gaussPLStdPolyConst C6 := by
  unfold gaussPLStdPolyConst
  have := gaussianMoment_nonneg 1
  have := gaussianMoment_nonneg 2
  have := gaussianMoment_nonneg 3
  positivity

lemma gaussPLEigenPolyConst_nonneg (MB0 C6 : ℝ) (hMB0 : 1 ≤ MB0) (hC6 : 0 ≤ C6) :
    0 ≤ gaussPLEigenPolyConst MB0 C6 := by
  unfold gaussPLEigenPolyConst
  have := gaussianMoment_nonneg 1
  have := gaussianMoment_nonneg 2
  have := gaussianMoment_nonneg 3
  have hMB00 : 0 ≤ MB0 := le_trans zero_le_one hMB0
  positivity

/-- `hsum` for the standard Gaussian proxy. -/
lemma stdGaussian_hsum_tendsto
    (l : ℕ → ℕ) (B : ∀ n : ℕ, Matrix (Fin (l n)) (Fin (l n)) ℝ)
    (hB : ∀ n : ℕ, (B n).IsHermitian)
    (Slim : ℝ) (hSlim : 0 < Slim)
    (hS : Tendsto (fun n : ℕ => gaussPLMatrixEnergy (B n)) atTop (𝓝 Slim))
    (d : ℕ → ℝ) (hd : ∀ᶠ n : ℕ in atTop, d n = Real.sqrt (2 * gaussPLMatrixEnergy (B n))) :
    Tendsto (fun n : ℕ =>
      (∑ i : Fin (l n), ((hB n).eigenvalues i) ^ 2) / (d n) ^ 2)
      atTop (𝓝 (1 / 2)) := by
  have hSpos : ∀ᶠ n : ℕ in atTop, 0 < gaussPLMatrixEnergy (B n) :=
    (tendsto_order.mp hS).1 0 hSlim
  have heq : ∀ᶠ n : ℕ in atTop,
      (∑ i : Fin (l n), ((hB n).eigenvalues i) ^ 2) / (d n) ^ 2 = (1 / 2 : ℝ) := by
    filter_upwards [hSpos, hd] with n hSn hdn
    have hsum : (∑ i : Fin (l n), ((hB n).eigenvalues i) ^ 2) =
        gaussPLMatrixEnergy (B n) := (gaussPLMatrixEnergy_eq_sum_eigen_sq (B n) (hB n)).symm
    rw [hdn, hsum, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * gaussPLMatrixEnergy (B n))]
    have hne : gaussPLMatrixEnergy (B n) ≠ 0 := hSn.ne'
    field_simp [hne]
  exact (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 / 2 : ℝ)) atTop (𝓝 (1 / 2))).congr' (heq.mono fun n h => h.symm)

/-- `hmax` for the standard Gaussian proxy. -/
lemma stdGaussian_hmax_of_eventually
    (l : ℕ → ℕ) (B : ∀ n : ℕ, Matrix (Fin (l n)) (Fin (l n)) ℝ)
    (hB : ∀ n : ℕ, (B n).IsHermitian)
    (Slim : ℝ) (hSlim : 0 < Slim)
    (d : ℕ → ℝ) (hdlim : Tendsto d atTop (𝓝 (Real.sqrt (2 * Slim))))
    (hev : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∀ i : Fin (l n), |(hB n).eigenvalues i| ≤ ε) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∀ i : Fin (l n), |(hB n).eigenvalues i| ≤ ε * d n := by
  intro ε hε
  let L : ℝ := Real.sqrt (2 * Slim)
  have hLpos : 0 < L := by
    dsimp [L]
    exact Real.sqrt_pos.mpr (by positivity)
  have hd_ge : ∀ᶠ n : ℕ in atTop, L / 2 < d n :=
    (tendsto_order.mp hdlim).1 (L / 2) (by linarith)
  have hε' : 0 < ε * (L / 2) := by positivity
  filter_upwards [hev (ε * (L / 2)) hε', hd_ge] with n hsmall hdn i
  have h1 : |(hB n).eigenvalues i| ≤ ε * (L / 2) := hsmall i
  have h2 : ε * (L / 2) ≤ ε * d n :=
    mul_le_mul_of_nonneg_left hdn.le hε.le
  exact h1.trans h2

/-- `hsum` for the covariance-`1+B` spectral Gaussian proxy. -/
lemma eigenGaussian_hsum_tendsto
    (l : ℕ → ℕ) (B : ∀ n : ℕ, Matrix (Fin (l n)) (Fin (l n)) ℝ)
    (hB : ∀ n : ℕ, (B n).IsHermitian)
    (Slim : ℝ) (hSlim : 0 < Slim)
    (hS : Tendsto (fun n : ℕ => gaussPLMatrixEnergy (B n)) atTop (𝓝 Slim))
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
  have hSpos : ∀ᶠ n : ℕ in atTop, 0 < gaussPLMatrixEnergy (B n) :=
    (tendsto_order.mp hS).1 0 hSlim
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
  -- bounds on `(λ (1+λ))²` by `λ²`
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
  set T : ℝ := ∑ i : Fin (l n),
    ((hB n).eigenvalues i * (1 + (hB n).eigenvalues i)) ^ 2 with hTdef
  have hsum_lam : (∑ i : Fin (l n), ((hB n).eigenvalues i) ^ 2) = S :=
    (gaussPLMatrixEnergy_eq_sum_eigen_sq (B n) (hB n)).symm
  have hTlo : (1 - 3 * ρ) * S ≤ T := by
    calc (1 - 3 * ρ) * S
        = (1 - 3 * ρ) * (∑ i : Fin (l n), ((hB n).eigenvalues i) ^ 2) := by rw [hsum_lam]
      _ = ∑ i : Fin (l n),
            (1 - 3 * ρ) * ((hB n).eigenvalues i) ^ 2 := by rw [Finset.mul_sum]
      _ ≤ T := by
          rw [hTdef]
          exact Finset.sum_le_sum fun i _ => hterm_lo i
  have hThi : T ≤ (1 + 3 * ρ) * S := by
    calc T = ∑ i : Fin (l n),
          ((hB n).eigenvalues i * (1 + (hB n).eigenvalues i)) ^ 2 := rfl
      _ ≤ ∑ i : Fin (l n),
            (1 + 3 * ρ) * ((hB n).eigenvalues i) ^ 2 :=
          Finset.sum_le_sum fun i _ => hterm_hi i
      _ = (1 + 3 * ρ) * (∑ i : Fin (l n), ((hB n).eigenvalues i) ^ 2) := by
          rw [Finset.mul_sum]
      _ = (1 + 3 * ρ) * S := by rw [hsum_lam]
  have hratio : T / (d n) ^ 2 = T / (2 * S) := by
    rw [hdn, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * S)]
  rw [Real.dist_eq, hratio]
  have hSne : S ≠ 0 := hSn.ne'
  have hdiff : T / (2 * S) - 1 / 2 = (T - S) / (2 * S) := by
    field_simp [hSne]
  rw [hdiff, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * S)]
  have habs : |T - S| ≤ 3 * ρ * S := by
    rw [abs_le]
    constructor <;> nlinarith
  calc |T - S| / (2 * S) ≤ (3 * ρ * S) / (2 * S) := by
        exact div_le_div_of_nonneg_right habs (by positivity)
    _ = 3 * ρ / 2 := by field_simp [hSne]
    _ < δ := hρδ

/-- `hmax` for the covariance-`1+B` spectral Gaussian proxy. -/
lemma eigenGaussian_hmax_of_eventually
    (l : ℕ → ℕ) (B : ∀ n : ℕ, Matrix (Fin (l n)) (Fin (l n)) ℝ)
    (hB : ∀ n : ℕ, (B n).IsHermitian)
    (Slim : ℝ) (hSlim : 0 < Slim)
    (d : ℕ → ℝ) (hdlim : Tendsto d atTop (𝓝 (Real.sqrt (2 * Slim))))
    (hev : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∀ i : Fin (l n), |(hB n).eigenvalues i| ≤ ε) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ i : Fin (l n),
      |(hB n).eigenvalues i * (1 + (hB n).eigenvalues i)| ≤ ε * d n := by
  intro ε hε
  let L : ℝ := Real.sqrt (2 * Slim)
  have hLpos : 0 < L := by
    dsimp [L]; exact Real.sqrt_pos.mpr (by positivity)
  have hd_ge : ∀ᶠ n : ℕ in atTop, L / 2 < d n :=
    (tendsto_order.mp hdlim).1 (L / 2) (by linarith)
  have hρpos : 0 < min (1 : ℝ) (ε * (L / 2) / 2) := by
    refine lt_min zero_lt_one ?_
    positivity
  let ρ : ℝ := min (1 : ℝ) (ε * (L / 2) / 2)
  filter_upwards [hev ρ hρpos, hd_ge] with n hsmall hdn i
  have hρ1 : ρ ≤ 1 := min_le_left _ _
  have hρ2 : ρ ≤ ε * (L / 2) / 2 := min_le_right _ _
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
  have hsmall2 : |(hB n).eigenvalues i| * 2 ≤ ε * (L / 2) := by nlinarith
  have hdle : ε * (L / 2) ≤ ε * d n := mul_le_mul_of_nonneg_left hdn.le hε.le
  exact hprod.trans (hsmall2.trans hdle)

end

end RieszChaos.PathLossMixture

namespace RieszChaos.PathLossMixture

noncomputable section

variable {T : ℝ} {f : ℝ → Phase → ℝ}

/-- Wrapper around `product_quadratic_CDF_tendsto` allowing the strict
positivity of `d` and the moment bounds to hold only eventually.  Only the
finite initial segment is patched; the target sequence is unchanged
eventually. -/
lemma product_quadratic_CDF_tendsto_eventual
    (l : ℕ → ℕ) (B : ∀ n : ℕ, Matrix (Fin (l n)) (Fin (l n)) ℝ)
    (hB : ∀ n : ℕ, (B n).IsHermitian)
    (c d : ℕ → ℝ)
    (hd : ∀ᶠ n : ℕ in atTop, 0 < d n)
    (CB : ℕ → ℝ) (hCBnn : ∀ n : ℕ, 0 ≤ CB n)
    (hCBop : ∀ n : ℕ, ∀ x : Euc (l n),
      ‖Matrix.toEuclideanCLM (n := Fin (l n)) (𝕜 := ℝ) (B n) x‖ ≤ CB n * ‖x‖)
    (μZ μG : ∀ n : ℕ, Measure (Euc (l n)))
    [∀ n : ℕ, IsProbabilityMeasure (μZ n)]
    [∀ n : ℕ, IsProbabilityMeasure (μG n)]
    (h2Z : ∀ n : ℕ, Integrable (fun z : Euc (l n) => ‖z‖ ^ 2) (μZ n))
    (h4Z : ∀ n : ℕ, Integrable (fun z : Euc (l n) => ‖z‖ ^ 4) (μZ n))
    (h6Z : ∀ n : ℕ, Integrable (fun z : Euc (l n) => ‖z‖ ^ 6) (μZ n))
    (h2G : ∀ n : ℕ, Integrable (fun z : Euc (l n) => ‖z‖ ^ 2) (μG n))
    (h4G : ∀ n : ℕ, Integrable (fun z : Euc (l n) => ‖z‖ ^ 4) (μG n))
    (h6G : ∀ n : ℕ, Integrable (fun z : Euc (l n) => ‖z‖ ^ 6) (μG n))
    (hmeanZ : ∀ n : ℕ, ∀ a : Fin (l n),
      ∫ z : Euc (l n), z.ofLp a ∂(μZ n) = 0)
    (hmeanG : ∀ n : ℕ, ∀ a : Fin (l n),
      ∫ z : Euc (l n), z.ofLp a ∂(μG n) = 0)
    (hsecond : ∀ n : ℕ, ∀ a b : Fin (l n),
      ∫ z : Euc (l n), z.ofLp a * z.ofLp b ∂(μZ n) =
        ∫ z : Euc (l n), z.ofLp a * z.ofLp b ∂(μG n))
    (M2 M4 M6 : ℕ → ℝ)
    (hmom : ∀ᶠ n : ℕ in atTop,
      0 ≤ M2 n ∧ 0 ≤ M4 n ∧ 0 ≤ M6 n ∧
      (∫ z : Euc (l n), ‖z‖ ^ 2 ∂(μZ n)) ≤ M2 n ∧
      (∫ z : Euc (l n), ‖z‖ ^ 4 ∂(μZ n)) ≤ M4 n ∧
      (∫ z : Euc (l n), ‖z‖ ^ 6 ∂(μZ n)) ≤ M6 n ∧
      (∫ z : Euc (l n), ‖z‖ ^ 2 ∂(μG n)) ≤ M2 n ∧
      (∫ z : Euc (l n), ‖z‖ ^ 4 ∂(μG n)) ≤ M4 n ∧
      (∫ z : Euc (l n), ‖z‖ ^ 6 ∂(μG n)) ≤ M6 n)
    (hrep : ∀ t : ℝ, Tendsto (fun n : ℕ =>
      quadRepError n (empiricalScale n) (d n) (CB n) (M2 n) (M4 n) (M6 n) t)
      atTop (𝓝 0))
    (hGauss : ∀ t : ℝ, Tendsto (fun n : ℕ =>
      charFun ((Measure.pi (fun _ : Fin (n + 1) => μG n)).map
        (fun X : Fin (n + 1) → Euc (l n) =>
          quadU (B n) (c n) (d n) (sumNorm_v3 n (empiricalScale n) X))) t)
      atTop (𝓝 (cexp (-((t : ℂ) ^ 2) * (1 / 2 : ℂ)))))
    (x : ℝ) :
    Tendsto (fun n : ℕ =>
      ((Measure.pi (fun _ : Fin (n + 1) => μZ n)).map
        (fun X : Fin (n + 1) → Euc (l n) =>
          quadU (B n) (c n) (d n) (sumNorm_v3 n (empiricalScale n) X))).real
        (Set.Iic x))
      atTop (𝓝 ((gaussianReal 0 1).real (Set.Iic x))) := by
  classical
  have hev : ∀ᶠ n : ℕ in atTop, 0 < d n ∧
      (0 ≤ M2 n ∧ 0 ≤ M4 n ∧ 0 ≤ M6 n ∧
      (∫ z : Euc (l n), ‖z‖ ^ 2 ∂(μZ n)) ≤ M2 n ∧
      (∫ z : Euc (l n), ‖z‖ ^ 4 ∂(μZ n)) ≤ M4 n ∧
      (∫ z : Euc (l n), ‖z‖ ^ 6 ∂(μZ n)) ≤ M6 n ∧
      (∫ z : Euc (l n), ‖z‖ ^ 2 ∂(μG n)) ≤ M2 n ∧
      (∫ z : Euc (l n), ‖z‖ ^ 4 ∂(μG n)) ≤ M4 n ∧
      (∫ z : Euc (l n), ‖z‖ ^ 6 ∂(μG n)) ≤ M6 n) := hd.and hmom
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp hev
  let d' : ℕ → ℝ := fun n => if n < N0 then 1 else d n
  let M2' : ℕ → ℝ := fun n =>
    if n < N0 then (∫ z : Euc (l n), ‖z‖ ^ 2 ∂(μZ n)) +
      (∫ z : Euc (l n), ‖z‖ ^ 2 ∂(μG n)) + 1 else M2 n
  let M4' : ℕ → ℝ := fun n =>
    if n < N0 then (∫ z : Euc (l n), ‖z‖ ^ 4 ∂(μZ n)) +
      (∫ z : Euc (l n), ‖z‖ ^ 4 ∂(μG n)) + 1 else M4 n
  let M6' : ℕ → ℝ := fun n =>
    if n < N0 then (∫ z : Euc (l n), ‖z‖ ^ 6 ∂(μZ n)) +
      (∫ z : Euc (l n), ‖z‖ ^ 6 ∂(μG n)) + 1 else M6 n
  have hd' : ∀ n : ℕ, 0 < d' n := by
    intro n
    by_cases hn : n < N0
    · dsimp [d']; rw [ite_eq_left hn]; norm_num
    · dsimp [d']; rw [ite_eq_right hn]
      exact (hN0 n (le_of_not_gt hn)).1
  have hintZ2 : ∀ n, 0 ≤ ∫ z : Euc (l n), ‖z‖ ^ 2 ∂(μZ n) :=
    fun n => integral_nonneg fun z => pow_nonneg (norm_nonneg z) 2
  have hintZ4 : ∀ n, 0 ≤ ∫ z : Euc (l n), ‖z‖ ^ 4 ∂(μZ n) :=
    fun n => integral_nonneg fun z => pow_nonneg (norm_nonneg z) 4
  have hintZ6 : ∀ n, 0 ≤ ∫ z : Euc (l n), ‖z‖ ^ 6 ∂(μZ n) :=
    fun n => integral_nonneg fun z => pow_nonneg (norm_nonneg z) 6
  have hintG2 : ∀ n, 0 ≤ ∫ z : Euc (l n), ‖z‖ ^ 2 ∂(μG n) :=
    fun n => integral_nonneg fun z => pow_nonneg (norm_nonneg z) 2
  have hintG4 : ∀ n, 0 ≤ ∫ z : Euc (l n), ‖z‖ ^ 4 ∂(μG n) :=
    fun n => integral_nonneg fun z => pow_nonneg (norm_nonneg z) 4
  have hintG6 : ∀ n, 0 ≤ ∫ z : Euc (l n), ‖z‖ ^ 6 ∂(μG n) :=
    fun n => integral_nonneg fun z => pow_nonneg (norm_nonneg z) 6
  have hM2'nn : ∀ n, 0 ≤ M2' n := by
    intro n
    by_cases hn : n < N0
    · dsimp [M2']; rw [ite_eq_left hn]; linarith [hintZ2 n, hintG2 n]
    · dsimp [M2']; rw [ite_eq_right hn]
      exact (hN0 n (le_of_not_gt hn)).2.1
  have hM4'nn : ∀ n, 0 ≤ M4' n := by
    intro n
    by_cases hn : n < N0
    · dsimp [M4']; rw [ite_eq_left hn]; linarith [hintZ4 n, hintG4 n]
    · dsimp [M4']; rw [ite_eq_right hn]
      exact (hN0 n (le_of_not_gt hn)).2.2.1
  have hM6'nn : ∀ n, 0 ≤ M6' n := by
    intro n
    by_cases hn : n < N0
    · dsimp [M6']; rw [ite_eq_left hn]; linarith [hintZ6 n, hintG6 n]
    · dsimp [M6']; rw [ite_eq_right hn]
      exact (hN0 n (le_of_not_gt hn)).2.2.2.1
  have hM2Z' : ∀ n, (∫ z : Euc (l n), ‖z‖ ^ 2 ∂(μZ n)) ≤ M2' n := by
    intro n
    by_cases hn : n < N0
    · dsimp [M2']; rw [ite_eq_left hn]; linarith [hintG2 n]
    · dsimp [M2']; rw [ite_eq_right hn]
      exact (hN0 n (le_of_not_gt hn)).2.2.2.2.1
  have hM4Z' : ∀ n, (∫ z : Euc (l n), ‖z‖ ^ 4 ∂(μZ n)) ≤ M4' n := by
    intro n
    by_cases hn : n < N0
    · dsimp [M4']; rw [ite_eq_left hn]; linarith [hintG4 n]
    · dsimp [M4']; rw [ite_eq_right hn]
      exact (hN0 n (le_of_not_gt hn)).2.2.2.2.2.1
  have hM6Z' : ∀ n, (∫ z : Euc (l n), ‖z‖ ^ 6 ∂(μZ n)) ≤ M6' n := by
    intro n
    by_cases hn : n < N0
    · dsimp [M6']; rw [ite_eq_left hn]; linarith [hintG6 n]
    · dsimp [M6']; rw [ite_eq_right hn]
      exact (hN0 n (le_of_not_gt hn)).2.2.2.2.2.2.1
  have hM2G' : ∀ n, (∫ z : Euc (l n), ‖z‖ ^ 2 ∂(μG n)) ≤ M2' n := by
    intro n
    by_cases hn : n < N0
    · dsimp [M2']; rw [ite_eq_left hn]; linarith [hintZ2 n]
    · dsimp [M2']; rw [ite_eq_right hn]
      exact (hN0 n (le_of_not_gt hn)).2.2.2.2.2.2.2.1
  have hM4G' : ∀ n, (∫ z : Euc (l n), ‖z‖ ^ 4 ∂(μG n)) ≤ M4' n := by
    intro n
    by_cases hn : n < N0
    · dsimp [M4']; rw [ite_eq_left hn]; linarith [hintZ4 n]
    · dsimp [M4']; rw [ite_eq_right hn]
      exact (hN0 n (le_of_not_gt hn)).2.2.2.2.2.2.2.2.1
  have hM6G' : ∀ n, (∫ z : Euc (l n), ‖z‖ ^ 6 ∂(μG n)) ≤ M6' n := by
    intro n
    by_cases hn : n < N0
    · dsimp [M6']; rw [ite_eq_left hn]; linarith [hintZ6 n]
    · dsimp [M6']; rw [ite_eq_right hn]
      exact (hN0 n (le_of_not_gt hn)).2.2.2.2.2.2.2.2.2
  have heq_ev : ∀ᶠ n : ℕ in atTop,
      d' n = d n ∧ M2' n = M2 n ∧ M4' n = M4 n ∧ M6' n = M6 n := by
    refine Filter.eventually_atTop.mpr ⟨N0, fun n hn => ?_⟩
    have hnot : ¬ n < N0 := not_lt.mpr hn
    dsimp [d', M2', M4', M6']
    simp [hnot]
  have hrep' : ∀ t : ℝ, Tendsto (fun n : ℕ =>
      quadRepError n (empiricalScale n) (d' n) (CB n) (M2' n) (M4' n) (M6' n) t)
      atTop (𝓝 0) := by
    intro t
    refine (hrep t).congr' ?_
    filter_upwards [heq_ev] with n hn
    rcases hn with ⟨h1, h2, h3, h4⟩
    rw [h1, h2, h3, h4]
  have hGauss' : ∀ t : ℝ, Tendsto (fun n : ℕ =>
      charFun ((Measure.pi (fun _ : Fin (n + 1) => μG n)).map
        (fun X : Fin (n + 1) → Euc (l n) =>
          quadU (B n) (c n) (d' n) (sumNorm_v3 n (empiricalScale n) X))) t)
      atTop (𝓝 (cexp (-((t : ℂ) ^ 2) * (1 / 2 : ℂ)))) := by
    intro t
    refine (hGauss t).congr' ?_
    filter_upwards [heq_ev] with n hn
    rcases hn with ⟨h1, _, _, _⟩
    simp only [h1]
  have hprod := product_quadratic_CDF_tendsto l B hB c d' hd' CB hCBnn hCBop
    μZ μG h2Z h2G h4Z h4G h6Z h6G hmeanZ hmeanG hsecond
    M2' M4' M6' hM2'nn hM4'nn hM6'nn
    hM2Z' hM4Z' hM6Z' hM2G' hM4G' hM6G' hrep' hGauss' x
  refine hprod.congr' ?_
  filter_upwards [heq_ev] with n hn
  rcases hn with ⟨h1, _, _, _⟩
  simp only [h1]

end

end RieszChaos.PathLossMixture
