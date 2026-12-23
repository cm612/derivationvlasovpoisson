module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.Matrix.Order

/-!
# Sign comparison for Rademacher averages

For a real matrix `M : Matrix ι κ ℝ` with operator norm at most `A` and `0 ≤ q ≤ 1/(4A²)`,
the average over signs `ε ∈ {±1}^κ` of `exp (q ‖M ε‖²)` is at most `exp (2q ∑ M_ij²)`
(`sign_comparison`). Route: Gaussian linearisation `exp (q ‖v‖²) = E_G exp (√(2q) ⟨G, v⟩)`
with a standard Gaussian vector `G`, `cosh y ≤ exp (y²/2)` summed over signs, and the
Gaussian quadratic form `E exp (q ⟨G, S G⟩) ≤ exp (2q tr S)` for `S = M Mᵀ` in its eigenbasis.
The Gaussian quadratic bound uses `(1 - x)^{-1/2} ≤ exp x` for `x = 2qλ ∈ [0,1/2]` per eigenvalue.
Schur's test (`schur_test`) gives the operator-norm hypothesis from row and column sums.
-/


@[expose] public section

namespace VPFPChaos

open MeasureTheory ProbabilityTheory Real Finset Matrix

noncomputable section

/-- The Laplace transform of the standard normal law: `E e^{tZ} = e^{t²/2}`. -/
lemma integral_exp_mul_gauss (t : ℝ) : ∫ z, exp (t * z) ∂(gaussianReal 0 1) = exp (t ^ 2 / 2) := by
  have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) t
  simpa [mgf] using h

/-- Pointwise form of the density of `N(0,1)` times `exp (a x²)`. -/
lemma density_mul_exp_sq (a : ℝ) (x : ℝ) :
    gaussianPDFReal 0 1 x • exp (a * x ^ 2) = (√(2 * π))⁻¹ * exp (-((1 - 2 * a) / 2) * x ^ 2) := by
  simp only [gaussianPDFReal, smul_eq_mul, NNReal.coe_one, mul_one, sub_zero]
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- `E exp(a Z²) = (1 - 2a)^{-1/2}` for `Z ~ N(0,1)` and `a < 1/2`. -/
lemma integral_exp_sq_gauss {a : ℝ} (ha : a < 1 / 2) :
    ∫ z, exp (a * z ^ 2) ∂(gaussianReal 0 1) = √(1 / (1 - 2 * a)) := by
  have hb : (0:ℝ) < (1 - 2 * a) / 2 := by linarith
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp_rw [density_mul_exp_sq]
  rw [integral_const_mul, integral_gaussian]
  rw [← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
  congr 1
  field_simp

/-- `exp (a Z²)` is integrable for `Z ~ N(0,1)` and `a < 1/2`. -/
lemma integrable_exp_sq_gauss {a : ℝ} (ha : a < 1 / 2) :
    Integrable (fun z => exp (a * z ^ 2)) (gaussianReal 0 1) := by
  have hb : (0:ℝ) < (1 - 2 * a) / 2 := by linarith
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero]
  rw [integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
    (ae_of_all _ fun _ => gaussianPDF_lt_top)]
  simp_rw [toReal_gaussianPDF]
  have h := (integrable_exp_neg_mul_sq hb).const_mul (√(2 * π))⁻¹
  refine h.congr (ae_of_all _ fun x => ?_)
  simp only [smul_eq_mul]
  rw [← density_mul_exp_sq a x, smul_eq_mul]

/-- Elementary bound `(1 - 2a)^{-1/2} ≤ exp (2a)` on `[0, 1/4]`. -/
lemma sqrt_inv_one_sub_le {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 1 / 4) :
    √(1 / (1 - 2 * a)) ≤ exp (2 * a) := by
  rw [Real.sqrt_le_iff]
  refine ⟨(exp_pos _).le, ?_⟩
  have h2 : exp (2 * a) ^ 2 = exp (4 * a) := by
    rw [← Real.exp_natCast_mul]; ring_nf
  rw [h2, div_le_iff₀ (by linarith)]
  nlinarith [Real.add_one_le_exp (4 * a)]

/-- The standard Gaussian vector in `ι → ℝ`: independent standard normal coordinates. -/
abbrev gaussPi (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi (fun _ : ι => gaussianReal 0 1)

/-- Exponential of a linear form as a product over coordinates. -/
lemma exp_linear_eq_prod {ι : Type*} [Fintype ι] (v : ι → ℝ) (t : ℝ) (x : ι → ℝ) :
    exp (t * ∑ i, x i * v i) = ∏ i, exp ((t * v i) * x i) := by
  rw [← Real.exp_sum, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Gaussian linearisation: `E exp(t ⟨x, v⟩) = exp(t² |v|² / 2)`. -/
lemma integral_exp_linear {ι : Type*} [Fintype ι] (v : ι → ℝ) (t : ℝ) :
    ∫ x, exp (t * ∑ i, x i * v i) ∂(gaussPi ι) = exp (t ^ 2 / 2 * ∑ i, v i ^ 2) := by
  simp_rw [exp_linear_eq_prod]
  rw [integral_fintype_prod_eq_prod (fun i z => exp ((t * v i) * z))]
  simp_rw [integral_exp_mul_gauss]
  rw [← Real.exp_sum, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

/-- `exp (t ⟨x, v⟩)` is integrable under the standard Gaussian vector. -/
lemma integrable_exp_linear {ι : Type*} [Fintype ι] (v : ι → ℝ) (t : ℝ) :
    Integrable (fun x : ι → ℝ => exp (t * ∑ i, x i * v i)) (gaussPi ι) := by
  simp_rw [exp_linear_eq_prod]
  exact Integrable.fintype_prod (μ := fun _ : ι => gaussianReal 0 1)
    (f := fun i z => exp ((t * v i) * z)) fun i => integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (t * v i)

/-- Product of `exp (a x_i²)` is integrable under the standard Gaussian vector for `a < 1/2`. -/
lemma integrable_exp_quad {ι : Type*} [Fintype ι] {a : ℝ} (ha : a < 1 / 2) :
    Integrable (fun x : ι → ℝ => ∏ i, exp (a * x i ^ 2)) (gaussPi ι) :=
  Integrable.fintype_prod (μ := fun _ : ι => gaussianReal 0 1)
    (f := fun _ z => exp (a * z ^ 2)) fun _ => integrable_exp_sq_gauss ha

/-- Sum over sign vectors `ε ∈ {±1}^κ` of `exp (∑ c_j ε_j)` factorises. -/
lemma sum_signs_exp {κ : Type*} [Fintype κ] [DecidableEq κ] (c : κ → ℝ) :
    ∑ ε ∈ Fintype.piFinset (fun _ : κ => ({-1, 1} : Finset ℝ)), exp (∑ j, c j * ε j)
      = ∏ j, (exp (c j) + exp (-c j)) := by
  simp_rw [Real.exp_sum]
  rw [Finset.sum_prod_piFinset ({-1, 1} : Finset ℝ) (fun j s => exp (c j * s))]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Finset.sum_pair (by norm_num)]
  simp [mul_neg, add_comm]

/-- Average over sign vectors: `∑_ε exp (∑ c_j ε_j) ≤ 2^|κ| exp (∑ c_j² / 2)`. -/
lemma sum_signs_le {κ : Type*} [Fintype κ] [DecidableEq κ] (c : κ → ℝ) :
    ∑ ε ∈ Fintype.piFinset (fun _ : κ => ({-1, 1} : Finset ℝ)), exp (∑ j, c j * ε j)
      ≤ 2 ^ Fintype.card κ * exp (∑ j, c j ^ 2 / 2) := by
  rw [sum_signs_exp]
  have h : ∀ j, exp (c j) + exp (-c j) ≤ 2 * exp (c j ^ 2 / 2) := by
    intro j
    have h1 := Real.cosh_le_exp_half_sq (c j)
    rw [Real.cosh_eq] at h1
    linarith
  calc ∏ j, (exp (c j) + exp (-c j)) ≤ ∏ j, (2 * exp (c j ^ 2 / 2)) :=
        Finset.prod_le_prod₀ (fun j _ => by positivity) fun j _ => h j
    _ = 2 ^ Fintype.card κ * exp (∑ j, c j ^ 2 / 2) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Real.exp_sum]

/-- Operator bound for the transpose: `|Mᵀu|² ≤ A² |u|²` when `|My| ≤ A|y|`. -/
lemma sq_transpose_le {ι κ : Type*} [Fintype ι] [Fintype κ] (M : Matrix ι κ ℝ) {A : ℝ}
    (hM : ∀ y : κ → ℝ, ∑ i, (∑ j, M i j * y j) ^ 2 ≤ A ^ 2 * ∑ j, y j ^ 2)
    (u : ι → ℝ) : ∑ j, (∑ i, M i j * u i) ^ 2 ≤ A ^ 2 * ∑ i, u i ^ 2 := by
  set w : κ → ℝ := fun j => ∑ i, M i j * u i with hw
  set z : ι → ℝ := fun i => ∑ j, M i j * w j with hz
  have key : ∑ j, w j ^ 2 = ∑ i, u i * z i := by
    simp only [hz]
    have : ∀ j, w j ^ 2 = ∑ i, M i j * u i * w j := fun j => by
      simp only [hw]; rw [sq, Finset.sum_mul]
    simp_rw [this]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u z
  have hz2 : ∑ i, z i ^ 2 ≤ A ^ 2 * ∑ j, w j ^ 2 := hM w
  have hW0 : 0 ≤ ∑ j, w j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hU0 : 0 ≤ ∑ i, u i ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have h2 : (∑ j, w j ^ 2) ^ 2 ≤ (∑ i, u i ^ 2) * (A ^ 2 * ∑ j, w j ^ 2) := by
    calc (∑ j, w j ^ 2) ^ 2 = (∑ i, u i * z i) ^ 2 := by rw [key]
      _ ≤ (∑ i, u i ^ 2) * ∑ i, z i ^ 2 := hCS
      _ ≤ (∑ i, u i ^ 2) * (A ^ 2 * ∑ j, w j ^ 2) := mul_le_mul_of_nonneg_left hz2 hU0
  rcases hW0.eq_or_lt with h | h
  · rw [← h]; positivity
  · refine le_of_mul_le_mul_left ?_ h
    nlinarith [h2]


/-- Quadratic form of `M Mᵀ`: `xᵀ M Mᵀ x = ∑_j (∑_i M_ij x_i)²`. -/
lemma quad_mul_transpose {ι κ : Type*} [Fintype ι] [Fintype κ] (M : Matrix ι κ ℝ) (x : ι → ℝ) :
    x ⬝ᵥ ((M * M.transpose) *ᵥ x) = ∑ j, (∑ i, M i j * x i) ^ 2 := by
  simp only [dotProduct, mulVec, Matrix.mul_apply, Matrix.transpose_apply]
  rw [show (∑ j, (∑ i, M i j * x i) ^ 2) = ∑ j, ∑ i, ∑ k, (M i j * x i) * (M k j * x k) from
    Finset.sum_congr rfl fun j _ => by rw [sq, Finset.sum_mul_sum]]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Orthonormality of an orthonormal basis in dot-product form. -/
lemma orth_dot {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) (k l : ι) :
    (b k).ofLp ⬝ᵥ (b l).ofLp = if k = l then 1 else 0 := by
  have h := b.orthonormal
  rw [orthonormal_iff_ite] at h
  rw [← h k l]
  simp [PiLp.inner_apply, dotProduct, mul_comm]

/-- Quadratic form of a symmetric matrix in an eigenbasis. -/
lemma quad_eigen {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Matrix ι ι ℝ) (bb : ι → ι → ℝ)
    (lam : ι → ℝ) (hb : ∀ k l, bb k ⬝ᵥ bb l = if k = l then 1 else 0)
    (hS : ∀ l, S *ᵥ bb l = lam l • bb l) (y : ι → ℝ) :
    (∑ k, y k • bb k) ⬝ᵥ (S *ᵥ (∑ l, y l • bb l)) = ∑ k, lam k * y k ^ 2 := by
  simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, hS, sum_dotProduct, dotProduct_sum,
    smul_dotProduct, dotProduct_smul, hb, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [mul_ite, sq, mul_comm, mul_left_comm, mul_assoc]

/-- Gaussian quadratic form: `E exp(q xᵀ S x) ≤ exp (2 q tr S)` for `S` symmetric with `0 ≤ q λ_k ≤ 1/4`. -/
lemma spectral_integral_le {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Matrix ι ι ℝ)
    (hS : S.IsHermitian) {q : ℝ} (hq0 : ∀ k, 0 ≤ q * hS.eigenvalues k)
    (hq1 : ∀ k, q * hS.eigenvalues k ≤ 1 / 4) :
    ∫ x, exp (q * (x ⬝ᵥ (S *ᵥ x))) ∂(gaussPi ι) ≤ exp (2 * q * ∑ k, hS.eigenvalues k) := by
  let b := hS.eigenvectorBasis
  let T : (ι → ℝ) → EuclideanSpace ℝ ι := fun y => ∑ i, y i • b i
  let G : EuclideanSpace ℝ ι → ℝ := fun v => exp (q * (v.ofLp ⬝ᵥ (S *ᵥ v.ofLp)))
  have hT : Continuous T := by fun_prop
  have hG : Continuous G := by fun_prop
  have hmap : (gaussPi ι).map T = (gaussPi ι).map (WithLp.toLp 2) := by
    have h1 := stdGaussian_eq_map_pi_orthonormalBasis (E := EuclideanSpace ℝ ι) b
    have h2 := map_pi_eq_stdGaussian (ι := ι)
    exact h1.symm.trans h2.symm
  have h1 : ∫ y, G (T y) ∂(gaussPi ι) = ∫ x, G (WithLp.toLp 2 x) ∂(gaussPi ι) := by
    rw [← integral_map (hT.measurable.aemeasurable) hG.aestronglyMeasurable,
      ← integral_map (by fun_prop : Continuous (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι)).measurable.aemeasurable hG.aestronglyMeasurable, hmap]
  have hbb : ∀ k l, (b k).ofLp ⬝ᵥ (b l).ofLp = if k = l then 1 else 0 := fun k l => orth_dot b k l
  have hSb : ∀ l, S *ᵥ (b l).ofLp = hS.eigenvalues l • (b l).ofLp := fun l => hS.mulVec_eigenvectorBasis l
  have hTy : ∀ y, G (T y) = exp (q * ∑ k, hS.eigenvalues k * y k ^ 2) := by
    intro y
    have h := quad_eigen S (fun k => (b k).ofLp) hS.eigenvalues hbb hSb y
    beta_reduce at h
    simp only [G, T, WithLp.ofLp_sum, WithLp.ofLp_smul]
    rw [h]
  have h2 : ∫ y, exp (q * ∑ k, hS.eigenvalues k * y k ^ 2) ∂(gaussPi ι)
      ≤ exp (2 * q * ∑ k, hS.eigenvalues k) := by
    have hp : ∀ y : ι → ℝ, exp (q * ∑ k, hS.eigenvalues k * y k ^ 2)
        = ∏ k, exp ((q * hS.eigenvalues k) * y k ^ 2) := by
      intro y
      rw [← Real.exp_sum, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun k _ => by ring
    simp_rw [hp]
    rw [integral_fintype_prod_eq_prod (fun k z => exp ((q * hS.eigenvalues k) * z ^ 2))]
    have hv : ∀ k, ∫ z, exp ((q * hS.eigenvalues k) * z ^ 2) ∂(gaussianReal 0 1)
        = √(1 / (1 - 2 * (q * hS.eigenvalues k))) := fun k =>
      integral_exp_sq_gauss (by linarith [hq1 k])
    simp_rw [hv]
    calc ∏ k, √(1 / (1 - 2 * (q * hS.eigenvalues k)))
        ≤ ∏ k, exp (2 * (q * hS.eigenvalues k)) :=
          Finset.prod_le_prod₀ (fun k _ => Real.sqrt_nonneg _)
            fun k _ => sqrt_inv_one_sub_le (hq0 k) (hq1 k)
      _ = exp (2 * q * ∑ k, hS.eigenvalues k) := by
          rw [← Real.exp_sum, Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun k _ => by ring
  calc ∫ x, exp (q * (x ⬝ᵥ (S *ᵥ x))) ∂(gaussPi ι)
      = ∫ x, G (WithLp.toLp 2 x) ∂(gaussPi ι) := rfl
    _ = ∫ y, G (T y) ∂(gaussPi ι) := h1.symm
    _ = ∫ y, exp (q * ∑ k, hS.eigenvalues k * y k ^ 2) ∂(gaussPi ι) := by
          simp_rw [hTy]
    _ ≤ _ := h2


/-- Sign comparison: for `M` with `‖M‖ ≤ A` and `0 ≤ q ≤ 1/(4A²)`, the Rademacher average of
`exp (q |M ε|²)` is at most `exp (2 q ∑ M_ij²)`. -/
theorem sign_comparison {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (M : Matrix ι κ ℝ) {A : ℝ} (hA : 0 < A)
    (hM : ∀ y : κ → ℝ, ∑ i, (∑ j, M i j * y j) ^ 2 ≤ A ^ 2 * ∑ j, y j ^ 2)
    {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1 / (4 * A ^ 2)) :
    (1 / 2 ^ Fintype.card κ) * ∑ ε ∈ Fintype.piFinset (fun _ : κ => ({-1, 1} : Finset ℝ)),
        exp (q * ∑ i, (∑ j, M i j * ε j) ^ 2)
      ≤ exp (2 * q * ∑ i, ∑ j, (M i j) ^ 2) := by
  have hSherm : (M * M.transpose).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    simp [Matrix.transpose_mul]
  have hqA : q * A ^ 2 ≤ 1 / 4 := by
    rw [le_div_iff₀ (by positivity)] at hq
    nlinarith
  have e1 : ∀ k, (hSherm.eigenvectorBasis k).ofLp ⬝ᵥ
      ((M * M.transpose) *ᵥ (hSherm.eigenvectorBasis k).ofLp) = hSherm.eigenvalues k := by
    intro k
    rw [hSherm.mulVec_eigenvectorBasis k, dotProduct_smul, orth_dot _ k k]
    simp
  have hlam_eq : ∀ k, hSherm.eigenvalues k
      = ∑ j, (∑ i, M i j * (hSherm.eigenvectorBasis k).ofLp i) ^ 2 := by
    intro k
    rw [← e1 k, quad_mul_transpose]
  have hlam_nn : ∀ k, 0 ≤ hSherm.eigenvalues k := fun k => by
    rw [hlam_eq k]; exact Finset.sum_nonneg fun j _ => sq_nonneg _
  have hlam_le : ∀ k, hSherm.eigenvalues k ≤ A ^ 2 := by
    intro k
    rw [hlam_eq k]
    have h := sq_transpose_le M hM (hSherm.eigenvectorBasis k).ofLp
    have hn : ∑ i, (hSherm.eigenvectorBasis k).ofLp i ^ 2 = 1 := by
      have := orth_dot hSherm.eigenvectorBasis k k
      simpa [dotProduct, sq] using this
    rw [hn, mul_one] at h
    exact h
  have hq0' : ∀ k, 0 ≤ q * hSherm.eigenvalues k := fun k => mul_nonneg hq0 (hlam_nn k)
  have hq1' : ∀ k, q * hSherm.eigenvalues k ≤ 1 / 4 := fun k =>
    le_trans (mul_le_mul_of_nonneg_left (hlam_le k) hq0) hqA
  have htr : ∑ k, hSherm.eigenvalues k = ∑ i, ∑ j, M i j * M i j := by
    have h := hSherm.trace_eq_sum_eigenvalues
    simp [Matrix.trace, Matrix.mul_apply] at h
    rw [← h]
  set t := √(2 * q) with ht_def
  have ht2 : t ^ 2 = 2 * q := Real.sq_sqrt (by positivity)
  have hF : ∀ ε : κ → ℝ, exp (q * ∑ i, (∑ j, M i j * ε j) ^ 2)
      = ∫ x, exp (t * ∑ i, x i * (∑ j, M i j * ε j)) ∂(gaussPi ι) := by
    intro ε
    rw [integral_exp_linear, ht2]
    congr 1
    ring
  have hrw : ∀ (ε : κ → ℝ) (x : ι → ℝ), t * ∑ i, x i * (∑ j, M i j * ε j)
      = ∑ j, (t * ∑ i, x i * M i j) * ε j := by
    intro ε x
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  have hsum_comm : ∀ (x : ι → ℝ) (j : κ), ∑ i, x i * M i j = ∑ i, M i j * x i :=
    fun x j => Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hc : ∀ x : ι → ℝ, ∑ j, (t * ∑ i, x i * M i j) ^ 2 / 2
      = q * ∑ j, (∑ i, M i j * x i) ^ 2 := by
    intro x
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hsum_comm x j, mul_pow, ht2]
    ring
  have hLHS : (1 / 2 ^ Fintype.card κ) * ∑ ε ∈ Fintype.piFinset (fun _ : κ => ({-1, 1} : Finset ℝ)),
        exp (q * ∑ i, (∑ j, M i j * ε j) ^ 2)
      = ∫ x, (1 / 2 ^ Fintype.card κ) * ∑ ε ∈ Fintype.piFinset (fun _ : κ => ({-1, 1} : Finset ℝ)),
          exp (t * ∑ i, x i * (∑ j, M i j * ε j)) ∂(gaussPi ι) := by
    simp_rw [hF]
    rw [integral_const_mul, integral_finsetSum _ (fun ε _ => integrable_exp_linear _ _)]
  have hint_L : Integrable (fun x : ι → ℝ => (1 / 2 ^ Fintype.card κ) *
      ∑ ε ∈ Fintype.piFinset (fun _ : κ => ({-1, 1} : Finset ℝ)),
          exp (t * ∑ i, x i * (∑ j, M i j * ε j))) (gaussPi ι) :=
    (integrable_finsetSum _ fun ε _ => integrable_exp_linear _ _).const_mul _
  have hbound_quad : ∀ x : ι → ℝ, q * ∑ j, (∑ i, M i j * x i) ^ 2 ≤ ∑ i, (q * A ^ 2) * x i ^ 2 := by
    intro x
    calc q * ∑ j, (∑ i, M i j * x i) ^ 2 ≤ q * (A ^ 2 * ∑ i, x i ^ 2) :=
          mul_le_mul_of_nonneg_left (sq_transpose_le M hM x) hq0
      _ = ∑ i, (q * A ^ 2) * x i ^ 2 := by rw [← Finset.mul_sum]; ring
  have hint_R : Integrable (fun x : ι → ℝ => exp (q * ∑ j, (∑ i, M i j * x i) ^ 2)) (gaussPi ι) := by
    refine Integrable.mono' (integrable_exp_quad (ι := ι) (a := q * A ^ 2) (by linarith))
      (by fun_prop : Continuous (fun x : ι → ℝ => exp (q * ∑ j, (∑ i, M i j * x i) ^ 2))).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (exp_pos _).le, ← Real.exp_sum]
    exact Real.exp_le_exp.mpr (hbound_quad x)
  have hpt : ∀ x : ι → ℝ, (1 / 2 ^ Fintype.card κ) *
      ∑ ε ∈ Fintype.piFinset (fun _ : κ => ({-1, 1} : Finset ℝ)),
          exp (t * ∑ i, x i * (∑ j, M i j * ε j))
        ≤ exp (q * ∑ j, (∑ i, M i j * x i) ^ 2) := by
    intro x
    have h1 : ∀ ε ∈ Fintype.piFinset (fun _ : κ => ({-1, 1} : Finset ℝ)),
        exp (t * ∑ i, x i * (∑ j, M i j * ε j)) = exp (∑ j, (t * ∑ i, x i * M i j) * ε j) := by
      intro ε _
      rw [hrw]
    rw [Finset.sum_congr rfl h1]
    have h2 := sum_signs_le (fun j => t * ∑ i, x i * M i j)
    have hpos : (0 : ℝ) < 1 / 2 ^ Fintype.card κ := by positivity
    calc (1 / 2 ^ Fintype.card κ) * ∑ ε ∈ Fintype.piFinset (fun _ : κ => ({-1, 1} : Finset ℝ)),
          exp (∑ j, (t * ∑ i, x i * M i j) * ε j)
        ≤ (1 / 2 ^ Fintype.card κ) * (2 ^ Fintype.card κ * exp (∑ j, (t * ∑ i, x i * M i j) ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_left h2 hpos.le
      _ = exp (∑ j, (t * ∑ i, x i * M i j) ^ 2 / 2) := by
          field_simp
      _ = exp (q * ∑ j, (∑ i, M i j * x i) ^ 2) := by rw [hc x]
  have hmain : ∫ x, (1 / 2 ^ Fintype.card κ) * ∑ ε ∈ Fintype.piFinset (fun _ : κ => ({-1, 1} : Finset ℝ)),
          exp (t * ∑ i, x i * (∑ j, M i j * ε j)) ∂(gaussPi ι)
      ≤ ∫ x, exp (q * ∑ j, (∑ i, M i j * x i) ^ 2) ∂(gaussPi ι) :=
    integral_mono hint_L hint_R hpt
  have hquad : (fun x : ι → ℝ => exp (q * ∑ j, (∑ i, M i j * x i) ^ 2))
      = fun x => exp (q * (x ⬝ᵥ ((M * M.transpose) *ᵥ x))) := by
    funext x; rw [quad_mul_transpose]
  have hspec := spectral_integral_le (M * M.transpose) hSherm hq0' hq1'
  rw [hLHS]
  calc _ ≤ _ := hmain
    _ = ∫ x, exp (q * (x ⬝ᵥ ((M * M.transpose) *ᵥ x))) ∂(gaussPi ι) := by rw [hquad]
    _ ≤ exp (2 * q * ∑ k, hSherm.eigenvalues k) := hspec
    _ = exp (2 * q * ∑ i, ∑ j, (M i j) ^ 2) := by
        rw [htr]
        simp only [sq]


/-- Schur's test: if all row and column sums of `|M i j|` are at most `A`, then `‖M‖ ≤ A`. -/
theorem schur_test {ι κ : Type*} [Fintype ι] [Fintype κ] (M : Matrix ι κ ℝ) {A : ℝ}
    (hrow : ∀ i, ∑ j, |M i j| ≤ A) (hcol : ∀ j, ∑ i, |M i j| ≤ A) (hA : 0 ≤ A) :
    ∀ y : κ → ℝ, ∑ i, (∑ j, M i j * y j) ^ 2 ≤ A ^ 2 * ∑ j, y j ^ 2 := by
  intro y
  have hrow_term : ∀ i, (∑ j, M i j * y j) ^ 2 ≤ A * ∑ j, |M i j| * y j ^ 2 := by
    intro i
    have hcs : (∑ j, |M i j| * |y j|) ^ 2 ≤ (∑ j, |M i j|) * ∑ j, |M i j| * y j ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => √|M i j|)
        (fun j => √|M i j| * |y j|)
      have e1 : ∀ j, √|M i j| * (√|M i j| * |y j|) = |M i j| * |y j| := fun j => by
        rw [← mul_assoc, Real.mul_self_sqrt (abs_nonneg _)]
      have e2 : ∀ j, √|M i j| ^ 2 = |M i j| := fun j => Real.sq_sqrt (abs_nonneg _)
      have e3 : ∀ j, (√|M i j| * |y j|) ^ 2 = |M i j| * y j ^ 2 := fun j => by
        rw [mul_pow, Real.sq_sqrt (abs_nonneg _), sq_abs]
      simp only [e1, e2, e3] at h
      exact h
    have h1 : |∑ j, M i j * y j| ≤ ∑ j, |M i j| * |y j| := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul]
    have habs : (∑ j, M i j * y j) ^ 2 ≤ (∑ j, |M i j| * |y j|) ^ 2 :=
      calc (∑ j, M i j * y j) ^ 2 = |∑ j, M i j * y j| ^ 2 := (sq_abs _).symm
        _ ≤ (∑ j, |M i j| * |y j|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hS : 0 ≤ ∑ j, |M i j| * y j ^ 2 := Finset.sum_nonneg fun j _ => by positivity
    calc (∑ j, M i j * y j) ^ 2 ≤ (∑ j, |M i j| * |y j|) ^ 2 := habs
      _ ≤ (∑ j, |M i j|) * ∑ j, |M i j| * y j ^ 2 := hcs
      _ ≤ A * ∑ j, |M i j| * y j ^ 2 :=
          mul_le_mul_of_nonneg_right (hrow i) hS
  calc ∑ i, (∑ j, M i j * y j) ^ 2 ≤ ∑ i, A * ∑ j, |M i j| * y j ^ 2 :=
        Finset.sum_le_sum fun i _ => hrow_term i
    _ = A * ∑ j, (∑ i, |M i j|) * y j ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Finset.sum_mul]
    _ ≤ A * ∑ j, A * y j ^ 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) hA
        exact mul_le_mul_of_nonneg_right (hcol j) (sq_nonneg _)
    _ = A ^ 2 * ∑ j, y j ^ 2 := by rw [← Finset.mul_sum]; ring

end

end VPFPChaos

