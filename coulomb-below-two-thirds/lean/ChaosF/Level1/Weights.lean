module

public import ChaosF.Level1.Proofs.TreeRowProbability
public import ChaosF.Level1.Proofs.ShellDerivative
public import ChaosF.MathlibImports
public import RepulsiveChaos.Blocks.Impulse
public import RepulsiveChaos.Infra.Product
public import RepulsiveChaos.Step.Exterior.Cover
public import RepulsiveChaos.Step.Exterior.Bernstein
public import RepulsiveChaos.Infra.Convex.DeterminantIntegrability
public import RepulsiveChaos.Blocks.MixedBounds

@[expose] public section

/-!
# Part F, Level1: 1.7-1.9: `sg:error` weighted norm, tree rows, staged restoration

Statements and docstrings VERBATIM from `harness/blueprint/lean/Level1.lean` (library split by topic).
Every theorem of this file is proved, with no `sorry` in the library: the proofs are in
this file or reduce to lemmas of the modules imported above.  6 theorems.
-/

open MeasureTheory ProbabilityTheory Set Metric
open scoped ENNReal

namespace PartF.Level1

open RepulsiveChaos

universe u v

/-! ## 1.7  F106(b): `sg:error` in the weighted norm (L8497-8890) -/

/-- **1.7a `heavy_entry_bound`** (Step 0 of the proof of record: the exclusion "`h²B ≤ γ₀`", which REPLACES the false bound `h² B_* ≪ 1` of `new:prop` once the cut-off is `r`).  If a visit at dyadic scale `y ≥ r` and
relative-speed scale `u` survives the exclusion (`y u ≥ Z₀`) and `Z₀ = q h/(r γ₀)` then its contribution `q h/(y² u)` to `h² B_il` is `≤ γ₀`.
Route: `y² u = y · (y u) ≥ r Z₀`, so `q h/(y² u) ≤ q h/(r Z₀) = γ₀`.  8 lines.
Edges: `u > 0` is forced by `y u ≥ Z₀ > 0` and `y > 0`; `q, h ≥ 0`; `γ₀ > 0`; `r > 0`.  Compare the paper: `b_e = q/(v w) ≤ q/Z₀ = γ₀ r/h` is the same inequality with `y = v`.  **proved** -/
theorem heavy_entry_bound {q h r y u Z₀ γ₀ : ℝ} (hq : 0 ≤ q) (hh : 0 ≤ h) (hr : 0 < r) (hry : r ≤ y) (hZ : 0 < Z₀)
    (hyu : Z₀ ≤ y * u) (hγ : 0 < γ₀) (hZ₀ : Z₀ = q * h / (r * γ₀)) : q * h / (y ^ 2 * u) ≤ γ₀ := by
  have hy : 0 < y := lt_of_lt_of_le hr hry
  have hu : 0 < u := by
    by_contra hneg
    have hneg := not_lt.mp hneg
    have : y * u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hy.le hneg
    linarith
  have h1 : r * Z₀ ≤ y ^ 2 * u := by
    calc r * Z₀ ≤ y * (y * u) := mul_le_mul hry hyu hZ.le hy.le
      _ = y ^ 2 * u := by ring
  have h2 : 0 < r * Z₀ := by positivity
  have h3 : q * h / (y ^ 2 * u) ≤ q * h / (r * Z₀) :=
    div_le_div_of_nonneg_left (mul_nonneg hq hh) h2 h1
  have hqh : q * h ≠ 0 := by
    intro h0; rw [h0] at hZ₀; simp at hZ₀; linarith
  have h4 : q * h / (r * Z₀) = γ₀ := by
    rw [hZ₀]; field_simp; exact div_self hqh
  linarith

/-- **1.7b `schur_test`** (Step 2 (i): "Schur test with `min(1,B)` row/column bounds"): a nonnegative matrix `A` with row sums `≤ r` and column sums `≤ c`
satisfies `|Σ_{ij} A_ij x_i y_j| ≤ √(r c) ‖x‖₂ ‖y‖₂`.
Route: `A_ij |x_i y_j| ≤ A_ij (λ x_i² + y_j²/λ)/2` with `λ = √(c/r)`; if `r = 0` or `c = 0` then `A = 0`.  About 30 lines.
Edges: `r = 0` forces `A = 0` (nonneg entries, row sums `≤ 0`); `ι = ∅`; `x` or `y` zero.  INSTANCE: the matrix `h² min(1,B_ml)` against the testing vectors `Θ W^z`, `‖T‖₂ ≤ C_L h² √h`.  **proved** (auditor 2; Cauchy-Schwarz on `ι × κ` with weights `√A`). -/
theorem schur_test {ι κ : Type*} [Fintype ι] [Fintype κ] (A : ι → κ → ℝ) (hA : ∀ i j, 0 ≤ A i j) {r c : ℝ}
    (hr : ∀ i, ∑ j, A i j ≤ r) (hc : ∀ j, ∑ i, A i j ≤ c) (x : ι → ℝ) (y : κ → ℝ) :
    |∑ i, ∑ j, A i j * x i * y j| ≤ Real.sqrt (r * c) * Real.sqrt (∑ i, x i ^ 2) * Real.sqrt (∑ j, y j ^ 2) := by
  have h1 : |∑ i, ∑ j, A i j * x i * y j| ≤ ∑ i, ∑ j, A i j * |x i| * |y j| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul, abs_mul, abs_of_nonneg (hA i j)]
  have hcs : (∑ i, ∑ j, A i j * |x i| * |y j|) ^ 2 ≤
      (∑ i, ∑ j, A i j * x i ^ 2) * (∑ i, ∑ j, A i j * y j ^ 2) := by
    have := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ι × κ))
      (fun p => Real.sqrt (A p.1 p.2) * |x p.1|) (fun p => Real.sqrt (A p.1 p.2) * |y p.2|)
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type] at this
    have e1 : ∀ i j, Real.sqrt (A i j) * |x i| * (Real.sqrt (A i j) * |y j|) = A i j * |x i| * |y j| := by
      intro i j
      have := Real.mul_self_sqrt (hA i j)
      calc _ = (Real.sqrt (A i j) * Real.sqrt (A i j)) * |x i| * |y j| := by ring
        _ = _ := by rw [this]
    have e2 : ∀ i j, (Real.sqrt (A i j) * |x i|) ^ 2 = A i j * x i ^ 2 := by
      intro i j; rw [mul_pow, Real.sq_sqrt (hA i j), sq_abs]
    have e3 : ∀ i j, (Real.sqrt (A i j) * |y j|) ^ 2 = A i j * y j ^ 2 := by
      intro i j; rw [mul_pow, Real.sq_sqrt (hA i j), sq_abs]
    simpa only [e1, e2, e3] using this
  have hX : ∑ i, ∑ j, A i j * x i ^ 2 ≤ r * ∑ i, x i ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hr i) (sq_nonneg _)
  have hY : ∑ i, ∑ j, A i j * y j ^ 2 ≤ c * ∑ j, y j ^ 2 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hc j) (sq_nonneg _)
  have hY0 : 0 ≤ ∑ i, ∑ j, A i j * y j ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (hA i j) (sq_nonneg _)
  have hSx : 0 ≤ ∑ i, x i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (x i)
  have hSy : 0 ≤ ∑ j, y j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg (y j)
  have hr0 : Nonempty ι → 0 ≤ r := fun ⟨i⟩ => (Finset.sum_nonneg fun j _ => hA i j).trans (hr i)
  have hc0 : Nonempty κ → 0 ≤ c := fun ⟨j⟩ => (Finset.sum_nonneg fun i _ => hA i j).trans (hc j)
  have hprod : (∑ i, ∑ j, A i j * |x i| * |y j|) ^ 2 ≤ (r * c) * (∑ i, x i ^ 2) * (∑ j, y j ^ 2) := by
    calc _ ≤ _ := hcs
      _ ≤ (r * ∑ i, x i ^ 2) * (c * ∑ j, y j ^ 2) := mul_le_mul hX hY hY0 ?_
      _ = _ := by ring
    rcases isEmpty_or_nonempty ι with h | h
    · simp
    · exact mul_nonneg (hr0 h) hSx
  have hrc : 0 ≤ r * c ∨ ∑ i, ∑ j, A i j * |x i| * |y j| = 0 := by
    rcases isEmpty_or_nonempty ι with h | h
    · right; simp
    rcases isEmpty_or_nonempty κ with h' | h'
    · right; simp
    left; exact mul_nonneg (hr0 h) (hc0 h')
  refine h1.trans ?_
  rcases hrc with hrc | hz
  · rw [← Real.sqrt_mul hrc, ← Real.sqrt_mul (mul_nonneg hrc hSx)]
    exact Real.le_sqrt_of_sq_le hprod
  · rw [hz]; positivity

/-- **1.7c `price_engine_bound`** (the "engine" sentence of the proof of record: every price is `τ Σ W Θ (…) ≤_L m + p J`): from the output `Σ ≤ 2 e m + 2 n d J` of `grid_tuple_count` with `n = ⌈a p⌉ ≤ (a+1) p`
(`p ≥ 1`, `a ≥ 0`): `Σ ≤ (2e + 2(a+1)d)(m + p J)`.  Route: `2 e m ≤ C m`, `2 n d J ≤ 2 (a+1) p d J`.  5 lines.
Edges: `p ≥ 1` needed for `⌈a p⌉ ≤ (a+1) p`; `a = 0` gives `n = 0`, excluded by `n ≥ 1` in `grid_tuple_count`, so `n ≤ (a+1) p` is a hypothesis.  **proved** -/
theorem price_engine_bound {m J p a d S : ℝ} {n : ℕ} (hm : 0 ≤ m) (hJ : 0 ≤ J) (hp : 1 ≤ p) (ha : 0 ≤ a)
    (hd : 0 ≤ d) (hn : (n : ℝ) ≤ (a + 1) * p) (hS : S ≤ 2 * Real.exp 1 * m + 2 * n * d * J) :
    S ≤ (2 * Real.exp 1 + 2 * (a + 1) * d) * (m + p * J) := by
  have he : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
  have h1 : 2 * (n : ℝ) * d * J ≤ 2 * ((a + 1) * p) * d * J := by
    have : (n : ℝ) * (d * J) ≤ ((a + 1) * p) * (d * J) := mul_le_mul_of_nonneg_right hn (mul_nonneg hd hJ)
    nlinarith
  have hp0 : 0 ≤ p := le_trans zero_le_one hp
  have e1 : (2 * Real.exp 1 + 2 * (a + 1) * d) * (m + p * J) =
      2 * Real.exp 1 * m + 2 * ((a + 1) * p) * d * J + (2 * Real.exp 1 * (p * J) + 2 * (a + 1) * d * m) := by ring
  have e2 : 0 ≤ 2 * Real.exp 1 * (p * J) + 2 * (a + 1) * d * m := by positivity
  linarith

/-! ## 1.8  F109: `sg:impulseweight`, the four tree rows (L9188-9460) -/

/-- **1.8 `tree_row_probability`** (`sg:impulseweight`, the claim `Σ_{tuples} π_s |Ĵ_s|^m ≤_L W A₀^m`).  ABSTRACTED: a tree shape with `m+1` vertices (root `0`, parent of `u.succ` is `parent u` of smaller index) placed on **distinct** labels `a : Fin (m+1) ↪ Fin N` (the paper's
hypothesis "distinct vertices in the displayed trees", L9211, used L9527); the factor of the edge `(parent u, u.succ)` is a nonnegative function `θ u` of the marks of its two endpoints; this absorbs the row weights `Θ_ik`, `W^z_ij`, `H_ik`, and
the placement of the impulse at a vertex `s` (the factor `|Ĵ_s|^m` is an edge factor of an edge at `s`: the hatted impulse projected on `B(0,T₀)` is a function of the marks of its source and of the vertex it hits).
If every edge has one-edge mean `∫ θ_u(z,·) dμ ≤ ϑ_u` for every `z` (this is the paper's list of "mean of one leaf given the others": `E_k Θ_ik`, `N E_l min(1,B_il)`, two-time densities…), then with probability `≥ 1 - e^{-n}`,
simultaneously for all weights `w ∈ [0,1]` (the retained candidates) and all incidence bounds `J` (`≤_L 1`):
`Σ_{a injective} w_a ∏_u θ_u(Z_{a(parent u)}, Z_{a(u.succ)}) ≤ 2e N^{m+1} ∏_u ϑ_u + 2 n (m+1) J`.
Route: `tree_mean_bound` (1.6b) for the mean, `Σ_a` over `≤ N^{m+1}` injective tuples, Part D `disjoint_tuple_test` (hypothesis (H): the factor depends on the marks of `support a = range a` only).  About 80 lines.
INSTANCE (Level 2): for the four rows the edge means are the exponent products listed in `enum_f109_f110.py` (14 shapes in 7 classes) and the comparison `N^{m+1}∏ϑ ≲_L W A₀^m` is a certificate row (`F109F110`).
Edges: `m = 0` (one vertex, empty product, the bound `2eN + 2nJ` holds since the sum is `≤ N`); `N < m+1` (no injective tuple, sum `0`); coincidences of labels are NOT covered (triangle `H_ik H_jk H_ij` is false in general: the paper's remark); `n ≥ 1`;
`ϑ_u = ∞` is excluded: `ϑ` is real, and `hint` gives integrability.  Non-vacuous: `m = 1`, `θ = 1`, `ϑ = 1`. [R] -/
theorem tree_row_probability {α : Type u} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] {N m n : ℕ}
    (hn : 1 ≤ n) (parent : Fin m → Fin (m + 1)) (hparent : ∀ u : Fin m, (parent u).val < u.val + 1)
    (θ : Fin m → α → α → ℝ) (hθ0 : ∀ u z z', 0 ≤ θ u z z') (hθ : ∀ u, Measurable (Function.uncurry (θ u)))
    (ϑ : Fin m → ℝ) (hint : ∀ u z, Integrable (θ u z) μ) (hmean : ∀ u z, ∫ z', θ u z z' ∂μ ≤ ϑ u) :
    ∃ G : Set (Fin N → α), MeasurableSet G ∧
      (Measure.pi fun _ : Fin N => μ) Gᶜ ≤ ENNReal.ofReal (Real.exp (-(n : ℝ))) ∧
      ∀ Z ∈ G, ∀ (w : {a : Fin (m + 1) → Fin N // Function.Injective a} → ℝ), (∀ a, 0 ≤ w a ∧ w a ≤ 1) →
        ∀ J : ℝ, 0 ≤ J →
          (∀ i : Fin N, ∑ a with i ∈ Finset.univ.image a.1,
            w a * ∏ u : Fin m, θ u (Z (a.1 (parent u))) (Z (a.1 u.succ)) ≤ J) →
          ∑ a, w a * ∏ u : Fin m, θ u (Z (a.1 (parent u))) (Z (a.1 u.succ)) ≤
            2 * Real.exp 1 * ((N : ℝ) ^ (m + 1) * ∏ u, ϑ u) + 2 * n * (m + 1) * J :=
  ChaosF.Proofs.tree_row_probability_proof μ hn parent hparent θ hθ0 hθ ϑ hint hmean

/-! ## 1.9  F110: staged restoration of positions (L9420-9590) -/

/-- **1.9a `shell_derivative_majorant`** (K1, "majorant", L9430-9460): the derivative `DD_z` of a dyadic force piece has a translation majorant with a `min(1, l/z)` gain.
Fix `σ ∈ (0,1)`.  There is `C = C(σ)` such that for `C₀ ≥ 0`, `0 < ε ≤ z`, `l ≥ 0` and every `D : ℝ³ → ℝ³` supported in `B(0,2z)`, of class `C²` off `0` (and `C²` everywhere if `z ≠ ε`) with
`‖DD x‖ ≤ C₀ z⁻³ (1 + 1_{z=ε}(z/‖x‖)^σ)`, `‖D²D x‖ ≤ C₀ z⁻⁴ (1 + 1_{z=ε}(z/‖x‖)^{σ+1})`
there is a measurable `G ≥ 0` with `‖DD x - DD y‖ ≤ min(1, l/z) (G x + G y)` whenever `‖x - y‖ ≤ l`, and `∫ G ≤ C C₀` (uniformly in `z`, `ε`, `l`).  (The paper's `G_z = z⁻³ 1_{|x|≤Cz}(1 + (z/|x|)^{σ_*+1})`.)
Route: as 1.1a one derivative higher: `l ≥ z` (triangle inequality, `G ≥ |DD|`), `l < z`: mean value of `DD` on segments avoiding `0`, and for `|x| < 2l` the direct bound with
`(l/z)(z/|x|)^{σ+1} ≥ (z/|x|)^σ` (as `|x| ≲ l`); `∫ G ≤ C C₀` since `σ + 1 < 3`.  About 180 lines.
Edges: `l = 0` (`G = 0`); `z = ε` core only has the singular term; for `z > ε` the piece is smooth (`ContDiff ℝ 2`); `‖·‖` on `fderiv` is the operator norm.  `σ + 1 < 3` is the only condition on `σ`.  [R] (same difficulty as 1.1a). -/
theorem shell_derivative_majorant (σ : ℝ) (hσ : 0 < σ ∧ σ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (C₀ ε z l : ℝ), 0 ≤ C₀ → 0 < ε → ε ≤ z → 0 ≤ l →
      ∀ D : Pos → Pos, (∀ x, 2 * z < ‖x‖ → D x = 0) → ContDiffOn ℝ 2 D {x | x ≠ 0} →
      (z ≠ ε → ContDiff ℝ 2 D) →
      (∀ x, x ≠ 0 → ‖fderiv ℝ D x‖ ≤ C₀ * z ^ (-(3 : ℝ)) * (1 + (if z = ε then (z / ‖x‖) ^ σ else 0))) →
      (∀ x, x ≠ 0 → ‖iteratedFDeriv ℝ 2 D x‖ ≤
          C₀ * z ^ (-(4 : ℝ)) * (1 + (if z = ε then (z / ‖x‖) ^ (σ + 1) else 0))) →
      ∃ G : Pos → ℝ, Measurable G ∧ (∀ x, 0 ≤ G x) ∧
        (∀ x y, ‖x - y‖ ≤ l → ‖fderiv ℝ D x - fderiv ℝ D y‖ ≤ min 1 (l / z) * (G x + G y)) ∧
        ∫⁻ x, ENNReal.ofReal (G x) ≤ ENNReal.ofReal (C * C₀) :=
  ChaosF.Proofs.shell_derivative_majorant_proof σ hσ

/-- **1.9b `majorant_split`** (K1, last sentence): `l = C R B_C`, `0 ≤ D_C ≤ D₀`, `z ≥ ε > 0`: `D₀ min(1, l/z) ≤ D_C + (D₀ - D_C) l/ε`, i.e. the part of the force coming from the other pairs of the class costs `R B_C/ε` only.
Route: `D₀ min(1,l/z) = D_C min(...) + (D₀-D_C) min(...)`, `min(1,l/z) ≤ 1` and `≤ l/z ≤ l/ε`.  5 lines.  Edges: `l ≥ 0`; `z ≥ ε` is needed (for `z < ε` the second bound is false); `D_C ≤ D₀`.  **proved** -/
theorem majorant_split {D₀ D_C l z ε : ℝ} (hC : 0 ≤ D_C) (hCD : D_C ≤ D₀) (hl : 0 ≤ l) (hε : 0 < ε) (hz : ε ≤ z) :
    D₀ * min 1 (l / z) ≤ D_C + (D₀ - D_C) * (l / ε) := by
  have hz0 : 0 < z := lt_of_lt_of_le hε hz
  have h1 : min 1 (l / z) ≤ 1 := min_le_left _ _
  have h2 : min 1 (l / z) ≤ l / ε := by
    calc min 1 (l / z) ≤ l / z := min_le_right _ _
      _ ≤ l / ε := by gcongr
  have h3 : 0 ≤ min 1 (l / z) := le_min zero_le_one (div_nonneg hl hz0.le)
  have h4 : D_C * min 1 (l / z) ≤ D_C := by nlinarith
  have h5 : (D₀ - D_C) * min 1 (l / z) ≤ (D₀ - D_C) * (l / ε) :=
    mul_le_mul_of_nonneg_left h2 (by linarith)
  nlinarith

end PartF.Level1
