import Mathlib
import ThermalChaos.Infra.OneSided

/-!
# Blueprint statements for the 11 open theorems of `Infra/OneSided.lean` (Gate E2a)

Statements only (`sorry`).  Routes, sizes and truth checks: `harness/blueprint/E-PROOFS.md`, section 3.
Nothing in Parts A, C, D proves entropy tensorisation, Herbst or the one-sided exponential bound; only generic tools
(Part A `Infra/Probability/Superadditivity.lean` `klDiv_marginal_*` and `Pinsker.lean`, Part C `Infra/Entropy/Gibbs.lean` `gibbs_le`)
exist and they are NOT used here.  Mathlib tools confirmed by `#check` (this task): `measurePreserving_piFinSuccAbove`,
`ENNReal.lintegral_mul_le_Lp_mul_Lq`, `hasDerivAt_integral_of_dominated_loc_of_deriv_le`, `convexOn_univ_norm`,
`ConvexOn.comp_affineMap`, `Real.convexOn_mul_log`, `ConvexOn.map_integral_le`, `Real.add_one_le_exp`, `Real.one_sub_le_exp_neg`,
`lintegral_lintegral_swap`, `Measurable.lintegral_prod_right`.
All statements hold for every probability space `(α, ν)`, for `N ≥ 1` (`q N = 1/N`), `n ≤ N` including `n = 0`
(`Measure.pi` over `Fin 0` is the Dirac mass: all sums empty, `Bkernel = 0`, `remainder = 0`, event `= univ`), and `lam` of either sign.
`[R]` = risky / at the 150-line limit.
-/

namespace ThermalChaos.OneSidedProofs

open ThermalChaos MeasureTheory Set
open scoped ENNReal

universe u

/-! ## OA. `psi_facts` (90 lines in total) -/

/-- OA1. Rationalisation `psi x = x²/(√(1+x²)+1)` (`√(1+x²) ≤ 1 + |x|` gives `psi x ≥ x²/(|x|+2)`; `√(1+x²) ≥ 1` gives `psi ≤ x²/2`;
`x² = (√(1+x²)−1)(√(1+x²)+1)`).  15 lines. -/
theorem oa_psi_rational (x : ℝ) : psi x = x ^ 2 / (Real.sqrt (1 + x ^ 2) + 1) ∧ x ^ 2 / (|x| + 2) ≤ psi x := by
  sorry

/-- OA2. `0 ≤ psi ≤ |x|`, `psi ≤ x²/2`.  15 lines. -/
theorem oa_psi_basic (x : ℝ) : 0 ≤ psi x ∧ psi x ≤ |x| ∧ psi x ≤ x ^ 2 / 2 := by
  sorry

/-- OA3. Smooth, convex (`psi x = ‖(1,x)‖ − 1` is a norm composed with an affine map in the Euclidean `ℝ²`: `convexOn_univ_norm`,
`ConvexOn.comp_affineMap`; or second derivative `(1+x²)^{-3/2} > 0`), `deriv psi x = x/√(1+x²)` (`|·| < 1`).  25 lines. -/
theorem oa_psi_smooth_convex :
    ConvexOn ℝ univ psi ∧ ContDiff ℝ (⊤ : ℕ∞) psi ∧ ∀ x, deriv psi x = x / Real.sqrt (1 + x ^ 2) := by
  sorry

/-- OA4. `(1+|x|)(psi')² ≤ 6 psi`: with `|psi'|² = x²/(1+x²)` and `psi = x²/(√(1+x²)+1)` it is
`(1+|x|)(√(1+x²)+1) ≤ 6(1+x²)`; `|x| ≤ 1`: `≤ 2(√2+1) < 5 ≤ 6`; `|x| ≥ 1`: `1+|x| ≤ 2|x|`, `√(1+x²)+1 ≤ 3|x|`, product `≤ 6x² ≤ 6(1+x²)`.
`x = 0`: both sides `0`.  25 lines. -/
theorem oa_psi_deriv_sq (x : ℝ) : (1 + |x|) * |deriv psi x| ^ 2 ≤ 6 * psi x := by
  sorry

/-- OA5. `e^x ≤ 1 + x + 4 e^Λ psi x` for `x ≤ Λ` (`Λ ≥ 1`), `0 ≤ 1 + x + 4 e^Λ psi x` otherwise needs `x > Λ`: the left side is `0` and the
right side is `1 + x + … ≥ 1 + Λ + … > 0`; hidden: for `x ≤ -1` the right side `≥ 1 + x + (4/3)... |x| ≥ 1 > e^x` since `psi x ≥ |x|/3` (`|x| ≥ 1`, OA1).
Cases: `|x| ≤ 1`: `e^x ≤ 1 + x + (e/2)x²` and `psi ≥ x²/(1+√2)...` (use OA1 `psi ≥ x²/3`), `4e^Λ/3 ≥ e/2`; `1 ≤ x ≤ Λ`: `e^x ≤ e^Λ ≤ 4e^Λ/3 ≤ 4 e^Λ psi`... with
`1 + x > 0`; `x < −1`: `e^x < 1`, `1 + x + A psi ≥ 1 + x + (A/3)|x| ≥ 1`.  Taylor bound: `Real.exp_bound`/`Real.exp_le_...` or
`exp x ≤ 1 + x + x²` for `|x| ≤ 1` (`Real.abs_exp_sub_one_sub_id_le`).  30 lines. -/
theorem oa_psi_exp (Λ : ℝ) (hΛ : 1 ≤ Λ) (x : ℝ) :
    (if x ≤ Λ then Real.exp x else 0) ≤ 1 + x + (4 * Real.exp Λ) * psi x := by
  sorry

/-! ## OB. `centered_facts` (120 lines) -/

/-- OB1. Row means: `r x = rowMean ν h x` is measurable (`Measurable.integral_prod_right'`-type with `uncurry h` measurable),
`0 ≤ r ≤ b`, `0 ≤ ∫ r ≤ b`, `r x ^ 2 ≤ v` (Cauchy-Schwarz, probability measure: `(∫ h)² ≤ ∫ h²`), `(∫ r)² ≤ ∫ r² ≤ v`.  40 lines.
Hidden: `ν` probability (otherwise `(∫h)² ≤ ν(univ) ∫h²`). -/
theorem ob_rowMean {α : Type u} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν] (h : α → α → ℝ) (b v : ℝ)
    (hh : KernelData ν h b v) :
    Measurable (rowMean ν h) ∧ (∀ x, 0 ≤ rowMean ν h x ∧ rowMean ν h x ≤ b) ∧
      (0 ≤ ∫ x, rowMean ν h x ∂ν ∧ ∫ x, rowMean ν h x ∂ν ≤ b) ∧
      (∀ x, rowMean ν h x ^ 2 ≤ v) ∧ (∫ x, rowMean ν h x ∂ν) ^ 2 ≤ v := by
  sorry

/-- OB2. Measurability, symmetry and the lower bound `centered ≥ −2b` (`h ≥ 0`, `r ≤ b`, `r̄ ≥ 0`).  20 lines. -/
theorem ob_centered_basic {α : Type u} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν] (h : α → α → ℝ) (b v : ℝ)
    (hh : KernelData ν h b v) :
    Measurable (Function.uncurry (centered ν h)) ∧
      ∀ x y, centered ν h x y = centered ν h y x ∧ -2 * b ≤ centered ν h x y := by
  sorry

/-- OB3. Row of the centred kernel: integrable (sum of four integrable terms, `ν` probability so constants are integrable),
mean zero (`∫h(x,·) − r(x) − ∫r + r̄ = 0`, uses `ν univ = 1`), `∫|c| ≤ 4b`, and the uniform second moment
`∫ c(x,y)² dν(y) ≤ 16 v` (pointwise in `x`, from `(a+b+c+d)² ≤ 4(a²+b²+c²+d²)` and OB1).  35 lines. -/
theorem ob_centered_row {α : Type u} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν] (h : α → α → ℝ) (b v : ℝ)
    (hh : KernelData ν h b v) (x : α) :
    Integrable (centered ν h x) ν ∧ (∫ y, centered ν h x y ∂ν) = 0 ∧ (∫ y, |centered ν h x y| ∂ν) ≤ 4 * b ∧
      Integrable (fun y => (centered ν h x y) ^ 2) ν ∧ (∫ y, (centered ν h x y) ^ 2 ∂ν) ≤ 16 * v := by
  sorry

/-- OB4. Constant shift invariance, used to make the Coulomb kernel non-negative (`G + C`): `centered ν (h + k) = centered ν h`
for a kernel with `KernelData` and a probability `ν`.  (`KernelData` needs `h ≥ 0`; the true kernel is only bounded below:
use it with `h = G + C`, `k = -C`.)  15 lines.
Correction 2026-12-24 (haikuC60): with integrable rows only it was false, since the row means need not be measurable and then
`∫ rowMean = 0` by convention. -/
theorem ob_centered_shift {α : Type u} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν] (h : α → α → ℝ)
    (b v : ℝ) (hh : KernelData ν h b v) (k : ℝ) (x y : α) :
    centered ν (fun x y => h x y + k) x y = centered ν h x y := by
  sorry

/-! ## OC. `restricted_martingale` (250 lines) -/

/-- OC1. Properties of `zStep`: jointly measurable in `(X, y)`; for fixed `X` integrable in `y` with mean zero (`ob_centered_row`);
depends on `X` only through `X i`, `i < m` (`Finset.Iio m`).  40 lines. -/
theorem oc_zStep {α : Type u} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν] (h : α → α → ℝ) (b v : ℝ)
    (hh : KernelData ν h b v) (N n : ℕ) (lam : ℝ) :
    (∀ m : Fin n, Measurable (fun p : (Fin n → α) × α => zStep ν h N lam p.1 m p.2)) ∧
    (∀ (m : Fin n) (X : Fin n → α), Integrable (zStep ν h N lam X m) ν ∧ ∫ y, zStep ν h N lam X m y ∂ν = 0) ∧
    (∀ (m : Fin n) (X X' : Fin n → α), (∀ i, i < m → X i = X' i) → zStep ν h N lam X m = zStep ν h N lam X' m) := by
  sorry

/-- OC2. One conditional step.  For `z` measurable, integrable, `∫ z = 0`, `Λ ≥ 1`, `A = 4 e^Λ`:
`∫⁻ y, ofReal (if z y ≤ Λ then exp (z y − A ∫ψ(z)) else 0) ≤ 1`.
Proof: OA5 integrated (`ψ∘z` integrable by `ψ ≤ |·|`): `∫ 1_{z≤Λ}e^z ≤ 1 + 0 + A F` with `F = ∫ψ(z)`, then `(1 + AF) e^{−AF} ≤ 1`
(`Real.add_one_le_exp`).  Lintegral avoids integrability hypotheses.  40 lines. -/
theorem oc_one_step {α : Type u} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν] (z : α → ℝ) (hz : Measurable z)
    (hzi : Integrable z ν) (hz0 : ∫ y, z y ∂ν = 0) (Λ : ℝ) (hΛ : 1 ≤ Λ) :
    ∫⁻ y, ENNReal.ofReal (if z y ≤ Λ then Real.exp (z y - (4 * Real.exp Λ) * ∫ w, psi (z w) ∂ν) else 0) ∂ν ≤ 1 := by
  sorry

/-- OC3. Last-coordinate Fubini for `Measure.pi` on `Fin (n+1)` (Mathlib `measurePreserving_piFinSuccAbove` with `i = Fin.last n`, and
`Fin.snoc`): `∫⁻ f ∂pi_{n+1} = ∫⁻ X', ∫⁻ y, f (Fin.snoc X' y) ∂ν ∂pi_n`.  30 lines. -/
theorem oc_lintegral_snoc {α : Type u} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν] (n : ℕ)
    (f : (Fin (n + 1) → α) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ X, f X ∂(Measure.pi fun _ : Fin (n + 1) => ν) =
      ∫⁻ X', ∫⁻ y, f (Fin.snoc X' y) ∂ν ∂(Measure.pi fun _ : Fin n => ν) := by
  sorry

/-- OC4 [R]. Induction on `n`.  The integrand over `Fin (n+1)` is `Π_{m ≤ n} 1_{z_m ≤ Λ} e^{z_m(X_m) − A F_m(X_{<m})}`; the factor `m = n` is the only
one depending on the last coordinate through `X_n` (`zStep` of earlier `m` uses only `X_i`, `i < m`, OC1), and the conditional integral of that
factor is `≤ 1` (OC2).  Statement for a general step family, proved once: if `a : Fin n → (Fin n → α) → α → ℝ≥0∞` with
`a m X y` depending only on `X i`, `i < m`, and `∫⁻ y, a m X y ∂ν ≤ 1` for every `X`, then `∫⁻ X, Π_m a m X (X m) ≤ 1`.
Hidden: measurability of each `a m`.  `n = 0`: empty product `= 1`, integral of the constant `1` on a probability space.  70 lines. -/
theorem oc_product_le_one {α : Type u} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν] (n : ℕ)
    (a : Fin n → (Fin n → α) → α → ℝ≥0∞) (hm : ∀ m, Measurable (Function.uncurry (a m)))
    (hdep : ∀ m X X', (∀ i, i < m → X i = X' i) → a m X = a m X')
    (h1 : ∀ m X, ∫⁻ y, a m X y ∂ν ≤ 1) :
    ∫⁻ X, ∏ m, a m X (X m) ∂(Measure.pi fun _ : Fin n => ν) ≤ 1 := by
  sorry

/-! ## OD. `remainder_expectation` (180 lines) -/

/-- OD1. Pointwise bounds: `0 ≤ remainder ≤ 8 n |lam| b` (`ψ ≤ |·|`, `∫|z_m| ≤ 2|lam| q m 4b`, `Σ_m m = n(n−1)/2`, `q n ≤ 1`),
measurability of `remainder` (`Measurable.integral_prod_right'`).  `n ≤ N` is used (`q N n ≤ 1`).  50 lines. -/
theorem od_remainder_bounds {α : Type u} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν] (h : α → α → ℝ) (b v : ℝ)
    (hh : KernelData ν h b v) (N n : ℕ) (hN : 1 ≤ N) (hn : n ≤ N) (lam : ℝ) :
    Measurable (remainder ν h N lam (n := n)) ∧
      ∀ X : Fin n → α, 0 ≤ remainder ν h N lam X ∧ remainder ν h N lam X ≤ 8 * (n : ℝ) * |lam| * b := by
  sorry

/-- OD2. Cross terms vanish: for `i ≠ i'` and fixed `y`, `∫ c(X_i,y) c(X_{i'},y) dν(X_i) dν(X_{i'}) = 0` (independence = product measure,
Fubini, `∫ c(x,y) dν(x) = 0` by symmetry and OB3).  The diagonal gives `∫∫ c² ≤ 16 v`.  Statement on `Fin n → α` for the pair of coordinates:
`∫ X, (Σ_{i<m} c(X_i,y))² ∂pi ≤ 16 v · m` for each `y`... (the `y`-integral of the diagonal is bounded by OB3 for every `y`).  50 lines. -/
theorem od_sum_sq {α : Type u} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν] (h : α → α → ℝ) (b v : ℝ)
    (hh : KernelData ν h b v) (n m : ℕ) (hm : m ≤ n) (y : α) :
    ∫ X : Fin n → α, (∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < m), centered ν h (X i) y) ^ 2 ∂(Measure.pi fun _ : Fin n => ν) ≤ 16 * v * m := by
  sorry

/-- OD3. Expectation `E remainder ≤ 32 lam² v` and integrability: `ψ ≤ z²/2`, Tonelli, OD2:
`E ∫ z_m² = 4 lam² q² E_y E_X (Σ_{i<m} c)² ≤ 64 lam² q² m v`; `Σ_{m<n} m ≤ n²/2`, `q² n² ≤ 1`: `E remainder ≤ 32 lam² v`.  60 lines. -/
theorem od_expectation {α : Type u} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν] (h : α → α → ℝ) (b v : ℝ)
    (hh : KernelData ν h b v) (N n : ℕ) (hN : 1 ≤ N) (hn : n ≤ N) (lam : ℝ) :
    Integrable (remainder ν h N lam (n := n)) (Measure.pi fun _ : Fin n => ν) ∧
      (∫ X, remainder ν h N lam X ∂(Measure.pi fun _ : Fin n => ν)) ≤ 32 * lam ^ 2 * v := by
  sorry

/-! ## OE. `remainder_proxy` (350 lines) -/

/-- OE1. Convexity step: `psi u − psi w ≤ |deriv psi u| · |u − w|` (convex differentiable: `ConvexOn.deriv_le_slope`/tangent inequality;
Mathlib `ConvexOn.le_slope...`, or mean value with `|psi'| < 1` is NOT enough: the tangent is taken at `u`, the larger of the two in the
positive-part).  15 lines. -/
theorem oe_convex_diff (u w : ℝ) : psi u - psi w ≤ |deriv psi u| * |u - w| := by
  sorry

/-- OE2. Centred difference: `|c(x,y) − c(y',y)| ≤ h(x,y) + h(y',y) + r(x) + r(y')` (the `−r(y)` and `r̄` terms cancel; `h ≥ 0`),
and `r ≤ b`.  15 lines. -/
theorem oe_centered_diff {α : Type u} [MeasurableSpace α] (ν : Measure α) (h : α → α → ℝ) (b v : ℝ) [IsProbabilityMeasure ν]
    (hh : KernelData ν h b v) (x y' y : α) :
    |centered ν h x y - centered ν h y' y| ≤ h x y + h y' y + 2 * b := by
  sorry

/-- OE3. Reverse centring: `2|lam| q Σ_{i<m} h(X_i,y) ≤ |zStep X m y| + 4|lam| b` (`h = c + r(X_i) + r(y) − r̄ ≤ c + 2b`, `q m ≤ 1`, `m ≤ n ≤ N`).
Hidden: `m < n ≤ N` and `N ≥ 1`.  25 lines. -/
theorem oe_reverse_centering {α : Type u} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν] (h : α → α → ℝ) (b v : ℝ)
    (hh : KernelData ν h b v) (N n : ℕ) (hN : 1 ≤ N) (hn : n ≤ N) (lam : ℝ) (X : Fin n → α) (m : Fin n) (y : α) :
    2 * |lam| * q N * ∑ i ∈ Finset.Iio m, h (X i) y ≤ |zStep ν h N lam X m y| + 4 * |lam| * b := by
  sorry

/-- OE4 [R]. One replacement: `(F X − F (update X i y'))_+² ≤ 8|lam| b · Σ_{m>i} ∫ |ψ'(z_m(y))|² w_{i,m}(y',y) dν(y)` with
`w = 2|lam| q (h(X_i,y) + h(y',y) + 2b)`.  Route: `F X − F X^{(i)} = Σ_{m>i} ∫ (ψ(z_m) − ψ(z_m^{(i)}))` (the term `m ≤ i` is unchanged, OC1 dependence),
OE1+OE2 bound the integrand by `|ψ'(z_m)| w`, then Cauchy-Schwarz with `Σ_{m>i} ∫ w ≤ 8|lam| b` (`∫h(X_i,·) = r(X_i) ≤ b`, same for `y'`, `q n ≤ 1`).
Stated for the remainder `F = remainder ν h N lam`.  100 lines [R]. -/
theorem oe_one_replacement {α : Type u} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν] (h : α → α → ℝ) (b v : ℝ)
    (hh : KernelData ν h b v) (N n : ℕ) (hN : 1 ≤ N) (hn : n ≤ N) (lam : ℝ) (X : Fin n → α) (i : Fin n) (y' : α) :
    (max (remainder ν h N lam X - remainder ν h N lam (Function.update X i y')) 0) ^ 2 ≤
      8 * |lam| * b * ∑ m ∈ Finset.Ioi i, ∫ y, (deriv psi (zStep ν h N lam X m y)) ^ 2 *
        (2 * |lam| * q N * (h (X i) y + h y' y + 2 * b)) ∂ν := by
  sorry

/-- OE5. Summation: integrate OE4 in `y'` (`∫ h(y',y) dν(y') = r(y) ≤ b`), sum over `i`, exchange `Σ_i Σ_{m>i} = Σ_m Σ_{i<m}`, use OE3 and
`|lam| b ≤ 1` (`|z| + 10|lam|b ≤ 10(1+|z|)`) and OA4: `proxy ≤ 480 |lam| b · remainder`.  `C = 480` is universal.  60 lines.
Degenerate check: `b = 0` forces `h(x,·) = 0` a.e., `remainder ≡ 0` and both sides vanish. -/
theorem oe_remainder_proxy_explicit {α : Type u} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν] (h : α → α → ℝ)
    (b v : ℝ) (hh : KernelData ν h b v) (N n : ℕ) (hN : 1 ≤ N) (hn : n ≤ N) (lam : ℝ) (hl : |lam| * b ≤ 1)
    (X : Fin n → α) :
    replacementProxy ν (remainder ν h N lam) X ≤ 480 * |lam| * b * remainder ν h N lam X := by
  sorry

/-! ## OF. Entropy: `entropy_tensorisation`, `entropy_proxy` -/

/-- OF1. Chain rule of entropy for a product of two probability spaces: for measurable `Y` with `a ≤ Y ≤ A`, `a > 0`:
`Ent_{μ⊗ν} Y = ∫ Ent_μ (Y(·,y)) dν(y) + Ent_ν (y ↦ ∫ Y(x,y) dμ(x))`.  Expand the definitions: `∫∫ Y log Y` splits by Fubini, and
`∫ m(y) log m(y) − M log M` with `m(y) = ∫Y(x,y)dμ`, `M = ∫m`.  All integrals finite (bounded).  60 lines. -/
theorem of_chain {α β : Type u} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α) (ν : Measure β)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (Y : α × β → ℝ) (hY : Measurable Y) (a A : ℝ) (ha : 0 < a)
    (hb : ∀ p, a ≤ Y p ∧ Y p ≤ A) :
    entropyFunctional (μ.prod ν) Y = (∫ y, entropyFunctional μ (fun x => Y (x, y)) ∂ν) +
      entropyFunctional ν (fun y => ∫ x, Y (x, y) ∂μ) := by
  sorry

/-- OF2. Convexity of entropy under mixtures: `Ent_ν (y ↦ ∫ Y(x,y) dμ(x)) ≤ ∫ Ent_ν (Y(x,·)) dμ(x)`.
Route by Gibbs' inequality (coordinator's suggestion, about 60 lines, no perspective function and no Jensen in `ℝ²`): put `m(x) = ∫ Y(x,y) dν(y)`,
`M(y) = ∫ Y(x,y) dμ(x)`, `E = ∫∫ Y = ∫ m dμ = ∫ M dν` (`E ≥ a > 0`).  With `u = Y(x,y)` and `w = m(x) M(y)/E > 0` the scalar inequality
`u log(u/w) ≥ u − w` (`Real.add_one_le_exp`/`Real.log_le_sub_one_of_pos` applied to `w/u`) integrates to `∫∫ Y log(Y E/(m M)) ≥ ∫∫ Y − ∫∫ w = E − E = 0`,
because `∫∫ w = (∫ m dμ)(∫ M dν)/E = E`.  Expanding the logarithm, `∫∫ Y log m(x) = ∫ m log m dμ` and `∫∫ Y log M(y) = ∫ M log M dν` (Fubini), so
`∫∫ Y log Y − ∫ m log m dμ − ∫ M log M dν + E log E ≥ 0`, which is exactly `Ent_ν M = ∫ M log M − E log E ≤ ∫∫ Y log Y − ∫ m log m dμ = ∫ Ent_ν(Y(x,·)) dμ`.
Hidden hypotheses: `a ≤ Y ≤ A`, `a > 0` (all logs finite, all integrals genuine), both measures probabilities (`∫∫ w` computation), joint measurability of `Y`.
Verified on paper in this task.  60 lines. -/
theorem of_mixture {α β : Type u} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α) (ν : Measure β)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (Y : α × β → ℝ) (hY : Measurable Y) (a A : ℝ) (ha : 0 < a)
    (hb : ∀ p, a ≤ Y p ∧ Y p ≤ A) :
    entropyFunctional ν (fun y => ∫ x, Y (x, y) ∂μ) ≤ ∫ x, entropyFunctional ν (fun y => Y (x, y)) ∂μ := by
  sorry

/-- OF3. Tensorisation (`entropy_tensorisation`).  Induction on `n` with `Fin (n+1) → α ≃ (Fin n → α) × α` (OC3 style, `Fin.snoc`):
`Ent_{pi_{n+1}} Y = Ent_{pi_n ⊗ ν} Y ≤ ∫ Ent_{pi_n}(Y(·,y)) dν(y) + ∫ Ent_ν(Y(X',·)) dpi_n` (OF1 with the roles `(μ,ν) = (pi_n, ν)` and OF2
for the second term), then the induction hypothesis on the first term; `Function.update` at the last index is the `Fin.snoc` coordinate and
at earlier indices `i` the conditional is in the `X'` coordinate.  Index bookkeeping is the long part.  `n = 0`: both sides `0`.  120 lines [R]. -/
theorem of_tensorisation_step {α : Type u} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν] (n : ℕ)
    (Y : (Fin (n + 1) → α) → ℝ) (hYm : Measurable Y) (a A : ℝ) (ha : 0 < a) (hY : ∀ X, a ≤ Y X ∧ Y X ≤ A) :
    entropyFunctional (Measure.pi fun _ : Fin (n + 1) => ν) Y ≤
      (∫ y, entropyFunctional (Measure.pi fun _ : Fin n => ν) (fun X' => Y (Fin.snoc X' y)) ∂ν) +
        ∫ X', entropyFunctional ν (fun y => Y (Fin.snoc X' y)) ∂(Measure.pi fun _ : Fin n => ν) := by
  sorry

/-- OF4. One-coordinate bound for the exponential: for bounded measurable `G`, `s > 0`:
`Ent_ν(e^{sG}) ≤ s² ∫ e^{sG(x)} ∫ (G(x) − G(x'))_+² dν(x') dν(x)`.  Steps: (i) `Ent(e^{sG}) ≤ s·Cov(e^{sG},G)` by `log E e^{sG} ≥ E sG`
(`Real.add_one_le_exp`-free: Jensen `ConvexOn.map_integral_le` for `exp`); (ii) `Cov(f,G) = ½∬(f(x)−f(x'))(G(x)−G(x'))` (Fubini, expand);
(iii) by symmetry `= ∬_{G(x)>G(x')} (…)`; (iv) `e^{sa} − e^{sb} ≤ s e^{sa}(a−b)` for `a ≥ b`, `s > 0` (`Real.one_sub_le_exp_neg`).
Check: `s > 0` essential (for `s < 0` the inequality `e^{sa}−e^{sb} ≤ s e^{sa}(a−b)` fails direction).  100 lines. -/
theorem of_exp_coordinate {α : Type u} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν] (G : α → ℝ)
    (hG : Measurable G) (M : ℝ) (hM : ∀ x, 0 ≤ G x ∧ G x ≤ M) (s : ℝ) (hs : 0 < s) :
    entropyFunctional ν (fun x => Real.exp (s * G x)) ≤
      s ^ 2 * ∫ x, Real.exp (s * G x) * ∫ x', (max (G x - G x') 0) ^ 2 ∂ν ∂ν := by
  sorry

/-- OF5. `entropy_proxy` assembly: tensorisation (frozen `entropy_tensorisation`, with `Y = e^{sF}`, `a = 1`, `A = e^{sM}`), then OF4 for
each coordinate with `G = F ∘ update X i`, Fubini to bring the sum inside; `Σ_i ∫(F X − F (update X i y))_+² = replacementProxy`.  Hidden: `M ≥ 0`
from `0 ≤ F` (nonempty product space; `α` is non-empty because `ν` is a probability measure).  50 lines. -/
theorem of_proxy_assembly {α : Type u} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν] (n : ℕ)
    (F : (Fin n → α) → ℝ) (hFm : Measurable F) (M : ℝ) (hF : ∀ X, 0 ≤ F X ∧ F X ≤ M) (s : ℝ) (hs : 0 < s)
    (htens : ∀ Y : (Fin n → α) → ℝ, Measurable Y → ∀ a A : ℝ, 0 < a → (∀ X, a ≤ Y X ∧ Y X ≤ A) →
      entropyFunctional (Measure.pi fun _ : Fin n => ν) Y ≤
        ∑ i, ∫ X, entropyFunctional ν (fun y => Y (Function.update X i y)) ∂(Measure.pi fun _ : Fin n => ν)) :
    entropyFunctional (Measure.pi fun _ : Fin n => ν) (fun X => Real.exp (s * F X)) ≤
      s ^ 2 * (∫ X, Real.exp (s * F X) * replacementProxy ν F X ∂(Measure.pi fun _ : Fin n => ν)) := by
  sorry

/-! ## OG. Herbst: `selfBounding_exponential` (220 lines) -/

/-- OG1. Log-moment generating function of a bounded variable: `Φ(s) = log ∫ e^{sF}` has `Φ(0) = 0`, `Φ'(s) = ∫ F e^{sF} / ∫ e^{sF}`
(`hasDerivAt_integral_of_dominated_loc_of_deriv_le`, bound `M e^{(|s|+1)M}`), `Φ'(0) = ∫F` (probability), and the entropy identity
`Ent(e^{sF}) = Z(s)(s Φ'(s) − Φ(s))`, `Z = ∫e^{sF} > 0`.  80 lines. -/
theorem og_logmgf {α : Type u} [MeasurableSpace α] (P : Measure α) [IsProbabilityMeasure P] (F : α → ℝ) (hF : Measurable F)
    (M : ℝ) (hM : ∀ x, 0 ≤ F x ∧ F x ≤ M) :
    (∀ s, HasDerivAt (fun s => Real.log (∫ x, Real.exp (s * F x) ∂P))
        ((∫ x, F x * Real.exp (s * F x) ∂P) / ∫ x, Real.exp (s * F x) ∂P) s) ∧
      (∀ s, entropyFunctional P (fun x => Real.exp (s * F x)) =
        (∫ x, Real.exp (s * F x) ∂P) * (s * ((∫ x, F x * Real.exp (s * F x) ∂P) / ∫ x, Real.exp (s * F x) ∂P) -
          Real.log (∫ x, Real.exp (s * F x) ∂P))) := by
  sorry

/-- OG2 [R]. Real-analysis comparison.  `Φ` differentiable on `ℝ`, `Φ 0 = 0`, `m = Φ' 0 ≥ 0`, `0 ≤ c`, `c A ≤ 1/2`, `A > 0`, and for all `s ∈ (0, A]`
`s Φ'(s) − Φ(s) ≤ c s² Φ'(s)`.  Then `Φ A ≤ 2 A m`.  Proof: `ψ(s) = Φ(s)/s − cΦ(s)` has `ψ' = (sΦ' − Φ)/s² − cΦ' ≤ 0` on `(0, A]`, so is antitone
(`antitoneOn_of_deriv_nonpos`), and `ψ(s) → m` as `s ↓ 0` (derivative at `0`, `Φ(0) = 0`); hence `ψ(A) ≤ m`, i.e. `Φ(A)(1/A − c) ≤ m`, `Φ(A) ≤ A m/(1 − cA) ≤ 2Am`.
The hypothesis `m ≥ 0` is needed (for `m < 0` the last step reverses).  Also `Φ` need not be monotone.  90 lines. -/
theorem og_ode_comparison (Φ : ℝ → ℝ) (hΦ : Differentiable ℝ Φ) (h0 : Φ 0 = 0) (hm : 0 ≤ deriv Φ 0) (c A : ℝ) (hc : 0 ≤ c)
    (hA : 0 < A) (hcA : c * A ≤ 1 / 2) (hode : ∀ s, 0 < s → s ≤ A → s * deriv Φ s - Φ s ≤ c * s ^ 2 * deriv Φ s) :
    Φ A ≤ 2 * A * deriv Φ 0 := by
  sorry

/-! ## OH. `one_sided_exponential` (180 lines) -/

/-- OH1. Cauchy-Schwarz on the restricted event in `ℝ≥0∞`: `(∫⁻_C e^{lam B})² ≤ (∫⁻_C e^{2 lam B − A R}) · ∫⁻ e^{A R}` (Hölder `p = q = 2`,
`ENNReal.lintegral_mul_le_Lp_mul_Lq`, `e^{lam B} = e^{lam B − AR/2} e^{AR/2}`).  Pure ENNReal statement for measurable `f, g`.  25 lines. -/
theorem oh_cauchy_schwarz {β : Type*} [MeasurableSpace β] (P : Measure β) (C : Set β) (f g : β → ℝ) (hf : Measurable f)
    (hg : Measurable g) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (f x)) ∂(P.restrict C)) ^ 2 ≤
      (∫⁻ x, ENNReal.ofReal (Real.exp (2 * f x - g x)) ∂(P.restrict C)) * ∫⁻ x, ENNReal.ofReal (Real.exp (g x)) ∂P := by
  sorry

/-- OH2. Exponential moment of the remainder, explicit constants: for `A > 0`, `|lam| b ≤ 1` and `480 |lam| b A ≤ 1/2`:
`∫⁻ e^{A R} ≤ exp(64 A lam² v)`.  Route: OE5 gives `replacementProxy R ≤ c' R` with `c' = 480|lam|b`, `c' A ≤ 1/2`; `R` bounded measurable `≥ 0`
(OD1), so the frozen `selfBounding_exponential` gives `log ∫e^{AR} ≤ 2A ∫R ≤ 64 A lam² v` (OD3); convert Bochner to `lintegral`
(`ofReal_integral_eq_lintegral_ofReal`, bounded measurable integrand).  `n = 0`: `R = 0`.  40 lines. -/
theorem oh_exp_remainder {α : Type u} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν] (h : α → α → ℝ) (b v : ℝ)
    (hh : KernelData ν h b v) (N n : ℕ) (hN : 1 ≤ N) (hn : n ≤ N) (lam : ℝ) (A : ℝ) (hA : 0 < A) (hl : |lam| * b ≤ 1)
    (hsmall : 480 * |lam| * b * A ≤ 1 / 2) :
    ∫⁻ X, ENNReal.ofReal (Real.exp (A * remainder ν h N lam X)) ∂(Measure.pi fun _ : Fin n => ν) ≤
      ENNReal.ofReal (Real.exp (64 * A * lam ^ 2 * v)) := by
  sorry

/-- OH3. Assembly of `one_sided_exponential`: `A := 4 e^Λ`, `c := min (1/4) (1/(2 · 480 · A))`, `C := 32 A`; for `|lam| b ≤ c`: `480|lam| b A ≤ 1/2` and `|lam| b ≤ 1`,
so by OH1 and the frozen `restricted_martingale`: `(∫⁻_C e^{lam B})² ≤ 1 · exp(64 A lam² v)`; take the square root in `ℝ≥0∞`
(`ENNReal.rpow`/`sq_le_sq'`).  The constants `c, C` depend on `Λ` only, before `α, ν, h, b, v, N, n, lam`; `4c ≤ 1` since `c ≤ 1/4`.
`b = 0` is allowed (`|lam| b = 0 ≤ c`).  25 lines (inside the frozen theorem). -/
theorem oh_assembly_constants (Λ : ℝ) (hΛ : 1 ≤ Λ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ 4 * c ≤ 1 ∧
      ∀ b lam : ℝ, 0 ≤ b → |lam| * b ≤ c → 480 * |lam| * b * (4 * Real.exp Λ) ≤ 1 / 2 ∧ |lam| * b ≤ 1 ∧
        (4 * Real.exp Λ) * 64 / 2 = C := by
  sorry

/-! ## OI. `negative_restriction` (45 lines) -/

/-- OI1. For `lam ≤ 0`, `4|lam| b ≤ 1`, `m < n ≤ N`: `zStep X m y ≤ 4|lam| q m b ≤ 1 ≤ Λ` for ALL `y` (`centered ≥ −2b`, `lam ≤ 0`).  The positive sign
has no such bound (`centered ≤` is not controlled by `b`; only `|c| ≤` in `L¹`).  25 lines. -/
theorem oi_zStep_le {α : Type u} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν] (h : α → α → ℝ) (b v : ℝ)
    (hh : KernelData ν h b v) (N n : ℕ) (hN : 1 ≤ N) (hn : n ≤ N) (lam : ℝ) (hlam : lam ≤ 0) (hsmall : 4 * |lam| * b ≤ 1)
    (X : Fin n → α) (m : Fin n) (y : α) : zStep ν h N lam X m y ≤ 1 := by
  sorry

/-! ## OJ. `partition_estimate` (400 lines, [R]) -/

/-- OJ1. `KernelData` for the shifted Coulomb kernel on `Position g` under `ν = mu g ρ` (a probability by `mu_probability`):
`h x y = green g (x.val − y.val) + C₁` with `C₁ ≥ 0` from `green_bounds` (`green ≥ −C₁` off the singular set; the value `green g 0` is a null junk
value, `0` for the trap: `‖0‖⁻¹ = 0`, and `0` by `diagonal` for the torus; choose `C₁` also `≥ 0` for that value).  `b, v` from the last clause of
`green_bounds` (`∫|G| ≤ B`, `∫ G² ≤ B`).  Symmetric (`green` even), measurable (`green` measurable, `Subtype.val` measurable).  The constants
`b = B + C₁`, `v = 2(B + C₁²)` depend on `(g, Cρ)` only.  40 lines. -/
theorem oj_kernelData_green (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hC : 0 < Cρ) :
    ∃ C₁ b v : ℝ, 0 ≤ C₁ ∧ 0 < b ∧ 0 < v ∧ ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ →
      KernelData (mu g ρ) (fun x y => green g (x.val - y.val) + C₁) b v := by
  sorry

/-- OJ2. Same for the short part: `KernelData (mu g ρ) (fun x y => shortGreen g a (x.val − y.val)) (C a²) (C a)` for `0 < a < 1/16`, from `green_split`
(`0 ≤ short`, symmetric by evenness, row integrals).  The kernel is `≥ 0` already.  20 lines. -/
theorem oj_kernelData_short (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hC : 0 < Cρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 0 < a → a < 1 / 16 → ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ →
      KernelData (mu g ρ) (fun x y => shortGreen g a (x.val - y.val)) (C * a ^ 2) (C * a) := by
  sorry

/-- OJ3. Splitting `BG = B_smooth + B_short` on pairwise distinct arrays: by `green_split`, `green(x.val − y.val) = smooth + short + c` when `x ≠ y`
(torus: `x.val − y.val ∈ lattice ↔ x = y`, both in the cell); the row integrals over `z` ignore the single point `z = x` (null: `mu g ρ ≪ volume`,
`ρ ≤ Cρ`); `centered` is linear on integrable rows and kills the constant `c` (OB4).  The complement of `{X | ∀ i ≠ j, X i ≠ X j}` is
`mu g ρ`-null under `Measure.pi` (finite union of diagonals; Fubini; the marginal has a density).  Statement: `∀ᵐ X ∂pi, BG g ρ X = Bkernel smooth + Bkernel short`.
Hidden: `smoothGreen`'s rows are integrable (bounded), `shortGreen`'s by OJ2.  70 lines. -/
theorem oj_split_ae (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hC : 0 < Cρ) (ρ : Position g → ℝ)
    (hρ : probabilityDensity g Cρ ρ) (a : ℝ) (ha : 0 < a) (ha' : a < 1 / 16) (N : ℕ) :
    ∀ᵐ X ∂(Measure.pi fun _ : Fin N => mu g ρ), BG g ρ X =
      Bkernel (mu g ρ) (fun x y => smoothGreen g a (x.val - y.val)) N X +
        Bkernel (mu g ρ) (fun x y => shortGreen g a (x.val - y.val)) N X := by
  sorry

/-- OJ4. Jensen from below and integrability: `BG` is bounded below by `−2 N b'` (`centered ≥ −2b'`, OB2 for the shifted kernel) and measurable, so
`e^{−s BG}` is bounded and integrable; `E BG = 0` (each `E c(X_i,X_j) = 0`, `i ≠ j`, Fubini and OB3, `q` constant); then
`1 = e^{−s E BG} ≤ E e^{−s BG}` (`ConvexOn.map_integral_le` for `exp`).  50 lines.
Correction (chief, 2026-12-24): `0 ≤ s` added; for `s < 0` the integrand contains `exp(|s|/r)`, which is not integrable. -/
theorem oj_integrable_lower (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hC : 0 < Cρ) (ρ : Position g → ℝ)
    (hρ : probabilityDensity g Cρ ρ) (N : ℕ) (hN : 2 ≤ N) (s : ℝ) (hs : 0 ≤ s) :
    Integrable (fun X : Fin N → Position g => Real.exp (-s * BG g ρ X)) (Measure.pi fun _ => mu g ρ) ∧
      1 ≤ ∫ X : Fin N → Position g, Real.exp (-s * BG g ρ X) ∂(Measure.pi fun _ => mu g ρ) := by
  sorry

/-- OJ5. Small `s`: `∃ s₀ C > 0` (depending on `g, Cρ`) with `log E e^{−s BG} ≤ C s²` for `0 ≤ s ≤ s₀`: `one_sided_exponential` (with `Λ = 1`,
`lam = −s`, `negative_restriction` makes the event `univ`; `s b ≤ c` for `s ≤ s₀ := c/b`) for the shifted kernel (OJ1, OB4 shows `centered`
unchanged); convert `∫⁻ ≤ ofReal (exp (C s² v))` to the real integral (OJ4 integrability).  `N ≥ 2`, `n = N`.  50 lines. -/
theorem oj_small (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hC : 0 < Cρ) :
    ∃ s₀ C : ℝ, 0 < s₀ ∧ 0 < C ∧ ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ → ∀ N : ℕ, 2 ≤ N → ∀ s : ℝ, 0 ≤ s → s ≤ s₀ →
      Real.log (∫ X : Fin N → Position g, Real.exp (-s * BG g ρ X) ∂(Measure.pi fun _ => mu g ρ)) ≤ C * s ^ 2 := by
  sorry

/-- OJ6 [R]. Large `s ≥ s₀`: `a := c'(1+s)^{-1/2}` (`c' ≤ 1/32`, so `a < 1/16`, and `C_b c'^2 ≤ c` so `s b_short ≤ s C a² ≤ c`);
`−sBG ≤ s C/a − s B_short` a.e. (OJ3, `smooth_B_lower`), `E e^{−sB_short} ≤ exp(C s² C a)` (one_sided with `lam = −s`, event `univ`, OJ2); hence
`log E ≤ C(s/a + s² a) ≤ C' (s(1+s)^{1/2} + s²(1+s)^{-1/2}) ≤ C'' s^{3/2}` for `s ≥ 1` and `≤ C''' ` for `s ∈ [s₀,1]`.  Constants before `ρ, N, s`.
Statement: `log E ≤ C s^{3/2}` for `s ≥ 1` and `log E ≤ C` for `s₀ ≤ s ≤ 1` (the latter is turned into `C s₀^{-2} s²`).  80 lines [R]. -/
theorem oj_large (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hC : 0 < Cρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ → ∀ N : ℕ, 2 ≤ N → ∀ s : ℝ, 0 ≤ s →
      Real.log (∫ X : Fin N → Position g, Real.exp (-s * BG g ρ X) ∂(Measure.pi fun _ => mu g ρ)) ≤
        C * (s ^ 2 * (1 + s) ^ (-(1 / 2 : ℝ)) + s * (1 + s) ^ (1 / 2 : ℝ)) := by
  sorry

end ThermalChaos.OneSidedProofs
