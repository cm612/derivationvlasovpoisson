module

public import CoulombCutoff.Infra.Probability.GLZSteps

/-!
# The column moment in the Giné--Latała--Zinn bound (node A.I6.4)

Bound for the `L^q(μ^{⊗N})` norm of `Z_J(y) = ‖∑_{k∈J} H(·, y_k)‖_{L²(μ)}` (`colMoment`):
`‖Z_J‖_q ≤ C (√N ‖H‖₂ + √q √N ‖H‖_op + q ‖H‖_row)` (`glz_Z_moment`), the term that
[GLZ, Thm 3.2] obtain from Talagrand's inequality (their Prop. 3.1). Here instead (see
`harness/notes/A.I6.4.md`): `Z_J² = ∑_k g(y_k,y_k) + ∑_{j≠k} g(y_j,y_k)` with the Gram kernel
`g(y,y') = ∫ H(z,y) H(z,y') dμ(z)` (`kerGram`), which is centred, with
`‖g‖₂ ≤ ‖H‖_op ‖H‖₂`, `‖g‖_row ≤ ‖H‖_op ‖H‖_row`, `‖g‖_∞ ≤ ‖H‖_row²`; the diagonal by
`nonneg_sum_moment`; the off-diagonal by a random partition into decoupled rectangles, Step A at
exponent `q/2`, where `‖∑_{k∈J'} g(·,y_k)‖_{L²} ≤ ‖H‖_op Z_{J'}` feeds back the column moment
itself, and Step B; the resulting quadratic inequality is absorbed (`glz_absorb_arith`).
Main declarations: `kerGram`, `colMoment`, `glz_Z_moment`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory ProbabilityTheory
open scoped ENNReal

universe u

variable {α : Type*} [MeasurableSpace α]

/-- Gram kernel `g(y, y') = ∫ H(z, y) H(z, y') dμ(z)` of a kernel `H`. -/
noncomputable def kerGram (μ : Measure α) (H : α → α → ℝ) (y y' : α) : ℝ :=
  ∫ z, H z y * H z y' ∂μ

/-- Column moment `‖ y ↦ ‖∑_{k∈J} H(·, y_k)‖_{L²(μ)} ‖_{L^q(μ^{⊗N})}`. -/
noncomputable def colMoment (μ : Measure α) (H : α → α → ℝ) (N : ℕ) (J : Finset (Fin N))
    (q : ℝ) : ℝ≥0∞ :=
  (∫⁻ y : Fin N → α, eLpNorm (fun z => ∑ k ∈ J, H z (y k)) 2 μ ^ q
    ∂(Measure.pi fun _ : Fin N => μ)) ^ (1 / q)

section Gram

variable (μ : Measure α) [IsProbabilityMeasure μ] (H : α → α → ℝ)

/-- G1: the Gram kernel is jointly measurable (`StronglyMeasurable.integral_prod_right'`). -/
theorem measurable_kerGram (hH : Measurable (Function.uncurry H)) :
    Measurable (Function.uncurry (kerGram μ H)) := by
  sorry

omit [IsProbabilityMeasure μ] in
/-- G2: the Gram kernel is symmetric. -/
theorem kerGram_symm (y y' : α) : kerGram μ H y y' = kerGram μ H y' y := by
  simp only [kerGram, mul_comm]

/-- G3: `|g| ≤ B²` if `|H| ≤ B` (`μ` is a probability measure). -/
theorem abs_kerGram_le (hH : Measurable (Function.uncurry H)) (B : ℝ)
    (hB : ∀ z y, |H z y| ≤ B) (y y' : α) : |kerGram μ H y y'| ≤ B ^ 2 := by
  sorry

/-- G4: the Gram kernel of a kernel centred in its second variable is centred
(Fubini: `∫ g(y,y') dμ(y') = ∫ H(z,y) (∫ H(z,y') dμ(y')) dμ(z) = 0`). -/
theorem integral_kerGram_eq_zero (hH : Measurable (Function.uncurry H)) (B : ℝ)
    (hB : ∀ z y, |H z y| ≤ B) (hc : ∀ z, ∫ z', H z z' ∂μ = 0) (y : α) :
    ∫ y', kerGram μ H y y' ∂μ = 0 := by
  sorry

/-- G5 (D5): `∑_{k∈J} g(·, y_k) = H v` with `v = ∑_{k∈J} H(·, y_k)` (Fubini and symmetry),
hence `‖∑_{k∈J} g(·,y_k)‖_{L²} ≤ ‖H‖_op ‖v‖_{L²}` (homogeneity of `opNormL2`; if `‖v‖₂ = 0`
then `v = 0` a.e. and `H v = 0`). -/
theorem eLpNorm_sum_kerGram_le (hH : Measurable (Function.uncurry H))
    (hs : ∀ z z', H z z' = H z' z) (B : ℝ) (hB : ∀ z y, |H z y| ≤ B) {N : ℕ}
    (J : Finset (Fin N)) (y : Fin N → α) :
    eLpNorm (fun z => ∑ k ∈ J, kerGram μ H z (y k)) 2 μ ≤
      opNormL2 μ H * eLpNorm (fun z => ∑ k ∈ J, H z (y k)) 2 μ := by
  sorry

/-- G6: the column moment of `g` is at most `‖H‖_op` times that of `H` (from G5). -/
theorem colMoment_kerGram_le (hH : Measurable (Function.uncurry H))
    (hs : ∀ z z', H z z' = H z' z) (B : ℝ) (hB : ∀ z y, |H z y| ≤ B) {N : ℕ}
    (J : Finset (Fin N)) {p : ℝ} (hp : 0 < p) :
    colMoment μ (kerGram μ H) N J p ≤ opNormL2 μ H * colMoment μ H N J p := by
  sorry

/-- G7: the column moment is non-decreasing in the exponent (Lyapunov on a probability space,
`eLpNorm_le_eLpNorm_of_exponent_le`). -/
theorem colMoment_mono (hH : Measurable (Function.uncurry H)) (N : ℕ) (J : Finset (Fin N))
    {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
    colMoment μ H N J p ≤ colMoment μ H N J q := by
  sorry

/-- G8: the column moments of a bounded kernel are finite (`Z_J ≤ N ‖H‖_∞`). -/
theorem iSup_colMoment_lt_top (hH : Measurable (Function.uncurry H)) (hsup : supNorm H < ⊤)
    (N : ℕ) {q : ℝ} (hq : 0 < q) :
    ⨆ J : Finset (Fin N), colMoment μ H N J q < ⊤ := by
  sorry

/-- G9: `‖g‖₂ ≤ ‖H‖_op ‖H‖₂` (`g(·, y') = H h_{y'}` with `h_{y'} = H(·, y')`, then Tonelli). -/
theorem HNorm2_kerGram_le (hH : Measurable (Function.uncurry H))
    (hs : ∀ z z', H z z' = H z' z) (B : ℝ) (hB : ∀ z y, |H z y| ≤ B) :
    HNorm2 μ (kerGram μ H) ≤ opNormL2 μ H * HNorm2 μ H := by
  sorry

/-- G10: `‖g‖_row ≤ ‖H‖_op ‖H‖_row` (`g(y, ·) = H h_y`, `‖h_y‖₂ = ‖H(y,·)‖₂` by symmetry). -/
theorem rowNorm_kerGram_le (hH : Measurable (Function.uncurry H))
    (hs : ∀ z z', H z z' = H z' z) (B : ℝ) (hB : ∀ z y, |H z y| ≤ B) :
    rowNorm μ (kerGram μ H) ≤ opNormL2 μ H * rowNorm μ H := by
  sorry

/-- G11: `‖g‖_∞ ≤ ‖H‖_row²` (Cauchy--Schwarz and symmetry). -/
theorem supNorm_kerGram_le (hH : Measurable (Function.uncurry H))
    (hs : ∀ z z', H z z' = H z' z) (B : ℝ) (hB : ∀ z y, |H z y| ≤ B) :
    supNorm (kerGram μ H) ≤ rowNorm μ H ^ 2 := by
  sorry

/-- D1: `Z_J² = ∑_{k∈J} g(y_k,y_k) + ∑_{j≠k∈J} g(y_j,y_k)` pointwise (expand the square under
`∫ dμ(z)`), hence `‖Z_J‖_q² ≤ ‖diag‖_{q/2} + ‖offdiag‖_{q/2}` (`eLpNorm_norm_rpow`, Minkowski
`eLpNorm_add_le` with `q/2 ≥ 1`). -/
theorem colMoment_sq_le (hH : Measurable (Function.uncurry H)) (B : ℝ)
    (hB : ∀ z y, |H z y| ≤ B) {q : ℝ} (hq : 2 ≤ q) {N : ℕ} (J : Finset (Fin N)) :
    colMoment μ H N J q ^ 2 ≤
      eLpNorm (fun y => ∑ k ∈ J, kerGram μ H (y k) (y k)) (ENNReal.ofReal (q / 2))
          (Measure.pi fun _ : Fin N => μ) +
        eLpNorm (fun y => ∑ j ∈ J, ∑ k ∈ J.erase j, kerGram μ H (y j) (y k))
          (ENNReal.ofReal (q / 2)) (Measure.pi fun _ : Fin N => μ) := by
  sorry

end Gram

/-- D2: the diagonal `∑_{k∈J} g(y_k, y_k)`, `0 ≤ g(y,y) = ‖H(y,·)‖₂² ≤ ‖H‖_row²`,
`∫ g(y,y) dμ(y) = ‖H‖₂²`: by `nonneg_sum_moment` with `r = q/2` and
`Y_k = if k ∈ J then g(y_k, y_k) else 0`. -/
theorem glz_diag_moment :
    ∃ C : ℝ, 0 < C ∧ ∀ (α : Type u) [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
      (N : ℕ) (q : ℝ) (_ : 2 ≤ q) (H : α → α → ℝ)
      (_ : Measurable (Function.uncurry H)) (_ : ∀ z z', H z z' = H z' z)
      (_ : supNorm H < ⊤) (J : Finset (Fin N)),
      eLpNorm (fun y => ∑ k ∈ J, kerGram μ H (y k) (y k)) (ENNReal.ofReal (q / 2))
          (Measure.pi fun _ : Fin N => μ) ≤
        ENNReal.ofReal C * (ENNReal.ofReal N * HNorm2 μ H ^ 2 +
          ENNReal.ofReal q * rowNorm μ H ^ 2) := by
  sorry

/-- D3a: random partition identity: each ordered pair `j ≠ k` of `J` has `j ∈ I`, `k ∉ I` for
exactly `2^{|J|-2}` subsets `I ⊆ J`. -/
theorem offdiag_eq_partition {β : Type*} (g : β → β → ℝ) {N : ℕ} (J : Finset (Fin N))
    (y : Fin N → β) :
    ∑ j ∈ J, ∑ k ∈ J.erase j, g (y j) (y k) =
      4 / 2 ^ J.card * ∑ I ∈ J.powerset, ∑ i ∈ I, ∑ k ∈ J \ I, g (y i) (y k) := by
  sorry

/-- D3b: undecoupling by random partition: by D3a, `eLpNorm_const_smul`, the triangle
inequality `eLpNorm_sum_le` (`1 ≤ p`) and `Finset.exists_max_image` over `J.powerset`. -/
theorem eLpNorm_offdiag_le_partition {β : Type*} [MeasurableSpace β] {N : ℕ}
    (ν : Measure (Fin N → β)) (g : β → β → ℝ) (hg : Measurable (Function.uncurry g))
    (J : Finset (Fin N)) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ∃ I ⊆ J, eLpNorm (fun y => ∑ j ∈ J, ∑ k ∈ J.erase j, g (y j) (y k)) p ν ≤
      4 * eLpNorm (fun y => ∑ i ∈ I, ∑ k ∈ J \ I, g (y i) (y k)) p ν := by
  sorry

/-- D4: decoupling of disjoint blocks: for disjoint `I, J`, `(y_I, y_J)` under `μ^{⊗N}` has the
law of `(x_I, w_J)` under `μ^{⊗N} ⊗ μ^{⊗N}` (the map `(x, w) ↦ (i ↦ if i ∈ I then x i else w i)`
is measure preserving: `measurePreserving_arrowProdEquivProdArrow`, `Measure.pi_map_pi`;
then `eLpNorm_comp_measurePreserving`). -/
theorem eLpNorm_disjoint_decouple (μ : Measure α) [IsProbabilityMeasure μ] (Ψ : α → α → ℝ)
    (hΨ : Measurable (Function.uncurry Ψ)) {N : ℕ} {I J : Finset (Fin N)} (hIJ : Disjoint I J)
    (p : ℝ≥0∞) :
    eLpNorm (fun y => ∑ i ∈ I, ∑ k ∈ J, Ψ (y i) (y k)) p (Measure.pi fun _ : Fin N => μ) =
      eLpNorm (fun xw : (Fin N → α) × (Fin N → α) => ∑ i ∈ I, ∑ k ∈ J, Ψ (xw.1 i) (xw.2 k)) p
        ((Measure.pi fun _ : Fin N => μ).prod (Measure.pi fun _ : Fin N => μ)) := by
  sorry

/-- Arithmetic of the step (pure `ℝ≥0∞` algebra): with `p = q/2 ≥ 2`, `glz_young_row` and
`glz_young_sup` at exponent `p`, `p ≤ q`, and `x y ≤ a²` for `x, y ≤ a`, where
`a = √N h + √q √N o + q R`. -/
theorem glz_Z_step_arith {q : ℝ} (hq : 4 ≤ q) (N : ℕ) {c2 cA cB : ℝ} (hc2 : 0 ≤ c2)
    (hcA : 0 ≤ cA) (hcB : 0 ≤ cB) (m Dg Og X Zg Φg Rg Hg M h o R : ℝ≥0∞)
    (hD1 : m ^ 2 ≤ Dg + Og)
    (hD2 : Dg ≤ ENNReal.ofReal c2 * (ENNReal.ofReal N * h ^ 2 + ENNReal.ofReal q * R ^ 2))
    (hD3 : Og ≤ 4 * X)
    (hA : X ≤ ENNReal.ofReal cA * (ENNReal.ofReal (Real.sqrt (q / 2) * Real.sqrt N) * Zg +
      ENNReal.ofReal (q / 2 * (N : ℝ) ^ (1 / (q / 2))) * Φg))
    (hZ : Zg ≤ o * M)
    (hB : Φg ≤ ENNReal.ofReal cB * (ENNReal.ofReal (Real.sqrt (q / 2) * Real.sqrt N) * Rg +
      ENNReal.ofReal (q / 2 * (N : ℝ) ^ (1 / (q / 2))) * Hg))
    (hC1 : Rg ≤ (o * R) ^ (1 - 2 / (q / 2)) * (o * h) ^ (2 / (q / 2)))
    (hC2 : Hg ≤ (R ^ 2) ^ (1 - 2 / (q / 2)) * (o * h) ^ (2 / (q / 2))) :
    m ^ 2 ≤ ENNReal.ofReal (2 * c2 + 4 * cA + 56 * cA * cB) *
      ((ENNReal.ofReal (Real.sqrt N) * h + ENNReal.ofReal (Real.sqrt q * Real.sqrt N) * o +
          ENNReal.ofReal q * R) ^ 2 +
        (ENNReal.ofReal (Real.sqrt N) * h + ENNReal.ofReal (Real.sqrt q * Real.sqrt N) * o +
          ENNReal.ofReal q * R) * M) := by
  sorry

/-- D-step (assembly, `q ≥ 4`, `p = q/2`): for every `J`,
`‖Z_J‖_q² ≤ K (a² + a sup_{J'} ‖Z_{J'}‖_q)`, `a = √N ‖H‖₂ + √q √N ‖H‖_op + q ‖H‖_row`.
Chain: `colMoment_sq_le`; `glz_diag_moment`; `eLpNorm_offdiag_le_partition` (with `g = kerGram`,
giving `I ⊆ J`); `eLpNorm_disjoint_decouple` (`I`, `J \ I`); `glz_cond_rosenthal` at `p` with
`Ω = Fin N → α`, `F z w = ∑_{k∈J\I} g(z, w_k)` (centred by G2, G4; bounded by G3); then
`Zg ≤ ‖H‖_op colMoment_H(J\I, p) ≤ ‖H‖_op colMoment_H(J\I, q) ≤ ‖H‖_op M` (G6, G7, `le_iSup`);
`glz_row_rosenthal` at `p` for `g` with `J \ I`; `glz_interp_row`, `glz_interp_sup` for `g` with
G9--G11 (monotonicity of `rpow`, exponents `≥ 0`); finally `glz_Z_step_arith`. -/
theorem glz_Z_sq_step :
    ∃ K : ℝ, 0 < K ∧ ∀ (α : Type u) [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
      (N : ℕ) (_ : 1 ≤ N) (q : ℝ) (_ : 4 ≤ q) (H : α → α → ℝ)
      (_ : Measurable (Function.uncurry H)) (_ : ∀ z z', H z z' = H z' z)
      (_ : ∀ z, ∫ z', H z z' ∂μ = 0) (_ : supNorm H < ⊤) (J : Finset (Fin N)),
      colMoment μ H N J q ^ 2 ≤ ENNReal.ofReal K *
        ((ENNReal.ofReal (Real.sqrt N) * HNorm2 μ H +
            ENNReal.ofReal (Real.sqrt q * Real.sqrt N) * opNormL2 μ H +
            ENNReal.ofReal q * rowNorm μ H) ^ 2 +
          (ENNReal.ofReal (Real.sqrt N) * HNorm2 μ H +
            ENNReal.ofReal (Real.sqrt q * Real.sqrt N) * opNormL2 μ H +
            ENNReal.ofReal q * rowNorm μ H) * ⨆ J' : Finset (Fin N), colMoment μ H N J' q) := by
  sorry

/-- Absorption (pure `ℝ≥0∞` algebra): `M := sup_i m_i < ⊤` and `m_i² ≤ K (a² + a M)` for all `i`
give `M² ≤ K (a² + a M)`, hence `M ≤ (K + 1) a` (if `M > (K+1) a` then
`M² > (K+1) a M ≥ K a M + K a²`). -/
theorem glz_absorb_arith {ι : Type*} (m : ι → ℝ≥0∞) (a : ℝ≥0∞) {K : ℝ} (hK : 0 ≤ K)
    (hM : ⨆ i, m i < ⊤) (h : ∀ i, m i ^ 2 ≤ ENNReal.ofReal K * (a ^ 2 + a * ⨆ i, m i)) :
    ⨆ i, m i ≤ ENNReal.ofReal (K + 1) * a := by
  sorry

/-- The column moment bound for `q ≥ 4` (absorption of `glz_Z_sq_step`). -/
theorem glz_Z_moment_ge4 :
    ∃ C : ℝ, 0 < C ∧ ∀ (α : Type u) [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
      (N : ℕ) (_ : 1 ≤ N) (q : ℝ) (_ : 4 ≤ q) (H : α → α → ℝ)
      (_ : Measurable (Function.uncurry H)) (_ : ∀ z z', H z z' = H z' z)
      (_ : ∀ z, ∫ z', H z z' ∂μ = 0) (_ : supNorm H < ⊤) (J : Finset (Fin N)),
      colMoment μ H N J q ≤ ENNReal.ofReal C *
        (ENNReal.ofReal (Real.sqrt N) * HNorm2 μ H +
          ENNReal.ofReal (Real.sqrt q * Real.sqrt N) * opNormL2 μ H +
          ENNReal.ofReal q * rowNorm μ H) := by
  obtain ⟨K, hK, hstep⟩ := glz_Z_sq_step.{u}
  refine ⟨K + 1, by linarith, ?_⟩
  intro α _ μ _ N hN q hq H hm hs hc hsup J
  have hfin := iSup_colMoment_lt_top μ H hm hsup N (by linarith : (0 : ℝ) < q)
  exact (le_iSup (fun J' => colMoment μ H N J' q) J).trans
    (glz_absorb_arith (fun J' => colMoment μ H N J' q) _ hK.le hfin
      (fun J' => hstep α μ N hN q hq H hm hs hc hsup J'))

/-- Arithmetic for `2 ≤ q < 4`: `√4 = 2 ≤ 2 √q` and `4 ≤ 2 q`. -/
theorem glz_Z_small_arith {q : ℝ} (hq : 2 ≤ q) (N : ℕ) {C : ℝ} (hC : 0 ≤ C) (h o R : ℝ≥0∞) :
    ENNReal.ofReal C * (ENNReal.ofReal (Real.sqrt N) * h +
        ENNReal.ofReal (Real.sqrt 4 * Real.sqrt N) * o + ENNReal.ofReal 4 * R) ≤
      ENNReal.ofReal (2 * C) * (ENNReal.ofReal (Real.sqrt N) * h +
        ENNReal.ofReal (Real.sqrt q * Real.sqrt N) * o + ENNReal.ofReal q * R) := by
  sorry

/-- Column moment bound (replaces Talagrand's inequality in [GLZ, (3.12)]): for `q ≥ 2`,
`‖Z_J‖_q ≤ C (√N ‖H‖₂ + √q √N ‖H‖_op + q ‖H‖_row)`. -/
theorem glz_Z_moment :
    ∃ C : ℝ, 0 < C ∧ ∀ (α : Type u) [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
      (N : ℕ) (_ : 1 ≤ N) (q : ℝ) (_ : 2 ≤ q) (H : α → α → ℝ)
      (_ : Measurable (Function.uncurry H)) (_ : ∀ z z', H z z' = H z' z)
      (_ : ∀ z, ∫ z', H z z' ∂μ = 0) (_ : supNorm H < ⊤) (J : Finset (Fin N)),
      colMoment μ H N J q ≤ ENNReal.ofReal C *
        (ENNReal.ofReal (Real.sqrt N) * HNorm2 μ H +
          ENNReal.ofReal (Real.sqrt q * Real.sqrt N) * opNormL2 μ H +
          ENNReal.ofReal q * rowNorm μ H) := by
  obtain ⟨C, hC, h4⟩ := glz_Z_moment_ge4.{u}
  refine ⟨2 * C, by positivity, ?_⟩
  intro α _ μ _ N hN q hq H hm hs hc hsup J
  by_cases hq4 : 4 ≤ q
  · exact (h4 α μ N hN q hq4 H hm hs hc hsup J).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith)) _)
  · exact (colMoment_mono μ H hm N J (by linarith : (0 : ℝ) < q) (by linarith : q ≤ 4)).trans
      ((h4 α μ N hN 4 le_rfl H hm hs hc hsup J).trans (glz_Z_small_arith hq N hC.le _ _ _))

end CoulombCutoff
