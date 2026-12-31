module

public import ChaosF.Level1.Proofs.ScalarBernstein
public import ChaosF.Level1.Proofs.CatalogueFamilyFinal
public import ChaosF.Level1.Proofs.MarkerProperties
public import ChaosF.MathlibImports
public import ChaosF.Level1.Defs
public import RepulsiveChaos.Blocks.Impulse
public import RepulsiveChaos.Infra.Product
public import RepulsiveChaos.Step.Exterior.Cover
public import RepulsiveChaos.Step.Exterior.Bernstein
public import RepulsiveChaos.Infra.Convex.DeterminantIntegrability
public import RepulsiveChaos.Blocks.MixedBounds

@[expose] public section

/-!
# Part F, Level1: 1.10-1.13: time markers, marker excess, inner current, erased-list pair counting

Statements and docstrings VERBATIM from `harness/blueprint/lean/Level1.lean` (library split by topic).
Every theorem of this file is proved, with no `sorry` in the library: the proofs are in
this file or reduce to lemmas of the modules imported above.  7 theorems.
-/

open MeasureTheory ProbabilityTheory Set Metric
open scoped ENNReal

namespace PartF.Level1

open RepulsiveChaos

universe u v

/-! ## 1.10  F97: time markers, six-label estimate, derivative bounds (L6869-7190) -/

/-- **1.10a `marker_properties`** (M0): `0 ≤ E ≤ 1`, `ω` `Cω`-Lipschitz with `0 ≤ ω ≤ 1`, `ω = 1` on `[0,3.2]`, `ω = 0` on `[3.8,∞)`, `ψ ≥ 0`, `∫ ψ = 1`, `ψ = 0` off `B(0,1/10)`, `R > 0`.
(i) if the path meets `B(0,3R)` at a time `t ∈ [a,T]` where `E t = 1` ("the plateau") then `w = 1`;
(ii) if `‖x t‖ ≥ 3.9 R` whenever `E t ≠ 0` ("avoids `4R`" on the support of `E`, with the `0.1R` jitter) then `w = 0`;
(iii) if `‖x t - x' t‖ ≤ δ` whenever `E t ≠ 0` then `|w(x) - w(x')| ≤ Cω δ/R` (`C/R`-Lipschitz in the uniform position change).
Route: `‖x + Rξ‖ ∈ [‖x‖ - R/10, ‖x‖ + R/10]`; `iSup` of a bounded nonneg family (`ciSup_le`, `le_ciSup`); `|sup f - sup g| ≤ sup |f - g|` (`abs_ciSup_sub_ciSup_le`-type), `∫ ψ = 1`.  About 70 lines.
Edges: `T < a` (empty index: `iSup = 0`, `w = 0`: (i) is then vacuous, (ii),(iii) hold); `ψ` not integrable is excluded by `∫ ψ = 1` (a nonintegrable `ψ` has Bochner integral `0 ≠ 1`); the junk value of `⨆` over an unbounded family is avoided: all values lie in `[0,1]`;
`R = 0` excluded.  Compare the paper: "w = 1 if the paths meet `3R`", "w = 0 if they avoid `4R`": with a jitter radius `1/10` and `ω = 0` from `3.8`, the exact threshold is `3.9R`; this is a stricter reading of the paper's "`4R`" and costs nothing.
Correction (chief, 2026-12-24): `0 ≤ δ` added in (iii); if `E = 0` on `[a,T]` the hypothesis on `δ` is void and the bound is false for `δ < 0`.
INSTANCE: `E = E_s` (outer: `φ((t-s)/h')`, inner: indicator of the preceding inner step).  [R] (`iSup` bookkeeping) -/
theorem marker_properties {R Cω : ℝ} (hR : 0 < R) (E : ℝ → ℝ) (hE : ∀ t, 0 ≤ E t ∧ E t ≤ 1) (ω : ℝ → ℝ)
    (hω : ∀ r, 0 ≤ ω r ∧ ω r ≤ 1) (hω1 : ∀ r, 0 ≤ r → r ≤ 3.2 → ω r = 1) (hω0 : ∀ r, 3.8 ≤ r → ω r = 0)
    (hωL : LipschitzWith (Real.toNNReal Cω) ω) (ψ : Pos → ℝ) (hψ0 : ∀ ξ, 0 ≤ ψ ξ) (hψs : ∀ ξ, 1 / 10 < ‖ξ‖ → ψ ξ = 0)
    (hψ1 : ∫ ξ, ψ ξ = 1) (a T : ℝ) (x x' : ℝ → Pos) :
    (((∃ t ∈ Icc a T, E t = 1 ∧ ‖x t‖ ≤ 3 * R) → markerW E x R ω ψ a T = 1) ∧
      ((∀ t ∈ Icc a T, E t ≠ 0 → 3.9 * R ≤ ‖x t‖) → markerW E x R ω ψ a T = 0) ∧
      ∀ δ : ℝ, 0 ≤ δ → (∀ t ∈ Icc a T, E t ≠ 0 → ‖x t - x' t‖ ≤ δ) →
        |markerW E x R ω ψ a T - markerW E x' R ω ψ a T| ≤ Cω * δ / R) :=
  ChaosF.Proofs.marker_properties_proof hR E hE ω hω hω1 hω0 hωL ψ hψ0 hψs hψ1 a T x x'

/-- **1.10b `prod_one_sub_diff_le`** (M0, "`|d^a(E_a) - d^a(I)| ≲_L 1/J_t` by the degree bound"): for `w, w' ∈ [0,1]` on a finite set `s`:
`|∏_{k∈s}(1 - w k) - ∏_{k∈s}(1 - w' k)| ≤ Σ_{k∈s} |w k - w' k|` (so the change of `d_ij = ∏_{k≠i,j}(1-w_ik)(1-w_jk)` is at most the sum of the changes of the `w`, and
only the `O_L(1)` indices `k` with `w_ik` or `w'_ik` non-zero count: the degree bound).  Route: induction on `s` with `|ab - a'b'| ≤ |a-a'| + |b-b'|` for `a,a',b,b' ∈ [0,1]`.  15 lines.
Edges: `s = ∅` (`0 ≤ 0`); the hypotheses `0 ≤ w, w' ≤ 1` are necessary (for `w = 2`, `w' = 0`, `s` a singleton the left side is `2 > |2 - 0|`? equal; for two factors `(1-2)(1-2) = 1` vs `1·1`: `0 ≤ 4`, still true; the real obstruction is `w = 3`, two factors: `4` vs `1`, `|...| = 3 ≤ 6`;
the claim is kept with `[0,1]` as in the paper).  **proved** below, by induction on `s`. -/
theorem prod_one_sub_diff_le {ι : Type*} (s : Finset ι) (w w' : ι → ℝ) (hw : ∀ k, 0 ≤ w k ∧ w k ≤ 1)
    (hw' : ∀ k, 0 ≤ w' k ∧ w' k ≤ 1) :
    |∏ k ∈ s, (1 - w k) - ∏ k ∈ s, (1 - w' k)| ≤ ∑ k ∈ s, |w k - w' k| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    have hP : 0 ≤ ∏ k ∈ s, (1 - w k) ∧ ∏ k ∈ s, (1 - w k) ≤ 1 :=
      ⟨Finset.prod_nonneg (fun k _ => by linarith [(hw k).2]),
        Finset.prod_le_one₀ (fun k _ => by linarith [(hw k).2]) (fun k _ => by linarith [(hw k).1])⟩
    have hP' : 0 ≤ ∏ k ∈ s, (1 - w' k) ∧ ∏ k ∈ s, (1 - w' k) ≤ 1 :=
      ⟨Finset.prod_nonneg (fun k _ => by linarith [(hw' k).2]),
        Finset.prod_le_one₀ (fun k _ => by linarith [(hw' k).2]) (fun k _ => by linarith [(hw' k).1])⟩
    set P := ∏ k ∈ s, (1 - w k)
    set P' := ∏ k ∈ s, (1 - w' k)
    have h1 : (1 - w a) * P - (1 - w' a) * P' = (1 - w a) * (P - P') + (w' a - w a) * P' := by ring
    have h2 : |(1 - w a) * (P - P')| ≤ |P - P'| := by
      rw [abs_mul]
      have : |1 - w a| ≤ 1 := by rw [abs_le]; constructor <;> linarith [(hw a).1, (hw a).2]
      nlinarith [abs_nonneg (P - P'), abs_nonneg (1 - w a)]
    have h3 : |(w' a - w a) * P'| ≤ |w a - w' a| := by
      rw [abs_mul, abs_sub_comm]
      have : |P'| ≤ 1 := by rw [abs_of_nonneg hP'.1]; exact hP'.2
      nlinarith [abs_nonneg (w a - w' a), abs_nonneg P']
    calc |(1 - w a) * P - (1 - w' a) * P'| = |(1 - w a) * (P - P') + (w' a - w a) * P'| := by rw [h1]
      _ ≤ |(1 - w a) * (P - P')| + |(w' a - w a) * P'| := abs_add_le _ _
      _ ≤ |P - P'| + |w a - w' a| := add_le_add h2 h3
      _ ≤ |w a - w' a| + ∑ k ∈ s, |w k - w' k| := by linarith [ih]

/-! ## 1.11  F104: marker excess at a restart (L8079-8347) -/

/-- **1.11 `marker_excess_cost`** (K1, "a change of the factor for `(i,k)` costs `O_L(h'(δ_i + δ_k)/R)`", L8100-8140).  Two time profiles `E, E'` (the markers of the two arrays `s, s'`) and the same paths displaced by `δ_i + δ_k` in the uniform sense on the support: by 1.10a (iii)
`|w - w'| ≤ Cω(δ_i+δ_k)/R` for each of the `≤ deg` partners `k` with a nonzero marker in either version, and by 1.10b `|d - d'| ≤ Σ_k (|w_ik - w'_ik| + |w_jk - w'_jk|)`.  Stated in the form of the algebraic consequence: for `w, w' ∈ [0,1]` with
`w k = w' k = 0` off a finset `s` of at most `deg` indices and `|w k - w' k| ≤ η` on it, `|∏_{k}(1 - w k) - ∏_k (1 - w' k)| ≤ deg · η`.
Route: 1.10b and `Finset.sum_le_card_nsmul`.  3 lines.  INSTANCE: `η = Cω(δ_i+δ_k)/R = O_L(h'/τ)` (the displacement of the paths changes by `h'`-scale amounts, `h'/τ` after `δ ≤ h'`).
The exact identity (K2) `x^{s'}_ik - x^s_ik = ∫_s^{s'}(t-u)(F - E^s) du + ∫_{s'}^t (t-u)(E^{s'} - E^s) du` is Level 0 `ref_position_difference` (already stated); (K3) is the sum of the displayed terms and the scale rows (Certificates `F97F104`).
Edges: `deg = 0` (`s = ∅`: both products are `1`... the empty product, difference `0`); `η ≥ 0`.  **proved** (from 1.10b) -/
theorem marker_excess_cost {ι : Type*} (s : Finset ι) (w w' : ι → ℝ) (hw : ∀ k, 0 ≤ w k ∧ w k ≤ 1)
    (hw' : ∀ k, 0 ≤ w' k ∧ w' k ≤ 1) {η : ℝ} (hη : ∀ k ∈ s, |w k - w' k| ≤ η) :
    |∏ k ∈ s, (1 - w k) - ∏ k ∈ s, (1 - w' k)| ≤ s.card * η := by
  calc _ ≤ ∑ k ∈ s, |w k - w' k| := prod_one_sub_diff_le s w w' hw hw'
    _ ≤ ∑ k ∈ s, η := Finset.sum_le_sum hη
    _ = s.card * η := by simp

/-- **1.13a `factorial_tail_arith`** (end of W2: `m^b/b! ≤ (e m/b)^b ≤ e^{-b}` when `e² m ≤ b`).  From `b^b/b! ≤ e^b` (`Real.pow_div_factorial_le_exp`).
Edges: `b ≥ 1` (for `b = 0` the right side `1` is still `≥ 1`, but `e² m ≤ 0` forces `m = 0`, true too; kept `1 ≤ b`); `m ≥ 0`.  **proved** -/
theorem factorial_tail_arith {m : ℝ} {b : ℕ} (hm : 0 ≤ m) (hb : 1 ≤ b) (h : Real.exp 2 * m ≤ b) :
    m ^ b / (b.factorial : ℝ) ≤ Real.exp (-(b : ℝ)) := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have hf : (0 : ℝ) < b.factorial := by exact_mod_cast Nat.factorial_pos b
  have h1 : (b : ℝ) ^ b / b.factorial ≤ Real.exp b := Real.pow_div_factorial_le_exp _ hb0.le b
  have h2 : m ≤ Real.exp (-2) * b := by
    have e1 : Real.exp (-2) * Real.exp 2 = 1 := by rw [← Real.exp_add]; simp
    have := mul_le_mul_of_nonneg_left h (Real.exp_pos (-2)).le
    calc m = Real.exp (-2) * (Real.exp 2 * m) := by rw [← mul_assoc, e1, one_mul]
      _ ≤ Real.exp (-2) * b := this
  have h3 : m ^ b ≤ (Real.exp (-2) * b) ^ b := pow_le_pow_left₀ hm h2 b
  have h4 : m ^ b / b.factorial ≤ (Real.exp (-2) * b) ^ b / b.factorial :=
    div_le_div_of_nonneg_right h3 hf.le
  have h5 : (Real.exp (-2) * b) ^ b / b.factorial = Real.exp (-2 * b) * ((b : ℝ) ^ b / b.factorial) := by
    rw [mul_pow, ← Real.exp_natCast_mul]; push_cast; ring_nf
  calc m ^ b / b.factorial ≤ _ := h4
    _ = _ := h5
    _ ≤ Real.exp (-2 * b) * Real.exp b := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = Real.exp (-(b : ℝ)) := by rw [← Real.exp_add]; ring_nf

/-! ## 1.12  F112: inner current term (L9657-9880) -/

/-- **1.12 `scalar_bernstein_independent`** (F3, "Bernstein at confidence `p_+L^C`": the sum of the conditionally independent edge differences).  ABSTRACTED: after freezing the coarse marks and the shifts, the differences
`Y_e = J_ij(…) Δ_ij` are independent functions of one free endpoint mark each (`Y e` of the `e`-th coordinate), `|Y_e - E Y_e| ≤ c` (the cap `C_L s_*² / C_L M Δ_c`), `Σ Var ≤ V` (the variance `M Δ_c · B Σ J Δ`), and the paper's output is
`P(|Σ Y - Σ E Y| ≥ √(2Vt) + c t/3) ≤ 2 e^{-t}`.  The remaining claims of 1.12 are tuple counts, i.e. `grid_tuple_count` (1.6a) with the rows `W^z_ij B^c_ik` (`tree_row_probability`, 1.8) and the scale rows `F112` of `Certificates.lean`.
Route: Bernstein for independent bounded variables (Mathlib has no Bernstein inequality: reuse the proof of Part D `fibre_signed_vector` (Step/Exterior/Bernstein.lean), which is the vector case with `k`-fibre; the scalar case is `d = 1` there), applied to `±Y`.  About 60 lines using D.
Edges: `n = 0` (`Σ = 0`, event empty for `t > 0`; for `t = 0` the threshold is `0` and `0 < 0` is false: the statement uses `<` so the event is empty); `t < 0` excluded; `V` must dominate the variances (a hypothesis, junk-free since `Y` bounded hence integrable);
`c ≥ 0`.  INSTANCE: `n = |E|` free endpoints, `t = L² log N`. [R] (`fibre_signed_vector` signature adaptation). -/
theorem scalar_bernstein_independent {α : Type u} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] {n : ℕ}
    (Y : Fin n → α → ℝ) (hY : ∀ e, Measurable (Y e)) {c V t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t)
    (hcap : ∀ e z, |Y e z - ∫ z', Y e z' ∂μ| ≤ c)
    (hV : ∑ e, ∫ z, (Y e z - ∫ z', Y e z' ∂μ) ^ 2 ∂μ ≤ V) :
    (Measure.pi fun _ : Fin n => μ)
        {ω | Real.sqrt (2 * V * t) + c * t / 3 < |∑ e, Y e (ω e) - ∑ e, ∫ z', Y e z' ∂μ|} ≤
      ENNReal.ofReal (2 * Real.exp (-t)) :=
  ChaosF.Proofs.scalar_bernstein_independent_proof μ Y hY hc ht hcap hV

/-! ## 1.13  F118: erased-list pair counting (L10446-10519) -/

/-- **1.13b `catalogue_family_tail`** (W2, W3: T2 plus the union over the prescribed grid family).  `F` is a finite family of grid-rounded catalogues (prescribed before the marks, `|F| ≤ exp(C ℓ₀ log N)`), for each `c ∈ F` and each tuple index `a`
(a label for W2; the launch group of a target, of size `≤ m_0`, for W3: the tuple is the group, Level 2) an event `W c a` depending on the marks of `support c a` only.  If for every `c` the mean `Σ_a P(W c a) ≤ m` with `e² m ≤ b`, then
`P(∃ c ∈ F, ∃ b pairwise disjoint witnessed tuples) ≤ |F| e^{-b}`.
Route: Level 0 `disjoint_witness_tail` (T2) for each `c`, `factorial_tail_arith`, `measure_iUnion_fintype_le`.  About 20 lines.  **This statement restates T2 inside a union; its proof is `ChaosF.Proofs.catalogue_family_tail_final`, which is proved.**
Edges: `F = ∅` (probability `0`); `b = 0` excluded by `1 ≤ b` (for `b = 0` the event is everything and the bound `|F|` is false when `|F| = 0`... the event is then empty, and when `|F| ≥ 1` bound `≥ 1`: true; kept `1 ≤ b` for `factorial_tail_arith`);
`support c a = ∅` allowed; the realised catalogue belongs to `F` only after rounding (Level 2: rounding error `≤ N^{-C}` below the mesh).  ABSTRACTED: the events `E_i(c)` (path of `i` visits `c` twice) are not defined here; the mean `m ≤ p N^{-c₀}` is a certificate row (`F118` rows of `Certificates.lean`).
W1 (existence of the catalogue) is `random_subset_hits` (1.4a) with `π = ρ_Q`, `A r, B r` = the first and the last quarter of the partner pairs of the target `r`. [R] (the family must be independent of the marks) -/
theorem catalogue_family_tail {α : Type u} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] {N : ℕ}
    {Fam : Type} [Fintype Fam] {ι : Type v} [Fintype ι] (support : Fam → ι → Finset (Fin N))
    (W : Fam → ι → Set (Fin N → α)) (hW : ∀ c a, MeasurableSet (W c a))
    (hdep : ∀ c a (Z Z' : Fin N → α), (∀ i ∈ support c a, Z i = Z' i) → (Z ∈ W c a ↔ Z' ∈ W c a))
    {m : ℝ} {b : ℕ} (hb : 1 ≤ b) (hmean : ∀ c, ∑ a, ((Measure.pi fun _ : Fin N => μ) (W c a)).toReal ≤ m)
    (hmb : Real.exp 2 * m ≤ b) :
    (Measure.pi fun _ : Fin N => μ)
        {Z | ∃ c : Fam, ∃ s : Finset ι, s.card = b ∧ (s : Set ι).PairwiseDisjoint (support c) ∧ ∀ a ∈ s, Z ∈ W c a} ≤
      ENNReal.ofReal ((Fintype.card Fam : ℝ) * Real.exp (-(b : ℝ))) :=
  ChaosF.Proofs.catalogue_family_tail_final μ support W hW hdep hb hmean hmb

/-- **1.13c `family_union_exponent`** (end of W2): `|F| ≤ exp(A)` and `b ≥ A + a log N` give `|F| e^{-b} ≤ N^{-a}`.  With `A = C ℓ₀ log N` (`ℓ₀ ≤ p N^{-c₂}`), `b = ⌈p/L^{1/2}⌉`: `b ≥ A + a log N` for large `N`
(certificate row `F118`).  Edges: `N > 0` (for `N = 0`, `log 0 = 0` and `0^{-a} = 0 ^ (-a)` is junk: excluded).  **proved** -/
theorem family_union_exponent {Fcard A b a N : ℝ} (hN : 0 < N) (hF : Fcard ≤ Real.exp A) (hF0 : 0 ≤ Fcard)
    (hb : A + a * Real.log N ≤ b) : Fcard * Real.exp (-b) ≤ N ^ (-a) := by
  have h1 : Fcard * Real.exp (-b) ≤ Real.exp A * Real.exp (-b) :=
    mul_le_mul_of_nonneg_right hF (Real.exp_pos _).le
  have h2 : Real.exp A * Real.exp (-b) ≤ Real.exp (-(a * Real.log N)) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.2; linarith
  have h3 : N ^ (-a) = Real.exp (-(a * Real.log N)) := by
    rw [Real.rpow_def_of_pos hN]; ring_nf
  linarith

end PartF.Level1
