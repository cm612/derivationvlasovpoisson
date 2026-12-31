module

public import ChaosF.Level0.Proofs.InducedMatching
public import ChaosF.Level0.Proofs.Colour
public import ChaosF.Level0.Proofs.RowSum
public import ChaosF.MathlibImports
public import RepulsiveChaos.Blocks.Impulse
public import RepulsiveChaos.Infra.Product

@[expose] public section

/-!
# Part F, Level0: finite lemmas (row sums, colour decoupling, bisection levels, induced matchings, charges, case inequality)

Statements and docstrings VERBATIM from `harness/blueprint/lean/Level0.lean` (library split by topic).
Every theorem of this file is proved, with no `sorry` in the library: the proofs are in
this file or reduce to lemmas of the modules imported above.  7 theorems.
-/

open MeasureTheory ProbabilityTheory Set Metric
open scoped ENNReal

namespace PartF.Level0

universe u v

/-! ## 0.5  Finite lemmas -/

/-- **`row_sum_tail`** (Chernoff for `[0,1]`-valued independent sums, F116/F44 row counts):
`P(∑ X_l ≥ t) ≤ (e m / t)^t` when `∑ E X_l ≤ m` and `t ≥ e m`.
Route: `E e^{λX} ≤ 1 + (e^λ - 1) E X ≤ exp((e^λ-1) E X)` (convexity of `exp` on `[0,1]`, `Real.add_one_le_exp`),
independence (`iIndepFun.mgf_sum`), Markov for `exp(λ S)` with `e^λ = t/m` (valid since `t/m ≥ e > 1`), and
`exp(t - m - t log(t/m)) ≤ (e m/t)^t`.  About 70 lines.
Edges: `t = 0` forces `m = 0` (since `m ≥ ∑ E X ≥ 0`): the bound is `(0/0)^0 = 1`.  `m = 0`, `t > 0`: all `X_l = 0`
a.s., probability `0 = 0^t`.  `n = 0`: the sum is `0 < t` unless `t = 0` (then `1 ≤ 1`).  `t` real, not integer
(`Real.rpow`), `t ≥ e m ≥ 0`.  Hypotheses `h01` pointwise (not a.e.) to avoid measure-zero side conditions. -/
theorem row_sum_tail {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ}
    (X : Fin n → Ω → ℝ) (hm : ∀ l, Measurable (X l)) (h01 : ∀ l ω, 0 ≤ X l ω ∧ X l ω ≤ 1)
    (hind : iIndepFun X P) {m t : ℝ} (hmean : ∑ l, ∫ ω, X l ω ∂P ≤ m) (ht : Real.exp 1 * m ≤ t) :
    P {ω | t ≤ ∑ l, X l ω} ≤ ENNReal.ofReal ((Real.exp 1 * m / t) ^ t) :=
  ChaosF.Proofs.row_sum_tail_proof P X hm h01 hind hmean ht

/-- **`colour_decoupling`** (F109 M3, two colours + Jensen): `Φ` convex with `Φ 0 = 0`, `τ` a tuple of `t` labels,
`ξ` supported off `τ`.  With a uniformly random colouring `c : ι → Bool`,
`Φ(∑ ξ_v) ≤ E_c[ 1_{c ≡ true on τ} · Φ(2^{t+1} ∑_{c v = false} ξ_v) ]`.
Route: `E_c[1_A 2^{t+1} ∑_{c v = false} ξ_v] = ∑ ξ_v` because `P(A ∧ c v = false) = 2^{-(t+1)}` for `v ∉ τ`; then
`Φ(2^{-t} ȳ) ≤ 2^{-t} Φ(ȳ)` (convexity, `Φ 0 = 0`) and Jensen for the conditional law given `A` (finite
`ConvexOn.map_sum_le`).  About 60 lines.
Edges: `t = 0` (`τ = ∅`): `A` is everything, plain Jensen with `Y = 2 ∑_{c v=false} ξ_v`.  `ι = ∅`: both sides
`Φ 0 = 0`.  The hypothesis `ξ = 0` on `τ` is necessary (otherwise the identity `E[...] = ∑ ξ` fails).  `Φ` may take
negative values (only convexity and `Φ 0 = 0` are used). -/
theorem colour_decoupling {ι : Type u} [Fintype ι] [DecidableEq ι] (Φ : ℝ → ℝ)
    (hΦ : ConvexOn ℝ Set.univ Φ) (h0 : Φ 0 = 0) (τ : Finset ι) (ξ : ι → ℝ) (hξ : ∀ v ∈ τ, ξ v = 0) :
    Φ (∑ v, ξ v) ≤
      ((Fintype.card (ι → Bool) : ℝ))⁻¹ *
        ∑ c : ι → Bool, if (∀ i ∈ τ, c i = true) then
          Φ (2 ^ (τ.card + 1) * ∑ v ∈ Finset.univ.filter (fun v => c v = false), ξ v) else 0 :=
  ChaosF.Proofs.colour_decoupling_proof Φ hΦ h0 τ ξ hξ

/-- **`bisection_levels`** (F110, window of the bisection): if `v S ≤ p h²/4` and `4 v ≤ h` there is a power of two
in `[1 + S/(p h), h/v]`.
Route: `x = 1 + S/(ph) ≥ 1`, `2x ≤ 2 + h/(2v) ≤ h/v`; every interval `[x, 2x]`, `x ≥ 1`, contains a power of two
(`Nat.find` on `2^m ≥ x`, or `Real.logb`/`Nat.ceil`).  About 25 lines.  (The ledger conditions `s_*² S ≪ p h²`
and `s_*² ≪ h` give `c ≤ 1/4`, `4 v ≤ h` for `N ≥ N_0`; the constants `1/4`, `4` are the choice made here.)
Edges: `S = 0`: `m = 0`.  `p, h, v > 0` are needed (zero denominators excluded).  `4 v ≤ h` cannot be weakened to
`v ≤ h` (for `v = h` the interval is `[1+S/(ph), 1]`). **proved** -/
theorem bisection_levels {S p h v : ℝ} (hp : 0 < p) (hh : 0 < h) (hv : 0 < v) (hS : 0 ≤ S)
    (hvh : 4 * v ≤ h) (hwin : v * S ≤ p * h ^ 2 / 4) :
    ∃ m : ℕ, 1 + S / (p * h) ≤ (2 : ℝ) ^ m ∧ (2 : ℝ) ^ m ≤ h / v := by
  have hx : 1 + S / (p * h) ≤ 1 + h / (4 * v) := by
    have : S / (p * h) ≤ h / (4 * v) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  have h2x : 2 * (1 + S / (p * h)) ≤ h / v := by
    have e : h / v = 4 * (h / (4 * v)) := by field_simp
    have h4 : 1 ≤ h / (4 * v) := by rw [le_div_iff₀ (by positivity)]; linarith
    nlinarith
  have hex : ∃ m : ℕ, 1 + S / (p * h) ≤ (2 : ℝ) ^ m := by
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (1 + S / (p * h)) (by norm_num : (1 : ℝ) < 2)
    exact ⟨m, hm.le⟩
  classical
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  have h1 : (1 : ℝ) ≤ h / v := by rw [le_div_iff₀ hv]; linarith
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
  · rw [h0]; simpa using h1
  · have hlt := Nat.find_min hex (Nat.pred_lt h0.ne')
    push_neg at hlt; rw [Nat.pred_eq_sub_one] at hlt
    have : (2 : ℝ) ^ Nat.find hex = 2 * 2 ^ (Nat.find hex - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [this]; linarith

/-- **`induced_matching_colouring`** (F107 (S2), F97 `greedy_induced_matching`): in a graph of maximal degree `≤ D` a
set `E` of edges can be coloured with `2D(D+1)+1` colours so that two different edges of one colour are vertex
disjoint and no graph edge joins them (induced matching).
Route: greedy colouring of the conflict graph: `e = {i,j}` conflicts with `f` iff `f` has a vertex in
`N[i] ∪ N[j]` (at most `2(D+1)` vertices, each in at most `D` edges), so degree `≤ 2D(D+1) - 1`; choose a colour
different from all earlier conflicting edges (`Finset.exists_not_mem` on `Fin (2D(D+1)+1)`), induction on a list of
`E`.  About 100 lines.
Edges: `D = 0`: `E` must be empty (`E ⊆ G.edgeSet`), one colour.  Diagonal `s(a,a)` is not an edge of a simple graph.
`E ⊆ G.edgeSet` is necessary: for arbitrary pairs the number of edges through a vertex is unbounded. -/
theorem induced_matching_colouring {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, e ∈ G.edgeSet) (D : ℕ)
    (hdeg : ∀ v, (G.neighborFinset v).card ≤ D) :
    ∃ col : Sym2 V → Fin (2 * D * (D + 1) + 1), ∀ e ∈ E, ∀ f ∈ E, e ≠ f → col e = col f →
      ∀ x ∈ e, ∀ y ∈ f, x ≠ y ∧ ¬ G.Adj x y :=
  ChaosF.Proofs.induced_matching_colouring_proof G E hE D hdeg

/-- **`moderate_charge_sum`** (M10 charge): counts `cnt j ≤ C p D/D'_j` at the dyadic levels `D'_j = D/2^j` give
`∑_{j ≤ J} 2 D'_j cnt j ≤ 2 C p D (J+1)` (the factor `2` is absorbed in `C` in the paper).
Route: `2 D'_j cnt_j ≤ 2 D'_j C p (D/D'_j) = 2 C p D`, `Finset.sum_le_card_nsmul`.  About 15 lines.
Edges: `J = 0`: one term.  `D > 0` needed (`D/D'_j` with `D'_j = 0` would be `0` in Lean); `C, p` of any sign
(the inequality is termwise, `2 D'_j > 0`). **proved** -/
theorem moderate_charge_sum (C p D : ℝ) (hD : 0 < D) (J : ℕ) (cnt : ℕ → ℝ)
    (hcnt : ∀ j ≤ J, cnt j ≤ C * p * (D / (D / 2 ^ j))) :
    ∑ j ∈ Finset.range (J + 1), 2 * (D / 2 ^ j) * cnt j ≤ 2 * C * p * D * (J + 1) := by
  have key : ∀ j ∈ Finset.range (J + 1), 2 * (D / 2 ^ j) * cnt j ≤ 2 * C * p * D := by
    intro j hj
    have hj' : j ≤ J := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have h1 := hcnt j hj'
    have hpos : 0 < 2 * (D / 2 ^ j) := by positivity
    have e : D / (D / 2 ^ j) = 2 ^ j := by field_simp
    rw [e] at h1
    calc 2 * (D / 2 ^ j) * cnt j ≤ 2 * (D / 2 ^ j) * (C * p * 2 ^ j) := mul_le_mul_of_nonneg_left h1 hpos.le
      _ = 2 * C * p * D := by field_simp
  calc _ ≤ ∑ j ∈ Finset.range (J + 1), 2 * C * p * D := Finset.sum_le_sum key
    _ = 2 * C * p * D * (J + 1) := by simp [Finset.sum_const]; ring

/-- **`boundary_probability_le`** (F102, boundary estimate): `v³ w³ min(1, z²/v²) ≤ z² v w³`.
Route: `rcases le_total (z^2) (v^2)` and `min_eq_left/right`, `field_simp`, `nlinarith`.  5 lines.
Edges: `v = 0`: both sides `0` (`z²/0 = 0`).  `w ≥ 0` is necessary (for `w < 0` and `z > v > 0` the inequality
reverses); `v ≥ 0` is necessary (`v < 0`, `z > |v|`, `w > 0` is a counterexample).  `z` of any sign. **proved** -/
theorem boundary_probability_le (v w z : ℝ) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    v ^ 3 * w ^ 3 * min 1 (z ^ 2 / v ^ 2) ≤ z ^ 2 * v * w ^ 3 := by
  rcases hv.eq_or_lt with h | h
  · subst h; simp
  have hw3 : 0 ≤ w ^ 3 := pow_nonneg hw 3
  rcases le_total (z ^ 2) (v ^ 2) with hz | hz
  · have : z ^ 2 / v ^ 2 ≤ 1 := (div_le_one (by positivity)).2 hz
    rw [min_eq_right this]
    have : v ^ 3 * w ^ 3 * (z ^ 2 / v ^ 2) = z ^ 2 * v * w ^ 3 := by field_simp
    linarith
  · have : 1 ≤ z ^ 2 / v ^ 2 := (one_le_div (by positivity)).2 hz
    rw [min_eq_left this]
    have h1 : v ^ 3 ≤ z ^ 2 * v := by nlinarith [pow_pos h 2]
    nlinarith [mul_le_mul_of_nonneg_right h1 hw3]

/-- **`case_inequality_gg`** (F44, exact case `f+g-v ≥ ξ`): with `c = 10722/10000`, `E = 21473/10000`,
`ξ = 30/10000` and `0 ≤ f, g ≤ E`, `0 ≤ v`, `2f - g - 3v ≥ 0`, `f + g - v ≥ ξ`:
`max(2c - f, 0) - g + max(v, f - g - ξ) ≤ E - ξ`.
Route: the left side is convex piecewise linear, so its maximum on the polytope is attained at a vertex; the
ledger `check_isolated_proofs.py` (section `F44`) enumerates the vertices exactly (maximum `2.1414…` against
`E - ξ = 2.1443`, margin `2.9e-3`).  In Lean: `rcases le_total` on the three `max`es and `linarith`/`nlinarith`
(about 8 cases; 40 lines).
Edges: the constraint set is nonempty and bounded; `v = 0`, `g = 0`, `f = 0` boundary points are included.  The margin
`2.9e-3` is the slack.  **proved** (the hypotheses `0 ≤ f`, `g ≤ E`, `0 ≤ v` turn out not to be needed). -/
theorem case_inequality_gg (f g v : ℝ) (hf0 : 0 ≤ f) (hf1 : f ≤ 21473 / 10000) (hg0 : 0 ≤ g)
    (hg1 : g ≤ 21473 / 10000) (hv : 0 ≤ v) (hc1 : 0 ≤ 2 * f - g - 3 * v)
    (hc2 : 30 / 10000 ≤ f + g - v) :
    max (2 * (10722 / 10000) - f) 0 - g + max v (f - g - 30 / 10000) ≤ 21473 / 10000 - 30 / 10000 := by
  rcases le_total (2 * (10722 / 10000) - f) 0 with h1 | h1 <;>
  rcases le_total v (f - g - 30 / 10000) with h2 | h2 <;>
  simp only [max_eq_left, max_eq_right, h1, h2] <;> linarith

end PartF.Level0
