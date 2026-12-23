import VPFPChaos.Stops.Mesh
import VPFPChaos.Stops.ExitTools
import VPFPChaos.Stops.ExitClock
import VPFPChaos.Stops.Potential
import VPFPChaos.Stops.RelabelAlg
import VPFPChaos.Stops.Relabel
import VPFPChaos.Stops.Reductions
import VPFPChaos.Stops.Initial
import VPFPChaos.Stops.ExitMass

/-!
# Decomposition of `exit_Q` (plan for haikuC26; every lemma has a statement that compiles; the final theorem is proved from them)

Statement: `harness/blueprint/lean/Stops.lean` line 346; proof idea `harness/blueprint/STOPS.md` section X2.
Everything below lives in `namespace VPFPChaos.Stops`; `D : ExitData I`; `L = Lg N = log N`, `R = Rr N = N^{-13/20}`, `D_N = Dd N = N^{-3/8}`,
`Qf N r = (r ∨ D_N)^{-2}`, `Qi G N z i = N⁻¹ ∑_j Qf N (rd (z i).1 (z j).1)` (the sum includes `j = i`).

## Points settled (answers to the five questions)

1. **Matching, partner, big distances** (`exitQ_row_lower`).  At a mesh point before `ζ_1` the configuration is `Good`, so (4th clause) no label has two
   neighbours `≠ i` within `R`: `Matched`.  For fixed `i` split the row `N⁻¹ ∑_j Qf(r_ij)` into three classes
   * `r_ij ≤ R`: the term `j = i` and at most one partner: at most **2 terms**, each `≤ N⁻¹ Qf ≤ N⁻¹ D_N^{-2} = N⁻¹ N^{3/4} = N^{-1/4}` (this is the paper's treatment:
     `Q ≤ D^{-2}` because of `r ∨ D`; the partner term is *not* small in `Q` but it is small after dividing by `N`);
   * `R < r_ij ≤ 1`: these are the kept terms `qrow i j := N⁻¹ Qf(r_ij) 1_{R<r_ij≤1}`;
   * `r_ij > 1`: `Qf ≤ r^{-2} ≤ 1`, so at most `N` terms of size `≤ N⁻¹`: total `≤ 1`.
   Hence `Qi ≤ 1 + 2N^{-1/4} + ∑_j qrow i j`, i.e. `∑_j qrow ≥ A/4 - 1 - 2N^{-1/4} ≥ A/4 - 2` for `2N^{-1/4} ≤ 1`.
   Note that the kept weight `qrow` *vanishes* for `j = i` and for the partner (both have `r ≤ R`), so they need not be put in the exclusion lists.
2. **Exclusion lists** (`exitQ_exclusion`, `exitQ_greedy`).  `E(pre) := nearSet z pre := {j | ∃ a ∈ pre, rd (z a).1 (z j).1 ≤ R}` as a `Finset (Fin N)`
   (it contains the elements of `pre` themselves, since `rd x x = 0 ≤ R`, and their partners).  By `Matched` each `{j | rd(z a, z j) ≤ R}` has `≤ 2` elements,
   each with `qrow ≤ N^{-1/4}`, so `∑_{j ∈ E(pre)} qrow ≤ 2 |pre| N^{-1/4} ≤ η := 2 l N^{-1/4}` for `|pre| < l`.  `η ≤ ∑ qrow` and `∑ qrow - η ≥ A/4 - 2 - 1 ≥ A/8` (for `A ≥ 32`,
   `η ≤ 1`).  `ordered_sum_lower` (with `E := nearSet z`) gives `(A/8)^l ≤ ∑_{tup} (if valid then ∏ qrow else 0)`.  A valid tuple is separated: `r_{j_s j_s'} > R` for `s < s'` because
   `j_s' ∉ nearSet (take s' tup) ∋ j_s`-neighbourhood, and `r_{i j_s} > R` when the product is nonzero (`qrow ≠ 0`).
3. **Choice of `l`** (`lCeil N := ⌈L⌉₊`, `L ≤ l < L + 1`; `k = l + 1`).  `k ≤ N` is *not* needed as a hypothesis: `dual_relabel` derives it from injectivity of `ι`; a non-injective
   `ι = cons i tup` makes the separated indicator vanish (`rd x x = 0 ≤ R`), so `E[...] = 0`.  `dual_free_bound` (through `E_indicator_Aset`, which supplies the factor `1_{Aset}`, as in `pair_bound`)
   is applied with `S := sepSet ∩ Aset`, `B := 1`: `potential_separated` gives `B ≤ k²(c/(N R) + C_g/N) ≤ (L+2)²(c N^{-7/20} + C_g/N) ≤ 1` for `N ≥ N_0`
   (`exitQ_potential_small`), so `exp(l0 B/256) ≤ exp(l0/256)`: a constant that depends on `l0` only (no `≤ 2` needed).
4. **k-particle integral** (`freeW_star_integral`, to be agreed with haikuC26, statement below).  With `φ_Q r := 1_{r ≤ 1} r^{-512/255}` (`= radPow (512/255) 1`, finite integral since `512/255 < 3`)
   and `starH^{256/255} ≤ ∏_s φ_Q(r_{0,s+1})` on the separated set (`Qf ≤ r^{-2}` for `r > 0`):
   `∫ starH^{p'} freeW ≤ K · a^l` with `K = (∫ω^{-1/255})(∫q_v)`, `a = (latticeC ∫φ_Q) (∫ q_v)` depend on `l0` only.
5. **Constants** (`exitQ_const_pack`, `exitQ_one_tuple`).  `C1 := max 1 (C0^{1/256}) · max 1 (exp(l0/256)) · max 1 K · max 1 a` depends on `(l0, C0, I)` only, *not* on `A, M, T, N, l`.  The
   per-label bound is `E_t[1_{Qi ≥ A/4}] ≤ C1 (8 C1/A)^l` (the factors `N^{-l}` from `qrow` and the `N^l` tuples cancel exactly).  With `A ≥ A1 := max 32 (8 C1 e^8)`:
   `(8C1/A)^l ≤ e^{-8l} ≤ e^{-8L} = N^{-8}` (`exitQ_geom_decay`); the union over `N` labels and `≤ T0/δ + 1 ≈ 10 T0 M √L N^{13/20}` mesh points costs `N^{1+13/20+o(1)}`, and
   `N^{1 + 7/10 - 8} ≤ N^{-5}` (`exitQ_arith`).  `A` enters only through `(8C1/A)^l`, `M, T0` only through the mesh count: `A1` depends on `(l0, C0)` (and `I`).

## Differences from the paper / blueprint

* `E(pre)` is `nearSet` (neighbours within `R` of the earlier choices) instead of "earlier choices and their partners and `{i, partner(i)}`": same set up to the points `i`, `partner(i)`, which carry no weight.
* The zero-time term: `exitMass_mesh` has `ν{Ex u u.1}` *without* `¬Disc`; we use `Ex' := BadQ ∧ ¬Disc(u.1)` (`exitQ_exitMass_zero`, uses `Zr 0 p = p.1.1`) whose time-zero set is empty when `A0 < A`.
* `η ≤ 1` and `2 N^{-1/4} ≤ 1` are used instead of `η = o(1)`; `A ≥ 32` instead of `A ≥ 16` (room for `A/4 - 2 - η ≥ A/8`).

## Library names used (all checked by `#check`)

`exitMass_mesh` (ExitMass), `exitQ_mesh`, `Qf_move`, `ordered_sum_lower` (Mesh), `dual_free_bound` (Relabel), `E_indicator_Aset`, `omegaWt`, `qv`, `omegaWt_lintegral_lt_top`, `qv_lintegral_lt_top`,
`lattice_exp_tsum_lt_top`, `one_le_latticeC`, `torus_one_particle`, `whole_one_particle`, `radPow`, `radPow_lintegral_lt_top` (ExitTools), `potential_separated` (Potential), `good_of_lt_zeta1` (Hierarchy.Stop),
`rd_self`, `rd_comm`, `rd_nonneg`, `Rr_pos_aux`, `Dd_pos`, `Qf_eq` (Hierarchy), `measurableSet_BadQ`, `measurableSet_Disc`, `measurableSet_Aset`, `measurable_z1`, `measurable_surv` (Defs), `surv_antitone` (ExitMass),
`Real.log_le_rpow_div`, `lintegral_finsetSum`, `lintegral_const_mul'`, `ENNReal.prod_rpow_of_nonneg`, `ENNReal.ofReal_prod_of_nonneg`, `Finset.prod_ite_zero`, `Fin.consEquiv`.
-/

open VPFPChaos VPFPChaos.Hierarchy VPFPChaos.Dynkin CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
open Classical

namespace VPFPChaos.Stops

variable {I : Interaction}

/-! ## 0. Definitions of the plan -/

/-- `l = ⌈L⌉`, the number of ordered neighbours. -/
noncomputable def lCeil (N : ℕ) : ℕ := ⌈Lg N⌉₊

/-- The lattice constant of `torus_one_particle` (`≥ 1`, `one_le_latticeC`). -/
noncomputable def latticeC : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (2 / 255)) * ∑' n : latticeSub, ENNReal.ofReal (Real.exp (-‖(n : Pos)‖ / 255))

/-- `φ_Q r = 1_{r ≤ 1} r^{-512/255}` (`= radPow (512/255) 1` after composing with the norm; `512/255 = 2 p'`). -/
noncomputable def phiQ (r : ℝ) : ℝ≥0∞ := if r ≤ 1 then ENNReal.ofReal (r ^ (-(512 / 255 : ℝ))) else 0

/-- The kept row weight `qrow i j = N⁻¹ Qf(r_ij) 1_{R < r_ij ≤ 1}` (it vanishes for `j = i` and for the partner of `i`). -/
noncomputable def qrow (G : Geometry) (N : ℕ) (z : Config N) (i j : Fin N) : ℝ :=
  if Rr N < rd G (z i).1 (z j).1 ∧ rd G (z i).1 (z j).1 ≤ 1 then (N : ℝ)⁻¹ * Qf N (rd G (z i).1 (z j).1) else 0

/-- The exclusion list `E(pre)`: the labels within `R` of an earlier choice (it contains the earlier choices). -/
noncomputable def nearSet (G : Geometry) (N : ℕ) (z : Config N) (pre : List (Fin N)) : Finset (Fin N) :=
  Finset.univ.filter fun j => ∃ a ∈ pre, rd G (z a).1 (z j).1 ≤ Rr N

/-- Matching: no label has two distinct other neighbours within `R` (the fourth clause of `Good`). -/
def Matched (G : Geometry) (N : ℕ) (z : Config N) : Prop :=
  ∀ i j j', j ≠ i → j' ≠ i → j ≠ j' → ¬ (rd G (z i).1 (z j).1 ≤ Rr N ∧ rd G (z i).1 (z j').1 ≤ Rr N)

/-- `R`-separated configurations of `k` points. -/
def sepSet (G : Geometry) (N k : ℕ) : Set (Fin k → Phase) :=
  {w | ∀ a b, a ≠ b → Rr N < rd G (w a).1 (w b).1}

/-- The function `h` of the dual bound: `i` is the origin `w 0`, the neighbours are `w 1, …, w l`:
`h w = 1_{sep} ∏_s Qf(r_{0,s}) 1_{r_{0,s} ≤ 1}` (translation invariant). -/
noncomputable def starH (G : Geometry) (N l : ℕ) : (Fin (l + 1) → Phase) → ℝ≥0∞ :=
  (sepSet G N (l + 1)).indicator fun w =>
    ∏ s : Fin l, (if rd G (w 0).1 (w s.succ).1 ≤ 1 then ENNReal.ofReal (Qf N (rd G (w 0).1 (w s.succ).1)) else 0)

/-! ## 1. Pure scale facts (about 15-30 lines each) -/

/-- `Qf ≤ D_N^{-2} = N^{3/4}`, hence `N⁻¹ Qf ≤ N^{-1/4}`. *Proof:* `Qf_eq`, `max r D ≥ D`, `D = N^{-3/8}`, `rpow` algebra. -/
theorem exitQ_Qf_div_le (N : ℕ) [NeZero N] (r : ℝ) : (N : ℝ)⁻¹ * Qf N r ≤ (N : ℝ) ^ (-(1 / 4 : ℝ)) := by sorry

/-- `Qf N r ≤ 1` for `r > 1`, and `Qf N r ≤ r^{-2}` for `r > 0` (`max r D ≥ r`). -/
theorem exitQ_Qf_le_rpow (N : ℕ) [NeZero N] {r : ℝ} (hr : 0 < r) : Qf N r ≤ r ^ (-(2 : ℝ)) := by sorry

theorem exitQ_Qf_le_one (N : ℕ) [NeZero N] {r : ℝ} (hr : 1 < r) : Qf N r ≤ 1 := by sorry

/-- Thresholds in `N` (asymptotics `(log N + 1) N^{-1/4} → 0`; use `Real.log_le_rpow_div` with `ε = 1/8`):
`2 N^{-1/4} ≤ 1` and `η := 2 l N^{-1/4} ≤ 1` for `l = ⌈L⌉`. -/
theorem exitQ_small_N : ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → 2 ≤ N ∧ 2 * (N : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 ∧
    2 * (lCeil N : ℝ) * (N : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 := by sorry

theorem lCeil_bounds (N : ℕ) (hN : 2 ≤ N) : Lg N ≤ (lCeil N : ℝ) ∧ (lCeil N : ℝ) < Lg N + 1 := by sorry

/-- **The potential on separated configurations is `≤ 1`** for `k ≤ L + 2` points: `potential_separated` and
`(L+2)² (c/(N R) + C_g/N) = (L+2)² (c N^{-7/20} + C_g N^{-1}) → 0`. -/
theorem exitQ_potential_small (I : Interaction) : ∃ N0 : ℕ, ∀ (N : ℕ) [NeZero N], N0 ≤ N → ∀ k : ℕ, (k : ℝ) ≤ Lg N + 2 →
    ∀ z : Fin k → Phase, (∀ i j, i ≠ j → Rr N < rd I.geom (z i).1 (z j).1) →
      -(2 / (N : ℝ)) * ∑ i, ∑ j, (if i < j then I.g ((z i).1 - (z j).1) else 0) ≤ 1 := by sorry

/-! ## 2. One configuration (pure algebra, no probability) -/

/-- `near_card`: under matching each ball `{j | r_aj ≤ R}` has at most two elements (`a` and its partner). -/
theorem exitQ_near_card (G : Geometry) (N : ℕ) (z : Config N) (hm : Matched G N z) (a : Fin N) :
    (Finset.univ.filter fun j => rd G (z a).1 (z j).1 ≤ Rr N).card ≤ 2 := by sorry

/-- **Row lower bound** (point 1): `Qi ≤ 1 + 2 N^{-1/4} + ∑_j qrow i j` under matching.
*Proof:* `N⁻¹ Qf(r_ij) ≤ qrow i j + [r_ij ≤ R] N^{-1/4} + [1 < r_ij] N⁻¹`, sum over `j`, `exitQ_near_card`, `exitQ_Qf_div_le`, `exitQ_Qf_le_one`. -/
theorem exitQ_row_lower (G : Geometry) (N : ℕ) [NeZero N] (z : Config N) (hm : Matched G N z) (i : Fin N) :
    Qi G N z i ≤ 1 + 2 * (N : ℝ) ^ (-(1 / 4 : ℝ)) + ∑ j, qrow G N z i j := by sorry

theorem qrow_nonneg (G : Geometry) (N : ℕ) [NeZero N] (z : Config N) (i j : Fin N) : 0 ≤ qrow G N z i j := by sorry

theorem qrow_le (G : Geometry) (N : ℕ) [NeZero N] (z : Config N) (i j : Fin N) :
    qrow G N z i j ≤ (N : ℝ) ^ (-(1 / 4 : ℝ)) := by sorry

/-- **Excluded mass** (point 2): `∑_{j ∈ nearSet pre} qrow i j ≤ 2 |pre| N^{-1/4}`.
*Proof:* `nearSet ⊆ ⋃_{a ∈ pre} ball a`, `card ≤ 2 |pre|` (`exitQ_near_card`, `Finset.card_biUnion_le`), `Finset.sum_le_card_nsmul`, `qrow_le`. -/
theorem exitQ_exclusion (G : Geometry) (N : ℕ) [NeZero N] (z : Config N) (hm : Matched G N z) (i : Fin N)
    (pre : List (Fin N)) : ∑ j ∈ nearSet G N z pre, qrow G N z i j ≤ 2 * (pre.length : ℝ) * (N : ℝ) ^ (-(1 / 4 : ℝ)) := by sorry

/-- **Greedy ordered choices** (point 2, `ordered_sum_lower` with `E := nearSet`, `η = 2 l N^{-1/4}`). -/
theorem exitQ_greedy (G : Geometry) (N : ℕ) [NeZero N] (z : Config N) (hm : Matched G N z) (i : Fin N) (A : ℝ) (hA : 32 ≤ A)
    (hQ : A / 4 ≤ Qi G N z i) (l : ℕ) (hN14 : 2 * (N : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1)
    (hη : 2 * (l : ℝ) * (N : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1) :
    (A / 8) ^ l ≤ ∑ tup : Fin l → Fin N,
      (if ∀ s : Fin l, tup s ∉ nearSet G N z ((List.ofFn tup).take s) then ∏ s, qrow G N z i (tup s) else 0) := by sorry

/-- A valid tuple with all weights nonzero is `R`-separated together with `i`
(`r_{i j_s} > R` from `qrow ≠ 0`; `r_{j_s j_s'} > R` for `s < s'` from `j_s' ∉ nearSet (take s' tup)`, `rd_comm`). -/
theorem exitQ_sep_of_valid (G : Geometry) (N : ℕ) [NeZero N] (z : Config N) (i : Fin N) (l : ℕ) (tup : Fin l → Fin N)
    (hv : ∀ s : Fin l, tup s ∉ nearSet G N z ((List.ofFn tup).take s)) (hq : ∀ s, qrow G N z i (tup s) ≠ 0) :
    (fun a : Fin (l + 1) => z ((Fin.cons i tup : Fin (l + 1) → Fin N) a)) ∈ sepSet G N (l + 1) := by sorry

/-- One term: `∏_s qrow i (tup s) = N^{-l} ∏_s Qf(r_{i j_s}) 1_{R<r≤1}` and the second factor is `starH` of the relabelled configuration. -/
theorem exitQ_tuple_term (G : Geometry) (N : ℕ) [NeZero N] (z : Config N) (i : Fin N) (l : ℕ) (tup : Fin l → Fin N)
    (hv : ∀ s : Fin l, tup s ∉ nearSet G N z ((List.ofFn tup).take s)) :
    ENNReal.ofReal (∏ s, qrow G N z i (tup s)) ≤
      ENNReal.ofReal (((N : ℝ)⁻¹) ^ l) * starH G N l (fun a => z ((Fin.cons i tup : Fin (l + 1) → Fin N) a)) := by sorry

/-- **Pointwise Markov** on a matched configuration with `Qi ≥ A/4`:
`1 ≤ ((A/8)^l)⁻¹ N^{-l} ∑_{tup : Fin l → Fin N} starH(z ∘ cons i tup)`. (`exitQ_greedy`, `exitQ_tuple_term`, `ENNReal.ofReal_sum_of_nonneg`.) -/
theorem exitQ_pointwise (G : Geometry) (N : ℕ) [NeZero N] (z : Config N) (hm : Matched G N z) (i : Fin N) (A : ℝ) (hA : 32 ≤ A)
    (hQ : A / 4 ≤ Qi G N z i) (l : ℕ) (hN14 : 2 * (N : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1)
    (hη : 2 * (l : ℝ) * (N : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1) :
    (1 : ℝ≥0∞) ≤ ENNReal.ofReal (((A / 8) ^ l)⁻¹ * ((N : ℝ)⁻¹) ^ l) *
      ∑ tup : Fin l → Fin N, starH G N l (fun a => z ((Fin.cons i tup : Fin (l + 1) → Fin N) a)) := by sorry

/-! ## 3. The operator `E` (small, about 15 lines each) -/

section Eop
variable (D : ExitData I)

/-- `E` is monotone for functions compared on good configurations only (`good_of_lt_zeta1`: on `{t < ζ_1}` the configuration `Z_t` is `Good` with `B0 = p.1.2`). -/
theorem E_mono_good {t : ℝ≥0} {h1 h2 : Config D.N → ℝ≥0∞}
    (h : ∀ z, (∃ B0, Good I.ε I.geom D.N D.M D.A B0 z) → h1 z ≤ h2 z) : D.E t h1 ≤ D.E t h2 := by sorry

theorem E_const_mul {t : ℝ≥0} {c : ℝ≥0∞} (hc : c ≠ ⊤) (h : Config D.N → ℝ≥0∞) :
    D.E t (fun z => c * h z) = c * D.E t h := by sorry

/-- Additivity (`lintegral_finsetSum`; measurability of `p ↦ ite (t < z1 p) (ofReal (surv t p) * h (Zr t p)) 0` as in `measurable_Eint`). -/
theorem E_finset_sum {t : ℝ≥0} {J : Type} (s : Finset J) {h : J → Config D.N → ℝ≥0∞} (hm : ∀ j ∈ s, Measurable (h j)) :
    D.E t (fun z => ∑ j ∈ s, h j z) = ∑ j ∈ s, D.E t (h j) := by sorry

theorem E_zero {t : ℝ≥0} : D.E t (fun _ => 0) = 0 := by sorry

end Eop

/-! ## 4. `starH` -/

theorem measurable_starH (G : Geometry) (N l : ℕ) : Measurable (starH G N l) := by sorry

theorem starH_translate (G : Geometry) (N l : ℕ) (a : Pos) (w : Fin (l + 1) → Phase) :
    starH G N l (translate a w) = starH G N l w := by sorry

/-- A non-injective label map gives `0` (`rd x x = 0 ≤ R`, `Rr_pos_aux`). -/
theorem starH_comp_noninj (G : Geometry) (N l : ℕ) [NeZero N] (ι : Fin (l + 1) → Fin N) (hι : ¬ Function.Injective ι) (z : Config N) :
    starH G N l (fun a => z (ι a)) = 0 := by sorry

/-- Pointwise comparison with a product of radial weights, on the separated set (`Qf ≤ r^{-2}`, `r > R > 0`):
`starH^{256/255} ≤ ∏_s phiQ (rd (w 0) (w s.succ))`  (`ENNReal.prod_rpow_of_nonneg`, `ENNReal.ofReal_rpow_of_nonneg`). -/
theorem starH_rpow_le (G : Geometry) (N l : ℕ) [NeZero N] (w : Fin (l + 1) → Phase) :
    starH G N l w ^ (256 / 255 : ℝ) ≤ ∏ s : Fin l, phiQ (rd G (w 0).1 (w s.succ).1) := by sorry

theorem measurable_phiQ : Measurable phiQ := by sorry

/-- `phiQ ‖y‖ = radPow (512/255) 1 y` (`rfl`), so `∫ phiQ ‖z‖ < ⊤` by `radPow_lintegral_lt_top` (`512/255 < 3`). -/
theorem phiQ_lintegral_lt_top : ∫⁻ z : Pos, phiQ ‖z‖ < ⊤ := by sorry

theorem latticeC_lt_top : latticeC < ⊤ := by sorry  -- `ENNReal.mul_lt_top ENNReal.ofReal_lt_top lattice_exp_tsum_lt_top`

/-- **The `k`-particle free integral (statement to be agreed with haikuC26).**
`∫ ∏_{s<l} φ(rd(x_0,x_{s+1})) · freeW = (∫ω^{-1/255}) (∫q_v) · ((latticeC ∫φ(|y|)) (∫q_v))^l` (inequality `≤`), `φ` measurable `ℝ → ℝ≥0∞`, `l0 > 0`, both geometries.
*Proof:* `ofReal(freeW) = ω(x_0)^{-1/255} ∏_{s} W_G(x_{s+1}) ∏_{i ≤ l} qv(v_i)` where `W_whole = 1`, `W_torus = omegaWt` (`omegaFac`; `Real.rpow` of a product);
induction on `l` peeling the *last* coordinate (`MeasurableEquiv.piFinSuccAbove` with `Fin.last`, `volume_preserving_piFinSuccAbove`), `Fubini` (`lintegral_prod`); the last particle:
`∫ φ(rd(x_0,y)) W_G(y) dy ≤ latticeC ∫φ(|z|)dz` (`whole_one_particle` and `one_le_latticeC` for `ℝ³`, `torus_one_particle` for the torus), velocities `∫ qv = ∫ qv`. -/
theorem freeW_star_integral (G : Geometry) (l0 : ℝ) (hl0 : 0 < l0) (l : ℕ) {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ w : Fin (l + 1) → Phase,
        (∏ s : Fin l, φ (rd G (w 0).1 (w s.succ).1)) * ENNReal.ofReal (freeW G l0 (Nat.succ_pos l) w) ≤
      ((∫⁻ x : Pos, omegaWt x) * ∫⁻ u : Pos, qv l0 u) *
        ((latticeC * ∫⁻ z : Pos, φ ‖z‖) * ∫⁻ u : Pos, qv l0 u) ^ l := by sorry

/-- The constants `K, a` of point 4 (finite). -/
noncomputable def starK (l0 : ℝ) : ℝ≥0∞ := (∫⁻ x : Pos, omegaWt x) * ∫⁻ u : Pos, qv l0 u
noncomputable def starA (l0 : ℝ) : ℝ≥0∞ := (latticeC * ∫⁻ z : Pos, phiQ ‖z‖) * ∫⁻ u : Pos, qv l0 u

theorem starK_lt_top {l0 : ℝ} (hl0 : 0 < l0) : starK l0 < ⊤ := by sorry
theorem starA_lt_top {l0 : ℝ} (hl0 : 0 < l0) : starA l0 < ⊤ := by sorry

/-- `∫ starH^{p'} freeW ≤ K a^l`: `starH_rpow_le`, `freeW_star_integral` with `φ = phiQ`. -/
theorem starH_integral (G : Geometry) (N l : ℕ) [NeZero N] {l0 : ℝ} (hl0 : 0 < l0) :
    ∫⁻ w : Fin (l + 1) → Phase, starH G N l w ^ (256 / 255 : ℝ) * ENNReal.ofReal (freeW G l0 (Nat.succ_pos l) w) ≤
      starK l0 * starA l0 ^ l := by sorry

/-! ## 5. The dual bound for one tuple -/

/-- **`dual_free_bound` for `starH`.** For injective `ι` apply `E_indicator_Aset` (as in `pair_bound`), then `dual_free_bound` with
`h = (Aset).indicator starH`, `S = sepSet ∩ Aset`, `B = 1` (hypothesis `hpot`: the potential bound on separated configurations, from `exitQ_potential_small`),
and `indicator ≤ starH`. -/
theorem exitQ_dual_bound (D : ExitData I) (l : ℕ) (ι : Fin (l + 1) → Fin D.N) (hι : Function.Injective ι) {t : ℝ≥0} (ht : t ≤ D.T)
    (hpot : ∀ z : Fin (l + 1) → Phase, z ∈ sepSet I.geom D.N (l + 1) →
      -(2 / (D.N : ℝ)) * ∑ i, ∑ j, (if i < j then I.g ((z i).1 - (z j).1) else 0) ≤ 1) :
    D.E t (fun z => starH I.geom D.N l (fun a => z (ι a))) ≤
      ENNReal.ofReal (D.C0 ^ (l + 1)) ^ (1 / 256 : ℝ) * ENNReal.ofReal (Real.exp (D.l0 * 1 / 256)) *
        (starK D.l0 * starA D.l0 ^ l) ^ (255 / 256 : ℝ) := by sorry

/-- **Packing of constants** (pure `ℝ≥0∞` algebra): `c0^{1/256} e (K a^l)^{255/256} ≤ C1^{l+1}` with
`C1 = max 1 (C0^{1/256}) · max 1 e · max 1 K · max 1 a` (as reals), independent of `l`. -/
theorem exitQ_const_pack (C0 l0 : ℝ) (hC0 : 1 ≤ C0) (K a : ℝ≥0∞) (hK : K < ⊤) (ha : a < ⊤) :
    ∃ C1 : ℝ, 1 ≤ C1 ∧ ∀ l : ℕ, ENNReal.ofReal (C0 ^ (l + 1)) ^ (1 / 256 : ℝ) * ENNReal.ofReal (Real.exp (l0 * 1 / 256)) *
      (K * a ^ l) ^ (255 / 256 : ℝ) ≤ ENNReal.ofReal C1 ^ (l + 1) := by sorry

/-- **One tuple** (points 3, 5): `E_t[starH(Z ∘ ι)] ≤ C1^{l+1}` for every label map `ι` (injective or not), `t ≤ T`, `l ≤ L + 1`, `N ≥ N1`.
`C1` depends on `(l0, C0, I)` only. (`starH_comp_noninj` + `E_zero`; `exitQ_dual_bound` with `exitQ_potential_small` (`k = l+1 ≤ L+2`);
`exitQ_const_pack` with `K = starK l0`, `a = starA l0` finite by `starK_lt_top`, `starA_lt_top`.) -/
theorem exitQ_one_tuple (l0 C0 : ℝ) : ∃ C1 : ℝ, 1 ≤ C1 ∧ ∃ N1 : ℕ, ∀ D : ExitData I, D.l0 = l0 → D.C0 = C0 → N1 ≤ D.N →
    ∀ {t : ℝ≥0}, t ≤ D.T → ∀ l : ℕ, (l : ℝ) + 1 ≤ Lg D.N + 2 → ∀ ι : Fin (l + 1) → Fin D.N,
      D.E t (fun z => starH I.geom D.N l (fun a => z (ι a))) ≤ ENNReal.ofReal C1 ^ (l + 1) := by sorry

/-- **Per-label bound** (points 1-5): for `A ≥ 32`, `t ≤ T`, `N ≥ N1`:
`E_t[1_{Qi ≥ A/4}] ≤ C1 (8 C1/A)^l`, `l = ⌈L⌉`.  *Proof:* `E_mono_good` with `exitQ_pointwise` (matching from `Good.2.2.2`), `E_const_mul`, `E_finset_sum`
(measurability: `measurable_starH`), `exitQ_one_tuple` for each of the `N^l` tuples, and `ofReal(((A/8)^l)⁻¹ (N⁻¹)^l) · N^l = ofReal(((A/8)^l)⁻¹)`. -/
theorem exitQ_label_bound (l0 C0 : ℝ) : ∃ C1 : ℝ, 1 ≤ C1 ∧ ∃ N1 : ℕ, ∀ D : ExitData I, D.l0 = l0 → D.C0 = C0 → N1 ≤ D.N →
    32 ≤ D.A → ∀ {t : ℝ≥0}, t ≤ D.T → ∀ i : Fin D.N,
      D.E t (fun z => if D.A / 4 ≤ Qi I.geom D.N z i then 1 else 0) ≤
        ENNReal.ofReal (C1 * (8 * C1 / D.A) ^ lCeil D.N) := by sorry

/-! ## 6. The mesh reduction and the arithmetic -/

/-- Mesh times are `≤ T` (`m ≤ T/δ`, `δ > 0`). -/
theorem exitQ_mesh_times (D : ExitData I) (hN : 2 ≤ D.N) {m : ℕ}
    (hm : m ∈ Finset.range (⌊D.T / (Rr D.N / (10 * D.M * Real.sqrt (Lg D.N)))⌋₊ + 1)) :
    ((m : ℝ) * (Rr D.N / (10 * D.M * Real.sqrt (Lg D.N)))).toNNReal ≤ D.T := by sorry

/-- **Zero time.** `exitMass Ex = exitMass Ex'` with `Ex' := Ex ∧ ¬Disc(u.1)` (`Zr 0 p = p.1.1`, `IsRegProcess.start`); for `Ex = BadQ` and `A0 < A` the time-zero set of `Ex'` is empty
(`¬Disc → Qi < A0 < A`), so `ν{Ex' u u.1} = 0`. -/
theorem exitQ_exitMass_zero (D : ExitData I) :
    D.exitMass (fun _ z => BadQ I.geom D.N D.A z) =
      D.exitMass (fun u z => BadQ I.geom D.N D.A z ∧ ¬ Disc I.geom D.N D.A0 u.1) := by sorry

/-- **Reduction to mesh points**: `exitMass_mesh` with `J = Fin N`, `F i z = (A/4 ≤ Qi z i)`, `Nn = ∅`, `K = ⌊T/δ⌋₊`, hypothesis `hmesh` from `exitQ_mesh`
(`m ≤ T/δ → m ≤ ⌊T/δ⌋₊`, `Nat.le_floor`), `Ex'` of `exitQ_exitMass_zero`. -/
theorem exitQ_mesh_sum (D : ExitData I) (hN : Classical.choose Qf_move ≤ D.N) :
    D.exitMass (fun _ z => BadQ I.geom D.N D.A z) ≤
      ∑ m ∈ Finset.range (⌊D.T / (Rr D.N / (10 * D.M * Real.sqrt (Lg D.N)))⌋₊ + 1), ∑ i : Fin D.N,
        D.E ((m : ℝ) * (Rr D.N / (10 * D.M * Real.sqrt (Lg D.N)))).toNNReal
          (fun z => if D.A / 4 ≤ Qi I.geom D.N z i then 1 else 0) := by sorry

/-- `(8 C1/A)^l ≤ e^{-8 l} ≤ e^{-8 L} = N^{-8}` for `A ≥ 8 C1 e^8`, `l ≥ L`. -/
theorem exitQ_geom_decay (C1 A : ℝ) (hC1 : 0 < C1) (hA : 8 * C1 * Real.exp 8 ≤ A) (N : ℕ) (hN : 2 ≤ N) (l : ℕ)
    (hl : Lg N ≤ (l : ℝ)) : (8 * C1 / A) ^ l ≤ (N : ℝ) ^ (-(8 : ℝ)) := by sorry

/-- **Counting**: `(⌊T/δ⌋ + 1) · N · C1 N^{-8} ≤ C N^{-5}`, `δ = R/(10 M √L)`, `1/δ = 10 M √L N^{13/20}`, `√L ≤ C N^{1/20}`: exponent `1 + 13/20 + 1/20 - 8 < -5`. -/
theorem exitQ_arith (C1 : ℝ) (hC1 : 1 ≤ C1) (M T0 : ℝ) (hM : 1 ≤ M) (hT0 : 0 ≤ T0) :
    ∃ C : ℝ, ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∀ T : ℝ, 0 ≤ T → T ≤ T0 →
      ((⌊T / (Rr N / (10 * M * Real.sqrt (Lg N)))⌋₊ : ℝ) + 1) * (N : ℝ) * (C1 * (N : ℝ) ^ (-(8 : ℝ))) ≤
        C * (N : ℝ) ^ (-(5 : ℝ)) := by sorry

/-! ## 7. The theorem, proved from the lemmas -/

theorem exit_Q_plan (l0 C0 : ℝ) : ∃ A1 : ℝ, ∀ M : ℝ, 1 ≤ M → ∀ T0 : ℝ≥0, ∃ C : ℝ, ∃ N0 : ℕ,
    ∀ D : ExitData I, D.l0 = l0 → D.C0 = C0 → D.M = M → D.T ≤ T0 → A1 ≤ D.A → N0 ≤ D.N →
      D.exitMass (fun _ z => BadQ I.geom D.N D.A z) ≤ ENNReal.ofReal (C * (D.N : ℝ) ^ (-(5 : ℝ))) := by
  obtain ⟨C1, hC1, N1, hlab⟩ := exitQ_label_bound (I := I) l0 C0
  refine ⟨max 32 (8 * C1 * Real.exp 8), fun M hM T0 => ?_⟩
  obtain ⟨C, Na, harith⟩ := exitQ_arith C1 hC1 M (T0 : ℝ) hM T0.coe_nonneg
  obtain ⟨Ns, hNs⟩ := exitQ_small_N
  refine ⟨C, max (max N1 Na) (max Ns (Classical.choose Qf_move)), fun D hl hc hMD hT hA hN => ?_⟩
  have hN1 : N1 ≤ D.N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hNa : Na ≤ D.N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hNs' : Ns ≤ D.N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hNc : Classical.choose Qf_move ≤ D.N := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  have h2 : 2 ≤ D.N := (hNs D.N hNs').1
  have hA32 : 32 ≤ D.A := (le_max_left _ _).trans hA
  have hAC : 8 * C1 * Real.exp 8 ≤ D.A := (le_max_right _ _).trans hA
  have hdecay : (8 * C1 / D.A) ^ lCeil D.N ≤ (D.N : ℝ) ^ (-(8 : ℝ)) :=
    exitQ_geom_decay C1 D.A (by linarith) hAC D.N h2 _ (lCeil_bounds D.N h2).1
  have hT' : (D.T : ℝ) ≤ (T0 : ℝ) := NNReal.coe_le_coe.2 hT
  have hh := harith D.N hNa (D.T : ℝ) D.T.coe_nonneg hT'
  rw [← hMD] at hh
  have hApos : 0 < D.A := by linarith
  calc D.exitMass (fun _ z => BadQ I.geom D.N D.A z)
      ≤ ∑ m ∈ Finset.range (⌊D.T / (Rr D.N / (10 * D.M * Real.sqrt (Lg D.N)))⌋₊ + 1), ∑ i : Fin D.N,
        D.E ((m : ℝ) * (Rr D.N / (10 * D.M * Real.sqrt (Lg D.N)))).toNNReal
          (fun z => if D.A / 4 ≤ Qi I.geom D.N z i then 1 else 0) := exitQ_mesh_sum D hNc
    _ ≤ ∑ m ∈ Finset.range (⌊D.T / (Rr D.N / (10 * D.M * Real.sqrt (Lg D.N)))⌋₊ + 1), ∑ _i : Fin D.N,
        ENNReal.ofReal (C1 * (8 * C1 / D.A) ^ lCeil D.N) :=
        Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun i _ =>
          hlab D hl hc hN1 hA32 (exitQ_mesh_times D h2 hm) i
    _ = ENNReal.ofReal (((⌊D.T / (Rr D.N / (10 * D.M * Real.sqrt (Lg D.N)))⌋₊ : ℝ) + 1) * (D.N : ℝ) *
          (C1 * (8 * C1 / D.A) ^ lCeil D.N)) := by
        rw [Finset.sum_const, Finset.sum_const, Finset.card_range, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, nsmul_eq_mul]
        conv_rhs => rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
        rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
          ENNReal.ofReal_one]
        push_cast
        ring
    _ ≤ ENNReal.ofReal (C * (D.N : ℝ) ^ (-(5 : ℝ))) := by
        apply ENNReal.ofReal_le_ofReal
        refine le_trans ?_ hh
        have h0 : (0 : ℝ) ≤ ((⌊D.T / (Rr D.N / (10 * D.M * Real.sqrt (Lg D.N)))⌋₊ : ℝ) + 1) * (D.N : ℝ) := by
          positivity
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdecay (by linarith)) h0

end VPFPChaos.Stops
