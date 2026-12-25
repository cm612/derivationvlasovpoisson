module

public import ChaosF.Final.Proofs.CrwTst1

/-! # Part F, `crw_tested` helpers 2 (prefix `crw`): one step, and the regrouping of inner steps into blocks. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Finset

theorem crw_ms_and {c : Prop} {g : ℝ → Prop} (hg : MeasurableSet {u | g u}) :
    MeasurableSet {u | c ∧ g u} := by
  by_cases hc : c
  · simpa [hc] using hg
  · simp [hc]

theorem crw_ms_iff {P : ℝ → Prop} {c : Prop} {g : ℝ → Prop} (h : ∀ u, P u ↔ (c ∧ g u))
    (hg : MeasurableSet {u | g u}) : MeasurableSet {u | P u} := by
  have e : {u | P u} = {u | c ∧ g u} := Set.ext fun u => h u
  rw [e]
  exact crw_ms_and hg

theorem crw_ms_PW {N : ℕ} (ε : ℝ) {Z : ℝ → Config N} (hZ : Continuous Z) (p : Fin N × Fin N) :
    MeasurableSet {u | crwPW ε Z p u} :=
  crw_ms_iff (c := p.1 < p.2) (g := fun u => ‖(Z u p.1).1 - (Z u p.2).1‖ ≤ ε) (fun u => Iff.rfl)
    (measurableSet_le (crw_fst_cont hZ p.1 |>.sub (crw_fst_cont hZ p.2) |>.norm).measurable measurable_const)

theorem crw_ms_PA {N : ℕ} (S : Finset (Fin N)) (ε : ℝ) {Z : ℝ → Config N} (hZ : Continuous Z)
    (p : Fin N × Fin N) : MeasurableSet {u | crwPA S ε Z p u} :=
  crw_ms_iff (c := (p.1 ∈ S ∧ p.2 ∈ S) ∧ p.1 < p.2) (g := fun u => ‖(Z u p.1).1 - (Z u p.2).1‖ ≤ ε)
    (fun u => by unfold crwPA crwPW; tauto)
    (measurableSet_le (crw_fst_cont hZ p.1 |>.sub (crw_fst_cont hZ p.2) |>.norm).measurable measurable_const)

theorem crw_ms_PG {N : ℕ} (J : Finset (Fin N)) (Z : ℝ → Config N) (p : Fin N × Fin N) :
    MeasurableSet {u | crwPG J p u} :=
  crw_ms_iff (c := p.1 ∈ J ∧ p.2 ∈ J ∧ p.1 < p.2) (g := fun _ => True) (fun u => by unfold crwPG; tauto)
    MeasurableSet.univ

theorem crw_ms_PK {N : ℕ} (S J : Finset (Fin N)) (d : ℝ) {Z : ℝ → Config N} (hZ : Continuous Z)
    (p : Fin N × Fin N) : MeasurableSet {u | crwPK S J d Z p u} :=
  crw_ms_iff (c := p.1 ∈ Sᶜ ∧ p.2 ∈ Sᶜ ∧ (p.1 < p.2 ∧ ¬(p.1 ∈ J ∧ p.2 ∈ J)))
    (g := fun u => ‖(Z u p.1).1 - (Z u p.2).1‖ < d) (fun u => by unfold crwPK; tauto)
    (measurableSet_lt (crw_fst_cont hZ p.1 |>.sub (crw_fst_cont hZ p.2) |>.norm).measurable measurable_const)

open Classical in
/-- The pointwise decomposition of the pair work on one step: the pairs at distance `≤ ε` are either both
in the list `S` or both outside it (for `ε < d`); the outside pairs are in `J` or are omitted. -/
theorem crw_sumP_pt {ζ : ℝ → ℝ} {ε : ℝ} {N : ℕ} (Z : ℝ → Config N) (I : ChaosF.Step N) (Λ : ℝ) (m₁ : ℕ)
    (S : Finset (Fin N)) (hL : I.IsList Z Λ m₁ S) (hεd : ε < I.d) (u : ℝ) (hu : u ∈ Icc I.a I.b) :
    crwSumP ζ ε Z (crwPW ε Z) u ≤
      crwSumP ζ ε Z (crwPA S ε Z) u + crwSumP ζ ε Z (crwPG I.J) u + crwSumP ζ ε Z (crwPK S I.J I.d Z) u := by
  unfold crwSumP
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p _ => ?_
  have ht := crwTerm_nonneg ζ ε Z p u
  by_cases hW : crwPW ε Z p u
  · have hW' := hW
    unfold crwPW at hW'
    have hxd : ‖(Z u p.1).1 - (Z u p.2).1‖ < I.d := lt_of_le_of_lt hW'.2 hεd
    have hsame : p.1 ∈ S ↔ p.2 ∈ S :=
      crw_same_comp I Z Λ m₁ S hL u hu p.1 p.2 (hW'.2.trans hεd.le)
    by_cases hS : p.1 ∈ S
    · have hS2 : p.2 ∈ S := hsame.1 hS
      have hA : crwPA S ε Z p u := ⟨⟨hS, hS2⟩, hW⟩
      rw [if_pos hW, if_pos hA]
      split_ifs <;> linarith
    · have hS2 : p.2 ∉ S := fun h => hS (hsame.2 h)
      by_cases hJ : p.1 ∈ I.J ∧ p.2 ∈ I.J
      · have hG : crwPG I.J p u := ⟨hJ.1, hJ.2, hW'.1⟩
        rw [if_pos hW, if_neg (fun h => hS h.1.1), if_pos hG]
        split_ifs <;> linarith
      · have hK : crwPK S I.J I.d Z p u :=
          ⟨Finset.mem_compl.2 hS, Finset.mem_compl.2 hS2, hW'.1, hxd, hJ⟩
        rw [if_pos hW, if_neg (fun h => hS h.1.1), if_neg (fun h => hJ ⟨h.1, h.2.1⟩), if_pos hK]
        linarith
  · rw [if_neg hW]
    split_ifs <;> linarith

open Classical in
/-- One step: the work of the pairs at distance `≤ ε` is at most the three pieces. -/
theorem crw_step_split {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) {N : ℕ} {Z : ℝ → Config N}
    (hZ : Continuous Z) (hd : ∀ t, DistinctPositions (Z t)) (I : ChaosF.Step N) (Λ : ℝ) (m₁ : ℕ)
    (S : Finset (Fin N)) (hL : I.IsList Z Λ m₁ S) (hab : I.a ≤ I.b) (hεd : ε < I.d) :
    ∫ u in I.a..I.b, crwSumP ζ ε Z (crwPW ε Z) u ≤
      (∫ u in I.a..I.b, crwSumP ζ ε Z (crwPA S ε Z) u) + (∫ u in I.a..I.b, crwSumP ζ ε Z (crwPG I.J) u) +
        ∫ u in I.a..I.b, crwSumP ζ ε Z (crwPK S I.J I.d Z) u := by
  have hA := crwSumP_ii hζ hε hZ hd (crwPA S ε Z) (crw_ms_PA S ε hZ) I.a I.b
  have hG := crwSumP_ii hζ hε hZ hd (crwPG I.J) (crw_ms_PG I.J Z) I.a I.b
  have hK := crwSumP_ii hζ hε hZ hd (crwPK S I.J I.d Z) (crw_ms_PK S I.J I.d hZ) I.a I.b
  have hW := crwSumP_ii hζ hε hZ hd (crwPW ε Z) (crw_ms_PW ε hZ) I.a I.b
  calc ∫ u in I.a..I.b, crwSumP ζ ε Z (crwPW ε Z) u
      ≤ ∫ u in I.a..I.b, (crwSumP ζ ε Z (crwPA S ε Z) u + crwSumP ζ ε Z (crwPG I.J) u +
          crwSumP ζ ε Z (crwPK S I.J I.d Z) u) :=
        intervalIntegral.integral_mono_on hab hW ((hA.add hG).add hK)
          (fun u hu => crw_sumP_pt Z I Λ m₁ S hL hεd u hu)
    _ = (∫ u in I.a..I.b, crwSumP ζ ε Z (crwPA S ε Z) u) + (∫ u in I.a..I.b, crwSumP ζ ε Z (crwPG I.J) u) +
        ∫ u in I.a..I.b, crwSumP ζ ε Z (crwPK S I.J I.d Z) u := by
        rw [intervalIntegral.integral_add (hA.add hG) hK, intervalIntegral.integral_add hA hG]

/-- Regrouping of the inner steps of one block: the steps `l M + k`, `k < M`, tile the block `[startOf bl l, endOf bl te l]`
(`bl = M h`), so their integrals add up to the block integral. -/
theorem crw_block_reg (g : ℝ → ℝ) (hg : ∀ a b : ℝ, IntervalIntegrable g volume a b) (h : ℝ) (hh : 0 < h)
    (te : ℝ) (hte : 0 ≤ te) (M l : ℕ) (bl : ℝ) (hbl : bl = (M : ℝ) * h) (hlt : (l : ℝ) * bl < te)
    (n : ℕ) (hn : n = nSteps h te) :
    ∑ k ∈ range M, (if l * M + k < n then ∫ u in startOf h (l * M + k)..endOf h te (l * M + k), g u else 0) =
      ∫ u in startOf bl l..endOf bl te l, g u := by
  set p : ℕ → ℝ := fun k => min (((l * M + k : ℕ) : ℝ) * h) te with hpdef
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := g) (a := p) (n := M)
    (fun k _ => hg _ _)
  have hp0 : p 0 = startOf bl l := by
    have e : ((l * M + 0 : ℕ) : ℝ) * h = (l : ℝ) * bl := by
      rw [hbl]; push_cast; ring
    show min (((l * M + 0 : ℕ) : ℝ) * h) te = startOf bl l
    unfold startOf
    rw [e, min_eq_left hlt.le]
  have hpM : p M = endOf bl te l := by
    show min (((l * M + M : ℕ) : ℝ) * h) te = min (((l : ℝ) + 1) * bl) te
    congr 1
    rw [hbl]; push_cast; ring
  rw [hp0, hpM] at hsum
  rw [← hsum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkM : k < M := Finset.mem_range.1 hk
  by_cases hj : l * M + k < n
  · obtain ⟨-, h1, h2, -⟩ := trn_step_ab h te hh (l * M + k) (by rw [hn] at hj; exact hj)
    have e1 : p k = startOf h (l * M + k) := min_eq_left (h1.trans h2)
    have e2 : p (k + 1) = endOf h te (l * M + k) := by
      show min (((l * M + (k + 1) : ℕ) : ℝ) * h) te = min ((((l * M + k : ℕ) : ℝ) + 1) * h) te
      congr 1
      push_cast
      ring
    rw [if_pos hj, e1, e2]
  · rw [if_neg hj]
    have hnk : te / h ≤ ((l * M + k : ℕ) : ℝ) := by
      have hle : n ≤ l * M + k := not_lt.1 hj
      rw [hn] at hle
      exact (Nat.le_ceil _).trans (by exact_mod_cast hle)
    have hte1 : te ≤ ((l * M + k : ℕ) : ℝ) * h := (div_le_iff₀ hh).1 hnk
    have hte2 : te ≤ ((l * M + (k + 1) : ℕ) : ℝ) * h := by
      have : ((l * M + (k + 1) : ℕ) : ℝ) = ((l * M + k : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [this]
      nlinarith
    have e1 : p k = te := min_eq_right hte1
    have e2 : p (k + 1) = te := min_eq_right hte2
    rw [e1, e2, intervalIntegral.integral_same]

/-- Splitting a sum over `range n` into blocks of length `M`. -/
theorem crw_sum_blocks (F : ℕ → ℝ) (n M : ℕ) (L : ℕ) (hnL : n ≤ L * M) :
    ∑ j ∈ range n, F j = ∑ l ∈ range L, ∑ k ∈ range M, (if l * M + k < n then F (l * M + k) else 0) := by
  have key : ∀ L : ℕ, ∑ j ∈ range (L * M), (if j < n then F j else 0) =
      ∑ l ∈ range L, ∑ k ∈ range M, (if l * M + k < n then F (l * M + k) else 0) := by
    intro L
    induction L with
    | zero => simp
    | succ L ih => rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]
  have h1 : ∑ j ∈ range (L * M), (if j < n then F j else 0) = ∑ j ∈ range n, F j := by
    rw [← Finset.sum_subset (Finset.range_mono hnL)]
    · exact Finset.sum_congr rfl fun j hj => by rw [if_pos (Finset.mem_range.1 hj)]
    · intro j _ hj
      rw [if_neg (fun h => hj (Finset.mem_range.2 h))]
  rw [← h1, key L]

end ChaosF.Proofs
