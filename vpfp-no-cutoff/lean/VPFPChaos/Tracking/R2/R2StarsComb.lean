module

public import VPFPChaos.Tracking.Interface.R2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Block R2: deterministic star selection

This file isolates the purely deterministic combinatorial core of `eq:stars`
(`VPFP-tracking.tex` lines 683--695): the greedy selection of `q` centres with
pairwise distance at least `2h`, controlling the weight lost at each step, and
the resulting lower bound on the product of the selected star weights.
-/

@[expose] public section

noncomputable section

namespace VPFPChaos.Tracking.R2

open CoulombCutoff MeasureTheory Set Classical
open scoped NNReal ENNReal BigOperators

open VPFPChaos.Tracking.Interface

/-- Abstract greedy selection lemma: if `b ≥ 0` are weights on a finite set `A`,
`E c` is a self-contained symmetric exclusion neighbourhood of `c` whose weight
is at most `R`, and the total weight exceeds `q R`, then there are `q` selected
centres in `A` avoiding each other's exclusion neighbourhoods, with product of
weights at least `((∑ b - q R) / |A|)^q`. -/
lemma trkR2_greedy_select {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : ι → ℝ) (E : ι → Finset ι) (R : ℝ)
    (hb_nonneg : ∀ i, 0 ≤ b i) (hR : 0 ≤ R)
    (_hself : ∀ c, c ∈ E c) (hsymm : ∀ c k, k ∈ E c → c ∈ E k)
    (hExcl : ∀ c, ∑ k ∈ E c, b k ≤ R)
    (q : ℕ) (A : Finset ι) (hS : (q : ℝ) * R < ∑ k ∈ A, b k) :
    ∃ f : Fin q → ι, (∀ t, f t ∈ A) ∧
      (∀ t s, t ≠ s → f s ∉ E (f t)) ∧
      ((∑ k ∈ A, b k - (q : ℝ) * R) / (A.card : ℝ)) ^ q ≤
        ∏ t : Fin q, b (f t) := by
  induction q generalizing A with
  | zero =>
      refine ⟨Fin.elim0, ?_, ?_, ?_⟩
      · intro t; exact Fin.elim0 t
      · intro t; exact Fin.elim0 t
      · simp
  | succ q ih =>
      have hS'pos : 0 < ∑ k ∈ A, b k - (q + 1 : ℕ) * R := by
        have h : ((q + 1 : ℕ) : ℝ) * R < ∑ k ∈ A, b k := by simpa using hS
        linarith
      have hAne : A.Nonempty := by
        have hSpos : 0 < ∑ k ∈ A, b k := by
          have hqR : (0 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) * R := by positivity
          have hSsucc : ((q + 1 : ℕ) : ℝ) * R < ∑ k ∈ A, b k := by simpa using hS
          linarith
        by_contra hA
        rw [Finset.not_nonempty_iff_eq_empty] at hA
        rw [hA] at hSpos
        simp at hSpos
      have hAcardpos : (0 : ℝ) < (A.card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr hAne
      obtain ⟨c, hcA, hcmax⟩ :=
        Finset.exists_max_image A b hAne
      -- the maximum is at least the average
      have hmax_ge : (∑ k ∈ A, b k) / (A.card : ℝ) ≤ b c := by
        have hsum_le : ∑ k ∈ A, b k ≤ (A.card : ℝ) * b c := by
          calc ∑ k ∈ A, b k ≤ ∑ k ∈ A, b c :=
                Finset.sum_le_sum (fun k hk => hcmax k hk)
            _ = (A.card : ℝ) * b c := by simp [Finset.sum_const, nsmul_eq_mul]
        exact (div_le_iff₀ hAcardpos).mpr (by simpa [mul_comm] using hsum_le)
      -- remaining set and its weight
      let A' : Finset ι := A \ E c
      have hrem : ∑ k ∈ A', b k = ∑ k ∈ A, b k - ∑ k ∈ A ∩ E c, b k := by
        have hsub : A ∩ E c ⊆ A := Finset.inter_subset_left
        have hsum := Finset.sum_sdiff (f := b) hsub
        have hset : A \ (A ∩ E c) = A' := by
          ext x
          simp only [A', Finset.mem_sdiff, Finset.mem_inter]
          tauto
        rw [hset] at hsum
        linarith [hsum]
      have hexclA : ∑ k ∈ A ∩ E c, b k ≤ R := by
        calc ∑ k ∈ A ∩ E c, b k ≤ ∑ k ∈ E c, b k :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.inter_subset_right)
                (fun k _ _ => hb_nonneg k)
          _ ≤ R := hExcl c
      have hS' : (q : ℝ) * R < ∑ k ∈ A', b k := by
        rw [hrem]
        have hSsucc : ((q + 1 : ℕ) : ℝ) * R < ∑ k ∈ A, b k := by simpa using hS
        have : ∑ k ∈ A, b k - ∑ k ∈ A ∩ E c, b k ≥
            ∑ k ∈ A, b k - R := by linarith
        have hcast : ((q + 1 : ℕ) : ℝ) * R = (q : ℝ) * R + R := by push_cast; ring
        linarith
      obtain ⟨f, hfA', hfavoid, hfprod⟩ := ih A' hS'
      -- prepend c
      let f' : Fin (q + 1) → ι := fun t =>
        Fin.cases (motive := fun _ => ι) c (fun s => f s) t
      have hf'0 : f' 0 = c := rfl
      have hf'succ : ∀ s : Fin q, f' s.succ = f s := fun s => rfl
      refine ⟨f', ?_, ?_, ?_⟩
      · intro t
        induction t using Fin.cases with
        | zero => simpa [f'] using hcA
        | succ s =>
            have hs : f s ∈ A := (Finset.mem_sdiff.mp (hfA' s)).1
            simpa [f'] using hs
      · intro t s hts
        induction t using Fin.cases with
        | zero =>
            induction s using Fin.cases with
            | zero => exact absurd rfl hts
            | succ s' =>
                have hfs : f s' ∈ A' := hfA' s'
                have hnot : f s' ∉ E c := (Finset.mem_sdiff.mp hfs).2
                simpa [f'] using hnot
        | succ t' =>
            induction s using Fin.cases with
            | zero =>
                have hft : f t' ∈ A' := hfA' t'
                have hnot : f t' ∉ E c := (Finset.mem_sdiff.mp hft).2
                have hcnot : c ∉ E (f t') := by
                  intro hmem
                  exact hnot (hsymm (f t') c hmem)
                simpa [f'] using hcnot
            | succ s' =>
                have hne : t' ≠ s' := by
                  intro h
                  exact hts (by simp [h])
                simpa [f'] using hfavoid t' s' hne
      · -- product inequality
        have hcardA' : (A'.card : ℝ) ≤ (A.card : ℝ) := by
          exact_mod_cast Finset.card_le_card (Finset.sdiff_subset)
        have hnum : (∑ k ∈ A, b k - ((q + 1 : ℕ) : ℝ) * R) ≤
            ∑ k ∈ A', b k - (q : ℝ) * R := by
          rw [hrem]
          have hcast : ((q + 1 : ℕ) : ℝ) * R = (q : ℝ) * R + R := by push_cast; ring
          linarith
        have hnonnegnum : 0 ≤ ∑ k ∈ A, b k - ((q + 1 : ℕ) : ℝ) * R := le_of_lt hS'pos
        have hA'ne : A'.Nonempty := by
          by_contra hA'
          rw [Finset.not_nonempty_iff_eq_empty] at hA'
          rw [hA'] at hS'
          simp at hS'
          have hqR : (0 : ℝ) ≤ (q : ℝ) * R := mul_nonneg (Nat.cast_nonneg q) hR
          linarith
        have hA'cardpos : (0 : ℝ) < (A'.card : ℝ) := by
          exact_mod_cast Finset.card_pos.mpr hA'ne
        have hnum' : 0 ≤ ∑ k ∈ A', b k - (q : ℝ) * R := by
          have hqR : (0 : ℝ) ≤ (q : ℝ) * R := mul_nonneg (Nat.cast_nonneg q) hR
          linarith [hS']
        have hfrac_le : (∑ k ∈ A, b k - ((q + 1 : ℕ) : ℝ) * R) / (A.card : ℝ) ≤
            (∑ k ∈ A', b k - (q : ℝ) * R) / (A'.card : ℝ) :=
          div_le_div₀ hnum' hnum hA'cardpos hcardA'
        have hbc_ge : (∑ k ∈ A, b k - ((q + 1 : ℕ) : ℝ) * R) / (A.card : ℝ) ≤ b c := by
          have hle : ∑ k ∈ A, b k - ((q + 1 : ℕ) : ℝ) * R ≤ ∑ k ∈ A, b k := by
            have hqR : (0 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) * R := by positivity
            linarith
          exact le_trans (div_le_div_of_nonneg_right hle hAcardpos.le) hmax_ge
        have hpow := pow_le_pow_left₀ (div_nonneg hnonnegnum hAcardpos.le) hfrac_le q
        have hmul := mul_le_mul hpow hbc_ge
          (div_nonneg hnonnegnum hAcardpos.le)
          (pow_nonneg (div_nonneg hnum' hA'cardpos.le) q)
        calc
          ((∑ k ∈ A, b k - ((q + 1 : ℕ) : ℝ) * R) / (A.card : ℝ)) ^ (q + 1)
              = ((∑ k ∈ A, b k - ((q + 1 : ℕ) : ℝ) * R) / (A.card : ℝ)) ^ q *
                  ((∑ k ∈ A, b k - ((q + 1 : ℕ) : ℝ) * R) / (A.card : ℝ)) := by
                rw [pow_succ]
            _ ≤ ((∑ k ∈ A', b k - (q : ℝ) * R) / (A'.card : ℝ)) ^ q * b c := hmul
            _ ≤ (∏ t : Fin q, b (f t)) * b c :=
                mul_le_mul_of_nonneg_right hfprod (hb_nonneg c)
            _ = ∏ t : Fin (q + 1), b (f' t) := by
                rw [Fin.prod_univ_succ]
                simp [hf'0, hf'succ, mul_comm]


/-- The star weights are nonnegative. -/
lemma trkR2_starWeight_nonneg (N : ℕ) (h : ℝ) (X : Fin N → Pos) (j : ℕ)
    (i : Fin N) : 0 ≤ trkR2StarWeight N h X j i := by
  unfold trkR2StarWeight
  split_ifs <;> positivity

/-- A local `4h`-occupation bound controls the `h`-neighbour count of any centre
within `2h` of a reference centre. -/
lemma trkR2_nbrCount_le_of_local {N : ℕ} {h : ℝ} (hh : 0 < h) {X : Fin N → Pos}
    {J0 : ℕ} (hloc : ∀ c : Fin N,
      ((Finset.univ.filter fun l : Fin N => ‖X c - X l‖ < 4 * h).card) ≤ J0)
    {c k : Fin N} (hck : ‖X k - X c‖ < 2 * h) :
    trkR2NbrCount N h X k ≤ J0 := by
  have hsub : (Finset.univ.erase k).filter (fun l : Fin N => ‖X k - X l‖ < h) ⊆
      Finset.univ.filter (fun l : Fin N => ‖X c - X l‖ < 4 * h) := by
    intro l hl
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and] at hl ⊢
    have hkl : ‖X k - X l‖ < h := hl.2
    have hcx : ‖X c - X k‖ = ‖X k - X c‖ := norm_sub_rev (X c) (X k)
    calc ‖X c - X l‖ = ‖(X c - X k) + (X k - X l)‖ := by
          congr 1; abel
      _ ≤ ‖X c - X k‖ + ‖X k - X l‖ := norm_add_le _ _
      _ < 2 * h + h := by rw [hcx]; linarith
      _ = 3 * h := by ring
      _ < 4 * h := by linarith
  calc trkR2NbrCount N h X k
      = ((Finset.univ.erase k).filter (fun l : Fin N => ‖X k - X l‖ < h)).card := rfl
    _ ≤ ((Finset.univ.filter fun l : Fin N => ‖X c - X l‖ < 4 * h).card) :=
        Finset.card_le_card hsub
    _ ≤ J0 := hloc c

/-- Under a neighbour-count bound `n_i ≤ J0`, the star weight at `i` is at most
`J0²` for every `j ≥ 1`. -/
lemma trkR2_starWeight_le_sq {N : ℕ} {h : ℝ} {X : Fin N → Pos} {j : ℕ} (hj : 1 ≤ j)
    {J0 : ℕ} (hJ0 : 1 ≤ J0) {k : Fin N}
    (hn : trkR2NbrCount N h X k ≤ J0) :
    trkR2StarWeight N h X j k ≤ (J0 : ℝ) ^ 2 := by
  unfold trkR2StarWeight
  by_cases h12 : j = 1 ∨ j = 2
  · simp only [h12, ite_true]
    have hpow : (trkR2NbrCount N h X k).choose j ≤ (trkR2NbrCount N h X k) ^ j :=
      Nat.choose_le_pow _ _
    have hbase : (trkR2NbrCount N h X k : ℝ) ≤ (J0 : ℝ) := by exact_mod_cast hn
    have hbnonneg : (0 : ℝ) ≤ (trkR2NbrCount N h X k : ℝ) := by positivity
    rcases h12 with rfl | rfl
    · have hchoose : ((trkR2NbrCount N h X k).choose 1 : ℝ) =
          (trkR2NbrCount N h X k : ℝ) := by simp
      rw [hchoose]
      have hJ0le : (1 : ℝ) ≤ (J0 : ℝ) := by exact_mod_cast hJ0
      nlinarith
    · have hchoose : ((trkR2NbrCount N h X k).choose 2 : ℝ) ≤
          (trkR2NbrCount N h X k : ℝ) ^ 2 := by
        exact_mod_cast hpow
      have hsq : (trkR2NbrCount N h X k : ℝ) ^ 2 ≤ (J0 : ℝ) ^ 2 :=
        pow_le_pow_left₀ hbnonneg hbase 2
      exact le_trans hchoose hsq
  · simp only [h12, ite_false]
    have hJ0sq : (1 : ℝ) ≤ (J0 : ℝ) ^ 2 := by
      have hJ : (1 : ℝ) ≤ (J0 : ℝ) := by exact_mod_cast hJ0
      nlinarith
    by_cases hle : j ≤ trkR2NbrCount N h X k
    · simp only [hle, ite_true]; exact hJ0sq
    · simp only [hle, ite_false]; positivity

/-- On the `4h`-local-density event, the total star weight inside a `2h`-ball
around any centre is at most `J0³`. -/
lemma trkR2_star_excl_le {N : ℕ} {h : ℝ} (hh : 0 < h) {X : Fin N → Pos} {j : ℕ}
    (hj : 1 ≤ j) {J0 : ℕ} (hJ0 : 1 ≤ J0)
    (hloc : ∀ c : Fin N,
      ((Finset.univ.filter fun l : Fin N => ‖X c - X l‖ < 4 * h).card) ≤ J0)
    (c : Fin N) :
    ∑ k ∈ Finset.univ.filter (fun k : Fin N => ‖X c - X k‖ < 2 * h),
        trkR2StarWeight N h X j k ≤ (J0 : ℝ) ^ 3 := by
  let F : Finset (Fin N) := Finset.univ.filter (fun k : Fin N => ‖X c - X k‖ < 2 * h)
  have hFsub : F ⊆ Finset.univ.filter (fun l : Fin N => ‖X c - X l‖ < 4 * h) := by
    intro k hk
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    linarith
  have hFcard : F.card ≤ J0 := le_trans (Finset.card_le_card hFsub) (hloc c)
  have hterm : ∀ k ∈ F, trkR2StarWeight N h X j k ≤ (J0 : ℝ) ^ 2 := by
    intro k hk
    have hck : ‖X c - X k‖ < 2 * h := by
      simpa [F] using (Finset.mem_filter.mp hk).2
    have hck' : ‖X k - X c‖ < 2 * h := by
      rwa [norm_sub_rev]
    have hn : trkR2NbrCount N h X k ≤ J0 := trkR2_nbrCount_le_of_local hh hloc hck'
    exact trkR2_starWeight_le_sq hj hJ0 hn
  calc ∑ k ∈ F, trkR2StarWeight N h X j k
      ≤ ∑ k ∈ F, (J0 : ℝ) ^ 2 := Finset.sum_le_sum hterm
    _ = (F.card : ℝ) * (J0 : ℝ) ^ 2 := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (J0 : ℝ) * (J0 : ℝ) ^ 2 := by
        have hcard : (F.card : ℝ) ≤ (J0 : ℝ) := by exact_mod_cast hFcard
        exact mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (J0 : ℝ) ^ 3 := by ring

/-- Deterministic star selection under the `4h`-local-density bound: if the star
weight exceeds `q J0³`, there are `q` centres at pairwise distance at least `2h`
whose star-weight product is at least `((S - q J0³)/N)^q`. -/
lemma trkR2_star_greedy_local {N : ℕ} {h : ℝ} (hh : 0 < h) {X : Fin N → Pos} {j : ℕ}
    (hj : 1 ≤ j) {J0 : ℕ} (hJ0 : 1 ≤ J0)
    (hloc : ∀ c : Fin N,
      ((Finset.univ.filter fun l : Fin N => ‖X c - X l‖ < 4 * h).card) ≤ J0)
    {q : ℕ} (hS : (q : ℝ) * (J0 : ℝ) ^ 3 < trkR2StarLHS N h X j) :
    ∃ f : Fin q → Fin N,
      (∀ t s : Fin q, t ≠ s → 2 * h ≤ ‖X (f t) - X (f s)‖) ∧
      ((trkR2StarLHS N h X j - (q : ℝ) * (J0 : ℝ) ^ 3) / (N : ℝ)) ^ q ≤
        ∏ t : Fin q, trkR2StarWeight N h X j (f t) := by
  let E : Fin N → Finset (Fin N) := fun c =>
    Finset.univ.filter fun k : Fin N => ‖X c - X k‖ < 2 * h
  have hb_nonneg : ∀ i : Fin N, 0 ≤ trkR2StarWeight N h X j i :=
    trkR2_starWeight_nonneg N h X j
  have hR : (0 : ℝ) ≤ (J0 : ℝ) ^ 3 := by positivity
  have hself : ∀ c : Fin N, c ∈ E c := by
    intro c
    simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, sub_self, norm_zero]
    linarith
  have hsymm : ∀ c k : Fin N, k ∈ E c → c ∈ E k := by
    intro c k hk
    simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    rwa [norm_sub_rev]
  have hExcl : ∀ c : Fin N, ∑ k ∈ E c, trkR2StarWeight N h X j k ≤ (J0 : ℝ) ^ 3 := by
    intro c
    exact trkR2_star_excl_le hh hj hJ0 hloc c
  obtain ⟨f, hfmem, hfavoid, hfprod⟩ :=
    trkR2_greedy_select (b := fun i => trkR2StarWeight N h X j i) E ((J0 : ℝ) ^ 3)
      hb_nonneg hR hself hsymm hExcl q Finset.univ (by simpa [trkR2StarLHS] using hS)
  refine ⟨f, ?_, ?_⟩
  · intro t s hts
    have hnot : f s ∉ E (f t) := hfavoid t s hts
    simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
    exact hnot
  · have hsum : ∑ k ∈ (Finset.univ : Finset (Fin N)), trkR2StarWeight N h X j k =
        trkR2StarLHS N h X j := by
      simp [trkR2StarLHS]
    have hcard : ((Finset.univ : Finset (Fin N)).card : ℝ) = (N : ℝ) := by simp
    rw [hcard, hsum] at hfprod
    exact hfprod

end VPFPChaos.Tracking.R2
