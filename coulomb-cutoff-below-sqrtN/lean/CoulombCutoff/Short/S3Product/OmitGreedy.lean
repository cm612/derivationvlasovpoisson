module

public import CoulombCutoff.Short.S3Product.Parameter
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.List.Defs
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.MeasureTheory.MeasurableSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Lemma 4, step (1): dyadic greedy removal (explicit rule)

Realises step (1) of the proof of Lemma 4 (`lem:omit`, rev4 L430-461; node A.S3.9; Q8, D8):
"at dyadic levels `N^{-3} ≤ u ≤ 1` remove groups of `k(u) := ⌈√D₀/u⌉` remaining neighbours of
any sampled centre with `H_ij ≥ u`, until none is possible".
Lean form (D8: the choice is an explicit function of the configuration): levels are
`u_m = 2^{1-m}` for `m < omitLevelCount N` (top level `2`, since `H ≤ 2`; the lowest level is
`≥ N^{-3}`); one step scans the pairs `(m, c)` in the fixed order (level first, then label) and
removes the `k(u_m)` smallest-label remaining neighbours `j ≠ c` of the first centre `c` having at
least `k(u_m)` of them with `H(z_c, z_j) ≥ u_m`; the centre may itself be removed or retained.
`omitGreedy` iterates `N` steps (each non-trivial step removes at least one label, so the
process is stable after `N` steps; `omitGreedy_stable`). `omitGood` (the set `𝒢` of the lemma)
additionally drops the retained labels whose full row sum exceeds `D₀` (step (5)).
Differs from the paper: the order of removal is fixed (the paper leaves it implicit);
levels extend to `2` (D8, `H ≤ 2`).

Main declarations: `omitLevel`, `omitLevelCount`, `omitGroupSize`, `omitStep`, `omitGreedy`,
`omitGood`, `IsOmitConfig`, `omitGreedy_stable`, `omitGreedy_spec`, `measurable_omitGreedy`.
-/

@[expose] public section

namespace CoulombCutoff

open Classical

/-- The dyadic level `u_m = 2^{1-m}` (A.S3.9). -/
noncomputable def omitLevel (m : ℕ) : ℝ := 2 * (1 / 2 : ℝ) ^ m

/-- The number of levels: `m < omitLevelCount N`, so that `N^{-3} ≤ u_m ≤ 2` (A.S3.9). -/
def omitLevelCount (N : ℕ) : ℕ := Nat.log 2 (N ^ 3) + 2

/-- The group size `k(u) = ⌈√D₀ / u⌉` at level `u` (rev4 L433; A.S3.9). -/
noncomputable def omitGroupSize (D₀ u : ℝ) : ℕ := ⌈Real.sqrt D₀ / u⌉₊

/-- The remaining neighbours of centre `c` at level `m` (those `j ∉ R`, `j ≠ c`, `H_cj ≥ u_m`),
in increasing label order (A.S3.9). -/
noncomputable def omitNeighbours {N : ℕ} (H : Phase → Phase → ℝ) (Z : Config N)
    (R : Finset (Fin N)) (m : ℕ) (c : Fin N) : List (Fin N) :=
  (List.finRange N).filter (fun j => decide (j ∉ R ∧ j ≠ c ∧ omitLevel m ≤ H (Z c) (Z j)))

/-- One removal step (A.S3.9): the first pair `(m, c)` (levels first, then labels) with at least
`k(u_m)` remaining neighbours loses its `k(u_m)` smallest-label ones; no such pair: `R` is kept. -/
noncomputable def omitStep {N : ℕ} (H : Phase → Phase → ℝ) (D₀ : ℝ) (Z : Config N)
    (R : Finset (Fin N)) : Finset (Fin N) :=
  match ((List.range (omitLevelCount N)).flatMap
      (fun m => (List.finRange N).map (fun c => (m, c)))).find?
      (fun mc => decide (omitGroupSize D₀ (omitLevel mc.1) ≤
        (omitNeighbours H Z R mc.1 mc.2).length)) with
  | none => R
  | some mc => R ∪ ((omitNeighbours H Z R mc.1 mc.2).take
      (omitGroupSize D₀ (omitLevel mc.1))).toFinset

/-- The removed set of the greedy rule: `N` steps from `∅` (A.S3.9; D8). -/
noncomputable def omitGreedy {N : ℕ} (H : Phase → Phase → ℝ) (D₀ : ℝ) (Z : Config N) :
    Finset (Fin N) :=
  (omitStep H D₀ Z)^[N] ∅

/-- The retained set `𝒢` of Lemma 4: not removed, and full row sum (diagonal omitted) `≤ D₀`
(steps (1) and (5); A.S3.9, A.S3.13). -/
noncomputable def omitGood {N : ℕ} (H : Phase → Phase → ℝ) (D₀ : ℝ) (Z : Config N) :
    Finset (Fin N) :=
  Finset.univ.filter (fun i => i ∉ omitGreedy H D₀ Z ∧
    ∑ j ∈ Finset.univ.erase i, H (Z i) (Z j) ≤ D₀)

/-- A configuration of `l` disjoint groups at prescribed levels `m a`, with centres `c a`, as in
the union bound of the proof: groups pairwise disjoint, of size `k(u_{m a})`, not containing their
centre, all `H(z_{c a}, z_j) ≥ u_{m a}` (A.S3.9, A.S3.10). -/
def IsOmitConfig {N : ℕ} (H : Phase → Phase → ℝ) (D₀ : ℝ) (Z : Config N) (l : ℕ)
    (c : Fin l → Fin N) (m : Fin l → ℕ) (g : Fin l → Finset (Fin N)) : Prop :=
  (∀ a, m a < omitLevelCount N) ∧
  (∀ a b, a ≠ b → Disjoint (g a) (g b)) ∧
  (∀ a, (g a).card = omitGroupSize D₀ (omitLevel (m a))) ∧
  (∀ a, ∀ j ∈ g a, j ≠ c a ∧ omitLevel (m a) ≤ H (Z (c a)) (Z j))


/-- The levels `u_m = 2^{1-m}` are positive. -/
lemma omitLevel_pos (m : ℕ) : 0 < omitLevel m := by
  unfold omitLevel; positivity

lemma omitGroupSize_pos {D₀ : ℝ} (hD : 0 < D₀) (m : ℕ) :
    0 < omitGroupSize D₀ (omitLevel m) := by
  unfold omitGroupSize
  exact Nat.ceil_pos.2 (div_pos (Real.sqrt_pos.2 hD) (omitLevel_pos m))

lemma mem_omitNeighbours {N : ℕ} (H : Phase → Phase → ℝ) (Z : Config N) (R : Finset (Fin N))
    (m : ℕ) (c j : Fin N) :
    j ∈ omitNeighbours H Z R m c ↔ j ∉ R ∧ j ≠ c ∧ omitLevel m ≤ H (Z c) (Z j) := by
  simp [omitNeighbours]

lemma omitNeighbours_nodup {N : ℕ} (H : Phase → Phase → ℝ) (Z : Config N) (R : Finset (Fin N))
    (m : ℕ) (c : Fin N) : (omitNeighbours H Z R m c).Nodup :=
  (List.nodup_finRange N).filter _

lemma omitNeighbours_length {N : ℕ} (H : Phase → Phase → ℝ) (Z : Config N) (R : Finset (Fin N))
    (m : ℕ) (c : Fin N) :
    (omitNeighbours H Z R m c).length =
      (Finset.univ.filter (fun j => j ∉ R ∧ j ≠ c ∧ omitLevel m ≤ H (Z c) (Z j))).card := by
  rw [← List.toFinset_card_of_nodup (omitNeighbours_nodup H Z R m c)]
  congr 1
  ext j
  simp [mem_omitNeighbours]

lemma omitStep_cases {N : ℕ} (H : Phase → Phase → ℝ) (D₀ : ℝ) (Z : Config N)
    (R : Finset (Fin N)) :
    ((∀ m < omitLevelCount N, ∀ c,
        (omitNeighbours H Z R m c).length < omitGroupSize D₀ (omitLevel m)) ∧
      omitStep H D₀ Z R = R) ∨
    ∃ m < omitLevelCount N, ∃ c,
      omitGroupSize D₀ (omitLevel m) ≤ (omitNeighbours H Z R m c).length ∧
      omitStep H D₀ Z R =
        R ∪ ((omitNeighbours H Z R m c).take (omitGroupSize D₀ (omitLevel m))).toFinset := by
  unfold omitStep
  split
  · rename_i h
    left
    refine ⟨?_, rfl⟩
    intro m hm c
    rw [List.find?_eq_none] at h
    have := h (m, c) (by simp [hm])
    simpa using this
  · rename_i mc h
    right
    have h1 := List.find?_some h
    have h2 := List.mem_of_find?_eq_some h
    simp only [List.mem_flatMap, List.mem_range, List.mem_map] at h2
    obtain ⟨m, hm, c, -, rfl⟩ := h2
    exact ⟨m, hm, c, by simpa using h1, rfl⟩

lemma omitStep_ne_of_le {N : ℕ} (H : Phase → Phase → ℝ) {D₀ : ℝ} (hD : 0 < D₀) (Z : Config N)
    (R : Finset (Fin N)) (m : ℕ) (c : Fin N)
    (hk : omitGroupSize D₀ (omitLevel m) ≤ (omitNeighbours H Z R m c).length) :
    R ∪ ((omitNeighbours H Z R m c).take (omitGroupSize D₀ (omitLevel m))).toFinset ≠ R := by
  intro h
  have hpos := omitGroupSize_pos hD m
  have hlen : 0 < ((omitNeighbours H Z R m c).take (omitGroupSize D₀ (omitLevel m))).length := by
    simp only [List.length_take]; omega
  obtain ⟨x, hx⟩ := List.exists_mem_of_length_pos hlen
  have hx1 : x ∈ omitNeighbours H Z R m c := List.mem_of_mem_take hx
  have hx2 := ((mem_omitNeighbours H Z R m c x).1 hx1).1
  apply hx2
  rw [← h]
  exact Finset.mem_union_right _ (List.mem_toFinset.2 hx)

lemma card_lt_omitStep {N : ℕ} (H : Phase → Phase → ℝ) {D₀ : ℝ} (_hD : 0 < D₀) (Z : Config N)
    (R : Finset (Fin N)) (h : omitStep H D₀ Z R ≠ R) :
    R.card < (omitStep H D₀ Z R).card := by
  rcases omitStep_cases H D₀ Z R with ⟨-, h1⟩ | ⟨m, -, c, hk, h1⟩
  · exact absurd h1 h
  · rw [h1] at h ⊢
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_union_left, h.symm⟩)

lemma omitStep_iterate {N : ℕ} (H : Phase → Phase → ℝ) {D₀ : ℝ} (hD : 0 < D₀) (Z : Config N)
    (n : ℕ) :
    omitStep H D₀ Z ((omitStep H D₀ Z)^[n] ∅) = (omitStep H D₀ Z)^[n] ∅ ∨
      n ≤ ((omitStep H D₀ Z)^[n] ∅).card := by
  induction n with
  | zero => right; simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    by_cases hf : omitStep H D₀ Z ((omitStep H D₀ Z)^[n] ∅) = (omitStep H D₀ Z)^[n] ∅
    · left; rw [hf, hf]
    · right
      have := card_lt_omitStep H hD Z _ hf
      rcases ih with ih | ih
      · exact absurd ih hf
      · omega

lemma omitStep_cons {N : ℕ} (H : Phase → Phase → ℝ) {D₀ : ℝ} (_hD : 0 < D₀) (Z : Config N)
    (R : Finset (Fin N))
    (hR : ∃ (l : ℕ) (c : Fin l → Fin N) (m : Fin l → ℕ) (g : Fin l → Finset (Fin N)),
      IsOmitConfig H D₀ Z l c m g ∧ R = Finset.univ.biUnion g) :
    ∃ (l : ℕ) (c : Fin l → Fin N) (m : Fin l → ℕ) (g : Fin l → Finset (Fin N)),
      IsOmitConfig H D₀ Z l c m g ∧ omitStep H D₀ Z R = Finset.univ.biUnion g := by
  rcases omitStep_cases H D₀ Z R with ⟨-, h1⟩ | ⟨m0, hm0, c0, hk, h1⟩
  · rw [h1]; exact hR
  · obtain ⟨l, c, m, g, hcfg, rfl⟩ := hR
    obtain ⟨hm, hdis, hcard, hmem⟩ := hcfg
    set T := ((omitNeighbours H Z (Finset.univ.biUnion g) m0 c0).take
      (omitGroupSize D₀ (omitLevel m0))).toFinset with hT
    have hTmem : ∀ x ∈ T, x ∈ omitNeighbours H Z (Finset.univ.biUnion g) m0 c0 := fun x hx =>
      List.mem_of_mem_take (List.mem_toFinset.1 hx)
    have hTnot : ∀ x ∈ T, x ∉ Finset.univ.biUnion g := fun x hx =>
      ((mem_omitNeighbours H Z _ m0 c0 x).1 (hTmem x hx)).1
    refine ⟨l + 1, Fin.cons c0 c, Fin.cons m0 m, Fin.cons T g, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro a
      induction a using Fin.cases with
      | zero => simpa using hm0
      | succ a => simpa using hm a
    · intro a b hab
      induction a using Fin.cases with
      | zero =>
        induction b using Fin.cases with
        | zero => exact absurd rfl hab
        | succ b =>
          simp only [Fin.cons_zero, Fin.cons_succ]
          rw [Finset.disjoint_left]
          intro x hx hxb
          exact hTnot x hx (Finset.mem_biUnion.2 ⟨b, Finset.mem_univ _, hxb⟩)
      | succ a =>
        induction b using Fin.cases with
        | zero =>
          simp only [Fin.cons_zero, Fin.cons_succ]
          rw [Finset.disjoint_right]
          intro x hx hxa
          exact hTnot x hx (Finset.mem_biUnion.2 ⟨a, Finset.mem_univ _, hxa⟩)
        | succ b =>
          simp only [Fin.cons_succ]
          exact hdis a b (fun h => hab (by rw [h]))
    · intro a
      induction a using Fin.cases with
      | zero =>
        simp only [Fin.cons_zero]
        rw [hT, List.toFinset_card_of_nodup
          ((omitNeighbours_nodup H Z _ m0 c0).sublist (List.take_sublist _ _))]
        simp only [List.length_take]
        omega
      | succ a => simpa using hcard a
    · intro a j
      induction a using Fin.cases with
      | zero =>
        intro hj
        simp only [Fin.cons_zero] at hj ⊢
        have := (mem_omitNeighbours H Z _ m0 c0 j).1 (hTmem j hj)
        exact ⟨this.2.1, this.2.2⟩
      | succ a => simpa using hmem a j
    · rw [h1]
      ext x
      simp [Fin.exists_fin_succ, hT, or_comm]

lemma omitGreedy_iterate_spec {N : ℕ} (H : Phase → Phase → ℝ) {D₀ : ℝ} (hD : 0 < D₀)
    (Z : Config N) (n : ℕ) :
    ∃ (l : ℕ) (c : Fin l → Fin N) (m : Fin l → ℕ) (g : Fin l → Finset (Fin N)),
      IsOmitConfig H D₀ Z l c m g ∧ (omitStep H D₀ Z)^[n] ∅ = Finset.univ.biUnion g := by
  induction n with
  | zero =>
    refine ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, ⟨fun a => a.elim0, fun a => a.elim0,
      fun a => a.elim0, fun a => a.elim0⟩, ?_⟩
    simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact omitStep_cons H hD Z _ ih

lemma omitStep_congr {N : ℕ} (H : Phase → Phase → ℝ) (D₀ : ℝ) (Z Z' : Config N)
    (hZ : ∀ m < omitLevelCount N, ∀ c j,
      (omitLevel m ≤ H (Z c) (Z j) ↔ omitLevel m ≤ H (Z' c) (Z' j))) :
    omitStep H D₀ Z = omitStep H D₀ Z' := by
  funext R
  have hn : ∀ m < omitLevelCount N, ∀ c,
      omitNeighbours H Z R m c = omitNeighbours H Z' R m c := by
    intro m hm c
    unfold omitNeighbours
    apply List.filter_congr
    intro j _
    simp [hZ m hm c j]
  have hf : List.find? (fun mc : ℕ × Fin N => decide (omitGroupSize D₀ (omitLevel mc.1) ≤
        (omitNeighbours H Z R mc.1 mc.2).length))
      ((List.range (omitLevelCount N)).flatMap
        (fun m => (List.finRange N).map (fun c => (m, c)))) =
      List.find? (fun mc : ℕ × Fin N => decide (omitGroupSize D₀ (omitLevel mc.1) ≤
        (omitNeighbours H Z' R mc.1 mc.2).length))
      ((List.range (omitLevelCount N)).flatMap
        (fun m => (List.finRange N).map (fun c => (m, c)))) := by
    apply List.find?_congr rfl
    intro x hx
    simp only [List.mem_flatMap, List.mem_range, List.mem_map] at hx
    obtain ⟨m, hm, c, -, rfl⟩ := hx
    simp [hn m hm c]
  unfold omitStep
  rw [hf]
  split
  · rfl
  · rename_i mc hmc
    have h2 := List.mem_of_find?_eq_some hmc
    simp only [List.mem_flatMap, List.mem_range, List.mem_map] at h2
    obtain ⟨m, hm, c, -, rfl⟩ := h2
    simp [hn m hm c]

/-- The greedy rule is stable after `N` steps (needs `D₀ > 0`: groups are non-empty). -/
theorem omitGreedy_stable {N : ℕ} (H : Phase → Phase → ℝ) {D₀ : ℝ} (hD : 0 < D₀) (Z : Config N) :
    omitStep H D₀ Z (omitGreedy H D₀ Z) = omitGreedy H D₀ Z := by
  unfold omitGreedy
  rcases omitStep_iterate H hD Z N with h | h
  · exact h
  · by_contra hne
    have h1 := card_lt_omitStep H hD Z _ hne
    have h2 := Finset.card_le_univ ((omitStep H D₀ Z)^[N] ∅ ∪ ∅)
    have h3 := Finset.card_le_univ (omitStep H D₀ Z ((omitStep H D₀ Z)^[N] ∅))
    simp only [Fintype.card_fin] at h3
    omega

/-- Maximality: after the greedy rule no centre has `k(u_m)` remaining neighbours at any level
(rev4 "until none is possible"; A.S3.9). -/
theorem omitGreedy_maximal {N : ℕ} (H : Phase → Phase → ℝ) {D₀ : ℝ} (hD : 0 < D₀) (Z : Config N)
    (m : ℕ) (hm : m < omitLevelCount N) (c : Fin N) :
    (Finset.univ.filter (fun j => j ∉ omitGreedy H D₀ Z ∧ j ≠ c ∧
        omitLevel m ≤ H (Z c) (Z j))).card < omitGroupSize D₀ (omitLevel m) := by
  rw [← omitNeighbours_length]
  by_contra hk
  replace hk := not_lt.1 hk
  have hst := omitGreedy_stable H hD Z
  rcases omitStep_cases H D₀ Z (omitGreedy H D₀ Z) with ⟨h1, -⟩ | ⟨m', -, c', hk', h1⟩
  · exact absurd (h1 m hm c) (not_lt.2 hk)
  · exact omitStep_ne_of_le H hD Z _ m' c' hk' (h1 ▸ hst)

/-- Structure of the removed set: a union of `l` disjoint groups as in `IsOmitConfig`
(A.S3.9, the combinatorial input to the union bound A.S3.10). -/
theorem omitGreedy_spec {N : ℕ} (H : Phase → Phase → ℝ) {D₀ : ℝ} (hD : 0 < D₀) (Z : Config N) :
    ∃ (l : ℕ) (c : Fin l → Fin N) (m : Fin l → ℕ) (g : Fin l → Finset (Fin N)),
      IsOmitConfig H D₀ Z l c m g ∧ omitGreedy H D₀ Z = Finset.univ.biUnion g :=
  omitGreedy_iterate_spec H hD Z N

/-- Measurable choice (D3, D8): `Z ↦ omitGreedy H D₀ Z` is measurable for measurable `H`. -/
theorem measurable_omitGreedy {N : ℕ} (H : Phase → Phase → ℝ)
    (hH : Measurable (Function.uncurry H)) (D₀ : ℝ) :
    Measurable (fun Z : Config N => omitGreedy H D₀ Z) := by
  let K := omitLevelCount N
  let B : Config N → (Fin K × Fin N × Fin N → Bool) :=
    fun Z p => decide (omitLevel p.1 ≤ H (Z p.2.1) (Z p.2.2))
  have hB : Measurable B := by
    rw [measurable_pi_iff]
    intro p
    apply measurable_to_bool
    have hm : Measurable (fun Z : Config N => H (Z p.2.1) (Z p.2.2)) :=
      by
      have h2 : Measurable (fun Z : Config N => (Z p.2.1, Z p.2.2)) :=
        (measurable_pi_apply p.2.1).prodMk (measurable_pi_apply p.2.2)
      exact hH.comp h2
    have : (fun Z : Config N => B Z p) ⁻¹' {true} =
        {Z : Config N | omitLevel p.1 ≤ H (Z p.2.1) (Z p.2.2)} := by
      ext Z; simp [B]
    rw [this]
    exact measurableSet_le measurable_const hm
  have hfac : ∀ Z Z' : Config N, B Z = B Z' → omitGreedy H D₀ Z = omitGreedy H D₀ Z' := by
    intro Z Z' h
    have hZ : ∀ m < omitLevelCount N, ∀ c j,
        (omitLevel m ≤ H (Z c) (Z j) ↔ omitLevel m ≤ H (Z' c) (Z' j)) := by
      intro m hm c j
      have := congrFun h (⟨m, hm⟩, c, j)
      simpa [B] using this
    unfold omitGreedy
    rw [omitStep_congr H D₀ Z Z' hZ]
  let F : (Fin K × Fin N × Fin N → Bool) → Finset (Fin N) := fun b =>
    if h : ∃ Z, B Z = b then omitGreedy H D₀ h.choose else ∅
  have hF : ∀ Z, omitGreedy H D₀ Z = F (B Z) := by
    intro Z
    have h : ∃ Z', B Z' = B Z := ⟨Z, rfl⟩
    simp only [F, h, ↓reduceDIte]
    exact (hfac _ _ h.choose_spec).symm
  have hFm : Measurable F := measurable_of_countable F
  have : (fun Z : Config N => omitGreedy H D₀ Z) = F ∘ B := funext hF
  rw [this]
  exact hFm.comp hB

end CoulombCutoff
