module

public import CoulombCutoff.Short.S3Product.OmitGreedy
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Lemma 4, step (5): remaining rows, symmetry

Realises step (5) of the proof of Lemma 4 (rev4 L452-460; node A.S3.13): "all rows towards the
remaining points are now `O(√D₀ log N)`. By symmetry the omitted points contribute in total at most
`O(p √D₀ log N)` to the remaining rows. Omitting also the centres among these with full sum larger
than `D₀` proves the lemma."
Lean form: a deterministic statement about every configuration `Z` and every symmetric
`H` with `0 ≤ H ≤ 2` (the probability enters only through `|R| < p`, A.S3.12), for
`N ≥ N₀`, `D₀ = N^{1/200}`: with `R = omitGreedy H D₀ Z` and `𝒢 = omitGood H D₀ Z`,
(i) rows towards the retained points: `∑_{j∉R, j≠c} H_cj ≤ C √D₀ log N` for every label `c`;
(ii) `|𝒢ᶜ| ≤ C' |R|` (so `O(p)` omitted labels when `|R| < p`);
(iii) the two conclusions of Lemma 4: `max_i ∑_{j∈𝒢, j≠i} H_ij ≤ D₀`, and
`max_{i∈𝒢} ∑_{j≠i} H_ij ≤ D₀`.

Main declarations: `omit_rows_le`, `omit_good_card_le`, `omit_good_rows_le`.
-/

@[expose] public section

namespace CoulombCutoff

/-- `√D₀ = N^{1/400}` for `D₀ = D0Scale N`. -/
lemma sqrt_D0Scale (N : ℕ) : Real.sqrt (D0Scale N) = (N : ℝ) ^ (1 / 400 : ℝ) := by
  unfold D0Scale
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg N)]
  norm_num

/-- `D0Scale N ≥ 1` for `N ≥ 1`. -/
lemma one_le_D0Scale {N : ℕ} (hN : 1 ≤ N) : 1 ≤ D0Scale N :=
  Real.one_le_rpow (by exact_mod_cast hN) (by norm_num)

/-- A polylogarithm bound: for any `C`, `C log N ≤ √D₀` for `N` large. -/
lemma exists_log_le_sqrt_D0Scale (C : ℝ) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → C * Real.log N ≤ Real.sqrt (D0Scale N) := by
  have h1 : Filter.Tendsto (fun x : ℝ => x ^ (1 / 800 : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_rpow_atTop (by norm_num)
  have h2 : ∀ᶠ x : ℝ in Filter.atTop, 800 * |C| + 1 ≤ x ^ (1 / 800 : ℝ) := h1.eventually_ge_atTop _
  have h3 : ∀ᶠ n : ℕ in Filter.atTop, 800 * |C| + 1 ≤ (n : ℝ) ^ (1 / 800 : ℝ) :=
    h2.natCast_atTop
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1 h3
  refine ⟨max N₁ 1, le_max_right _ _, fun N hN => ?_⟩
  have hN1 : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hN2 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hx := hN₁ N hN1
  have hNpos : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hlog : Real.log N ≤ (N : ℝ) ^ (1 / 800 : ℝ) / (1 / 800) :=
    Real.log_le_rpow_div hNpos (by norm_num)
  have hlog0 : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN2)
  have hpow0 : 0 ≤ (N : ℝ) ^ (1 / 800 : ℝ) := Real.rpow_nonneg hNpos _
  rw [sqrt_D0Scale]
  have hsq : (N : ℝ) ^ (1 / 400 : ℝ) = (N : ℝ) ^ (1 / 800 : ℝ) * (N : ℝ) ^ (1 / 800 : ℝ) := by
    rw [← Real.rpow_add' hNpos (by norm_num)]; norm_num
  rw [hsq]
  have hlog' : Real.log N ≤ 800 * (N : ℝ) ^ (1 / 800 : ℝ) := by
    have : (N : ℝ) ^ (1 / 800 : ℝ) / (1 / 800) = 800 * (N : ℝ) ^ (1 / 800 : ℝ) := by ring
    linarith
  calc C * Real.log N ≤ |C| * Real.log N := mul_le_mul_of_nonneg_right (le_abs_self C) hlog0
    _ ≤ |C| * (800 * (N : ℝ) ^ (1 / 800 : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog' (abs_nonneg C)
    _ = (800 * |C|) * (N : ℝ) ^ (1 / 800 : ℝ) := by ring
    _ ≤ (N : ℝ) ^ (1 / 800 : ℝ) * (N : ℝ) ^ (1 / 800 : ℝ) := by
        have : 800 * |C| ≤ (N : ℝ) ^ (1 / 800 : ℝ) := by linarith
        exact mul_le_mul_of_nonneg_right this hpow0

/-- Pointwise dyadic bound: a value in `[0,2]` is at most the lowest level plus twice the
level of the first level it reaches. -/
lemma le_lowest_add_sum_levels (L : ℕ) (hL : 1 ≤ L) (x : ℝ) (_hx0 : 0 ≤ x) (hx2 : x ≤ 2) :
    x ≤ omitLevel (L - 1) +
      ∑ m ∈ Finset.range L, (if omitLevel m ≤ x then 2 * omitLevel m else 0) := by
  have hnn : 0 ≤ ∑ m ∈ Finset.range L, (if omitLevel m ≤ x then 2 * omitLevel m else 0) :=
    Finset.sum_nonneg fun m _ => by split_ifs <;> [exact (mul_pos two_pos (omitLevel_pos m)).le; exact le_rfl]
  by_cases hlow : x < omitLevel (L - 1)
  · linarith
  · push Not at hlow
    have hex : ∃ m, omitLevel m ≤ x := ⟨L - 1, hlow⟩
    classical
    set m0 := Nat.find hex with hm0
    have hm0s : omitLevel m0 ≤ x := Nat.find_spec hex
    have hm0L : m0 ≤ L - 1 := Nat.find_min' hex hlow
    have hbound : x ≤ 2 * omitLevel m0 := by
      rcases Nat.eq_zero_or_pos m0 with h | h
      · rw [h]; unfold omitLevel; norm_num; linarith
      · have hlt : ¬ omitLevel (m0 - 1) ≤ x := Nat.find_min hex (by omega)
        push Not at hlt
        have : omitLevel (m0 - 1) = 2 * omitLevel m0 := by
          obtain ⟨k, hk⟩ : ∃ k, m0 = k + 1 := ⟨m0 - 1, by omega⟩
          rw [hk]
          simp only [omitLevel, Nat.add_sub_cancel, pow_succ]
          ring
        linarith
    have hterm : 2 * omitLevel m0 ≤
        ∑ m ∈ Finset.range L, (if omitLevel m ≤ x then 2 * omitLevel m else 0) := by
      have hmem : m0 ∈ Finset.range L := Finset.mem_range.2 (by omega)
      have := Finset.single_le_sum (f := fun m => (if omitLevel m ≤ x then 2 * omitLevel m else 0))
        (fun m _ => by split_ifs <;> [exact (mul_pos two_pos (omitLevel_pos m)).le; exact le_rfl]) hmem
      simpa [hm0s] using this
    have : 0 ≤ omitLevel (L - 1) := (omitLevel_pos _).le
    linarith

/-- Rows towards the retained points (A.S3.13 (i)): from maximality of the greedy rule
(`omitGreedy_maximal`), at most `k(u) - 1 ≤ √D₀/u` neighbours at each of the `O(log N)` levels,
and the labels below the lowest level contribute `≤ 2 N^{-2}`. -/
theorem omit_rows_le : ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N → ∀ (H : Phase → Phase → ℝ),
    (∀ z z', 0 ≤ H z z' ∧ H z z' ≤ 2) → ∀ D₀ : ℝ, 1 ≤ D₀ → ∀ Z : Config N, ∀ c : Fin N,
      ∑ j ∈ (Finset.univ \ omitGreedy H D₀ Z).erase c, H (Z c) (Z j) ≤
        C * Real.sqrt D₀ * Real.log N := by
  refine ⟨18, fun N hN H hH D₀ hD Z c => ?_⟩
  have hD0 : 0 < D₀ := by linarith
  set R := omitGreedy H D₀ Z with hR
  set S := (Finset.univ \ R).erase c with hS
  set L := omitLevelCount N with hLdef
  have hL1 : 1 ≤ L := by simp [hLdef, omitLevelCount]
  have hsq1 : 1 ≤ Real.sqrt D₀ := by rw [Real.one_le_sqrt]; exact hD
  have hT : ∀ m ∈ Finset.range L,
      ((S.filter (fun j => omitLevel m ≤ H (Z c) (Z j))).card : ℝ) < Real.sqrt D₀ / omitLevel m := by
    intro m hm
    have hmax := omitGreedy_maximal H hD0 Z m (Finset.mem_range.1 hm) c
    have heq : S.filter (fun j => omitLevel m ≤ H (Z c) (Z j)) =
        Finset.univ.filter (fun j => j ∉ omitGreedy H D₀ Z ∧ j ≠ c ∧
          omitLevel m ≤ H (Z c) (Z j)) := by
      ext j; simp [hS, hR]; tauto
    rw [heq]
    unfold omitGroupSize at hmax
    exact Nat.lt_ceil.1 hmax
  have hpt : ∀ j ∈ S, H (Z c) (Z j) ≤ omitLevel (L - 1) +
      ∑ m ∈ Finset.range L, (if omitLevel m ≤ H (Z c) (Z j) then 2 * omitLevel m else 0) :=
    fun j _ => le_lowest_add_sum_levels L hL1 _ (hH _ _).1 (hH _ _).2
  have hsum : ∑ j ∈ S, H (Z c) (Z j) ≤ S.card * omitLevel (L - 1) +
      ∑ m ∈ Finset.range L, 2 * omitLevel m *
        ((S.filter (fun j => omitLevel m ≤ H (Z c) (Z j))).card : ℝ) := by
    calc ∑ j ∈ S, H (Z c) (Z j)
        ≤ ∑ j ∈ S, (omitLevel (L - 1) + ∑ m ∈ Finset.range L,
            (if omitLevel m ≤ H (Z c) (Z j) then 2 * omitLevel m else 0)) :=
          Finset.sum_le_sum hpt
      _ = S.card * omitLevel (L - 1) + ∑ m ∈ Finset.range L, ∑ j ∈ S,
            (if omitLevel m ≤ H (Z c) (Z j) then 2 * omitLevel m else 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_comm]; simp
      _ = _ := by
          congr 1
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [← Finset.sum_filter]; simp [mul_comm]
  have hlow : (S.card : ℝ) * omitLevel (L - 1) ≤ 1 := by
    have hS : (S.card : ℝ) ≤ N := by
      have := Finset.card_le_univ S
      simp only [Fintype.card_fin] at this
      exact_mod_cast this
    have hlev : omitLevel (L - 1) < 2 / (N : ℝ) ^ 3 := by
      have hNpos : (0 : ℝ) < N := by positivity
      have h1 : N ^ 3 < 2 ^ (Nat.log 2 (N ^ 3)).succ := Nat.lt_pow_succ_log_self (by norm_num) _
      have h1' : ((N : ℝ)) ^ 3 < 2 ^ (Nat.log 2 (N ^ 3) + 1) := by exact_mod_cast h1
      have : L - 1 = Nat.log 2 (N ^ 3) + 1 := by simp [hLdef, omitLevelCount]
      rw [this]
      unfold omitLevel
      rw [lt_div_iff₀ (by positivity)]
      calc 2 * (1 / 2 : ℝ) ^ (Nat.log 2 (N ^ 3) + 1) * (N : ℝ) ^ 3
          < 2 * (1 / 2 : ℝ) ^ (Nat.log 2 (N ^ 3) + 1) * 2 ^ (Nat.log 2 (N ^ 3) + 1) :=
            mul_lt_mul_of_pos_left h1' (by positivity)
        _ = 2 := by rw [mul_assoc, ← mul_pow]; norm_num
    have hNpos : (0 : ℝ) < N := by positivity
    have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    calc (S.card : ℝ) * omitLevel (L - 1) ≤ N * (2 / (N : ℝ) ^ 3) :=
          mul_le_mul hS hlev.le (omitLevel_pos _).le hNpos.le
      _ = 2 / (N : ℝ) ^ 2 := by field_simp
      _ ≤ 1 := by
          rw [div_le_one (by positivity)]; nlinarith
  have hup : ∑ m ∈ Finset.range L, 2 * omitLevel m *
        ((S.filter (fun j => omitLevel m ≤ H (Z c) (Z j))).card : ℝ) ≤
      ∑ m ∈ Finset.range L, 2 * Real.sqrt D₀ := by
    refine Finset.sum_le_sum fun m hm => ?_
    have := hT m hm
    have hu := omitLevel_pos m
    rw [lt_div_iff₀ hu] at this
    nlinarith
  have hLle : (L : ℝ) ≤ 8 * Real.log N := by
    have hlog2 := Real.log_two_gt_d9
    have hNpos : (0 : ℝ) < N := by positivity
    have hlogN : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) (by exact_mod_cast hN)
    have hk : (Nat.log 2 (N ^ 3) : ℝ) * Real.log 2 ≤ 3 * Real.log N := by
      have h := Nat.pow_log_le_self 2 (x := N ^ 3) (by positivity)
      have h' : (2 : ℝ) ^ (Nat.log 2 (N ^ 3)) ≤ (N : ℝ) ^ 3 := by exact_mod_cast h
      have := Real.log_le_log (by positivity) h'
      rwa [Real.log_pow, Real.log_pow] at this
    have hL' : (L : ℝ) = Nat.log 2 (N ^ 3) + 2 := by simp [hLdef, omitLevelCount]
    rw [hL']
    set k : ℝ := (Nat.log 2 (N ^ 3) : ℝ)
    have hk0 : 0 ≤ k := Nat.cast_nonneg _
    nlinarith
  have hlogN : 0.69 ≤ Real.log N := by
    have hlog2 := Real.log_two_gt_d9
    have hlogN : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) (by exact_mod_cast hN)
    linarith
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hup
  have : 2 * Real.sqrt D₀ * L ≤ 16 * Real.sqrt D₀ * Real.log N := by nlinarith
  nlinarith

/-- Number of omitted labels (A.S3.13 (ii)): by symmetry `∑_{i∉R}∑_{j∈R} H_ij ≤ |R|·C√D₀ log N`,
so at most `2|R| C √D₀ log N / D₀ ≤ |R|` retained labels have row sum `> D₀`, for `D₀ = N^{1/200}`
and `N ≥ N₀`; hence `|𝒢ᶜ| ≤ C' |R|`. -/
theorem omit_good_card_le : ∃ C' : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ (H : Phase → Phase → ℝ),
    (∀ z z', H z z' = H z' z) → (∀ z z', 0 ≤ H z z' ∧ H z z' ≤ 2) → ∀ Z : Config N,
      (((omitGood H (D0Scale N) Z)ᶜ.card : ℕ) : ℝ) ≤ C' * (omitGreedy H (D0Scale N) Z).card := by
  obtain ⟨C, hC⟩ := omit_rows_le
  obtain ⟨N₁, hN₁, hlog⟩ := exists_log_le_sqrt_D0Scale (2 * |C|)
  refine ⟨2, max N₁ 2, fun N hN H hsymm hH Z => ?_⟩
  have hN1 : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hN
  set D := D0Scale N with hDdef
  have hD1 : 1 ≤ D := one_le_D0Scale (by omega)
  have hD0 : 0 < D := by linarith
  set R := omitGreedy H D Z with hR
  have hsqrt0 : 0 ≤ Real.sqrt D := Real.sqrt_nonneg _
  have hsqsq : Real.sqrt D * Real.sqrt D = D := Real.mul_self_sqrt hD0.le
  have hlogN0 : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hrow : ∀ c : Fin N, ∑ j ∈ (Finset.univ \ R).erase c, H (Z c) (Z j) ≤ D / 2 := by
    intro c
    have h1 := hC N hN2 H hH D hD1 Z c
    have h2 : C * Real.sqrt D * Real.log N ≤ |C| * Real.sqrt D * Real.log N := by
      apply mul_le_mul_of_nonneg_right _ hlogN0
      exact mul_le_mul_of_nonneg_right (le_abs_self C) hsqrt0
    have h3 := hlog N hN1
    have h4 : |C| * Real.sqrt D * Real.log N = Real.sqrt D * (|C| * Real.log N) := by ring
    have h5 : Real.sqrt D * (2 * |C| * Real.log N) ≤ Real.sqrt D * Real.sqrt D :=
      mul_le_mul_of_nonneg_left h3 hsqrt0
    nlinarith
  set B := (Finset.univ \ R).filter (fun i => D < ∑ j ∈ Finset.univ.erase i, H (Z i) (Z j)) with hB
  have hsub : (omitGood H D Z)ᶜ ⊆ R ∪ B := by
    intro i hi
    simp only [omitGood, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
      not_and, not_le] at hi
    simp only [Finset.mem_union, hB, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ,
      true_and]
    by_cases h : i ∈ R
    · exact Or.inl h
    · exact Or.inr ⟨h, hi h⟩
  have hBcard : B.card ≤ R.card := by
    have hbig : ∀ i ∈ B, D / 2 ≤ ∑ j ∈ R, H (Z i) (Z j) := by
      intro i hi
      simp only [hB, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and] at hi
      obtain ⟨hiR, hiD⟩ := hi
      have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ.erase i)
        (fun j => j ∈ R) (fun j => H (Z i) (Z j))
      have e1 : (Finset.univ.erase i).filter (fun j => j ∈ R) = R := by
        ext j; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
        constructor
        · exact fun h => h.2
        · exact fun h => ⟨fun hj => hiR (hj ▸ h), h⟩
      have e2 : (Finset.univ.erase i).filter (fun j => ¬ j ∈ R) = (Finset.univ \ R).erase i := by
        ext j; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
          Finset.mem_sdiff, true_and]
      rw [e1, e2] at hsplit
      have := hrow i
      linarith
    have hsmall : ∀ j ∈ R, ∑ i ∈ B, H (Z j) (Z i) ≤ D / 2 := by
      intro j hj
      refine le_trans ?_ (hrow j)
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro i hi
        simp only [hB, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and] at hi
        simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ, true_and]
        exact ⟨fun h => hi.1 (h ▸ hj), hi.1⟩
      · intro i _ _; exact (hH _ _).1
    have h1 : (B.card : ℝ) * (D / 2) ≤ ∑ i ∈ B, ∑ j ∈ R, H (Z i) (Z j) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum hbig
    have h2 : ∑ i ∈ B, ∑ j ∈ R, H (Z i) (Z j) = ∑ j ∈ R, ∑ i ∈ B, H (Z j) (Z i) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => hsymm _ _
    have h3 : ∑ j ∈ R, ∑ i ∈ B, H (Z j) (Z i) ≤ (R.card : ℝ) * (D / 2) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum hsmall
    have h4 : (B.card : ℝ) * (D / 2) ≤ (R.card : ℝ) * (D / 2) := by linarith
    have h5 := le_of_mul_le_mul_right h4 (by linarith)
    exact_mod_cast h5
  have := (Finset.card_le_card hsub).trans (Finset.card_union_le R B)
  have h6 : ((omitGood H D Z)ᶜ.card : ℝ) ≤ R.card + B.card := by exact_mod_cast this
  have h7 : (B.card : ℝ) ≤ R.card := by exact_mod_cast hBcard
  linarith

/-- The two conclusions of Lemma 4 (A.S3.13 (iii)): `∀ i, ∑_{j∈𝒢, j≠i} H_ij ≤ D₀` and
`∀ i ∈ 𝒢, ∑_{j≠i} H_ij ≤ D₀`, for `N ≥ N₀`. -/
theorem omit_good_rows_le : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ (H : Phase → Phase → ℝ),
    (∀ z z', 0 ≤ H z z' ∧ H z z' ≤ 2) → ∀ Z : Config N,
      (∀ i, ∑ j ∈ (omitGood H (D0Scale N) Z).erase i, H (Z i) (Z j) ≤ D0Scale N) ∧
      (∀ i ∈ omitGood H (D0Scale N) Z, ∑ j ∈ Finset.univ.erase i, H (Z i) (Z j) ≤ D0Scale N) := by
  obtain ⟨C, hC⟩ := omit_rows_le
  obtain ⟨N₁, hN₁, hlog⟩ := exists_log_le_sqrt_D0Scale (2 * |C|)
  refine ⟨max N₁ 2, fun N hN H hH Z => ⟨fun i => ?_, fun i hi => ?_⟩⟩
  · have hN1 : N₁ ≤ N := le_trans (le_max_left _ _) hN
    have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hN
    have hD1 : 1 ≤ D0Scale N := one_le_D0Scale (by omega)
    have hD0 : 0 < D0Scale N := by linarith
    have hsqrt0 : 0 ≤ Real.sqrt (D0Scale N) := Real.sqrt_nonneg _
    have hsqsq : Real.sqrt (D0Scale N) * Real.sqrt (D0Scale N) = D0Scale N :=
      Real.mul_self_sqrt hD0.le
    have hlogN0 : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
    have h1 := hC N hN2 H hH (D0Scale N) hD1 Z i
    have hsub : (omitGood H (D0Scale N) Z).erase i ⊆
        (Finset.univ \ omitGreedy H (D0Scale N) Z).erase i := by
      intro j hj
      simp only [omitGood, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_sdiff] at hj ⊢
      exact ⟨hj.1, hj.2.1⟩
    have h0 : ∑ j ∈ (omitGood H (D0Scale N) Z).erase i, H (Z i) (Z j) ≤
        ∑ j ∈ (Finset.univ \ omitGreedy H (D0Scale N) Z).erase i, H (Z i) (Z j) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => (hH _ _).1
    have h2 : C * Real.sqrt (D0Scale N) * Real.log N ≤
        |C| * Real.sqrt (D0Scale N) * Real.log N := by
      apply mul_le_mul_of_nonneg_right _ hlogN0
      exact mul_le_mul_of_nonneg_right (le_abs_self C) hsqrt0
    have h3 := hlog N hN1
    have h5 : Real.sqrt (D0Scale N) * (2 * |C| * Real.log N) ≤
        Real.sqrt (D0Scale N) * Real.sqrt (D0Scale N) :=
      mul_le_mul_of_nonneg_left h3 hsqrt0
    nlinarith
  · simp only [omitGood, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact hi.2

end CoulombCutoff
