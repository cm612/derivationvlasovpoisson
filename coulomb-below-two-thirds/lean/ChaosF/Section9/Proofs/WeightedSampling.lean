module

public import ChaosF.Section9.LongDefs

/-! # Part F, Section 9.1: weighted sampling (`weighted_sampling`)

Derandomised greedy choice.  Let `𝒰` be a family of sets each of weight `≥ A`, and `Ω ≥ Σ ω`.  Some index `i` lies in at least `(A/Ω)|𝒰|`
of the sets (double counting with the weights `ω`); removing the sets containing `i` leaves at most `(1 - A/Ω)|𝒰|` sets.  After `k` steps
at most `(1 - A/Ω)^k |𝒯|` sets are unhit, and `k > m log N · Ω/A` makes this `< 1` when `|𝒯| ≤ N^m`.  Helper prefix `ws_`. -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set Classical
open scoped ENNReal

namespace S9

section WS

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Some index lies in at least `(A/Ω)|𝒰|` of the sets of `𝒰` (weighted double counting). -/
lemma ws_pick (ω : ι → ℝ) (hω : ∀ i, 0 ≤ ω i) (Ω A : ℝ) (hSum : ∑ i, ω i ≤ Ω) (hΩ : 0 < Ω) (hA : 0 < A)
    (𝒰 : Finset (Finset ι)) (h𝒰 : ∀ S ∈ 𝒰, A ≤ ∑ i ∈ S, ω i) (hne : 𝒰.Nonempty) :
    ∃ i : ι, A / Ω * (𝒰.card : ℝ) ≤ ((𝒰.filter fun S => i ∈ S).card : ℝ) := by
  obtain ⟨S0, hS0⟩ := hne
  have hι : ∃ i₀ : ι, i₀ ∈ S0 := by
    by_contra hcon
    push_neg at hcon
    have h0 : ∑ i ∈ S0, ω i = 0 := Finset.sum_eq_zero fun i hi => absurd hi (hcon i)
    linarith [h𝒰 S0 hS0]
  obtain ⟨i₀, _⟩ := hι
  have hdouble : A * (𝒰.card : ℝ) ≤ ∑ i, ω i * ((𝒰.filter fun S => i ∈ S).card : ℝ) := by
    have hswap : ∑ i, ω i * ((𝒰.filter fun S => i ∈ S).card : ℝ) = ∑ S ∈ 𝒰, ∑ i ∈ S, ω i := by
      have h1 : ∀ i, ω i * ((𝒰.filter fun S => i ∈ S).card : ℝ) =
          ∑ S ∈ 𝒰, (if i ∈ S then ω i else 0) := by
        intro i
        rw [Finset.card_filter]
        push_cast
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro S _
        split_ifs <;> simp
      simp_rw [h1]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro S _
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [hswap]
    calc A * (𝒰.card : ℝ) = ∑ _S ∈ 𝒰, A := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ S ∈ 𝒰, ∑ i ∈ S, ω i := Finset.sum_le_sum h𝒰
  obtain ⟨iStar, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset ι)
    (fun i => ((𝒰.filter fun S => i ∈ S).card : ℝ)) ⟨i₀, Finset.mem_univ _⟩
  refine ⟨iStar, ?_⟩
  have hup : ∑ i, ω i * ((𝒰.filter fun S => i ∈ S).card : ℝ) ≤
      ∑ i, ω i * ((𝒰.filter fun S => iStar ∈ S).card : ℝ) :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hmax i (Finset.mem_univ _)) (hω i)
  have hsc : ∑ i, ω i * ((𝒰.filter fun S => iStar ∈ S).card : ℝ) =
      (∑ i, ω i) * ((𝒰.filter fun S => iStar ∈ S).card : ℝ) := by
    rw [Finset.sum_mul]
  have hc0 : (0:ℝ) ≤ ((𝒰.filter fun S => iStar ∈ S).card : ℝ) := Nat.cast_nonneg _
  have hfin : A * (𝒰.card : ℝ) ≤ Ω * ((𝒰.filter fun S => iStar ∈ S).card : ℝ) := by
    have := mul_le_mul_of_nonneg_right hSum hc0
    linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ hΩ]
  linarith

/-- Greedy covering: after `k` choices of indices, at most `(1 - A/Ω)^k |𝒰|` sets of `𝒰` are unhit, and at most `k` indices are used. -/
lemma ws_greedy (ω : ι → ℝ) (hω : ∀ i, 0 ≤ ω i) (Ω A : ℝ) (hSum : ∑ i, ω i ≤ Ω) (hΩ : 0 < Ω) (hA : 0 < A)
    (hAΩ : A ≤ Ω) (k : ℕ) :
    ∀ 𝒰 : Finset (Finset ι), (∀ S ∈ 𝒰, A ≤ ∑ i ∈ S, ω i) →
      ∃ L : Finset ι, L.card ≤ k ∧
        ((𝒰.filter fun S => ∀ i ∈ S, i ∉ L).card : ℝ) ≤ (1 - A / Ω) ^ k * (𝒰.card : ℝ) := by
  have hx1 : A / Ω ≤ 1 := (div_le_one hΩ).2 hAΩ
  have hpos : 0 ≤ 1 - A / Ω := sub_nonneg.2 hx1
  induction k with
  | zero =>
    intro 𝒰 _
    refine ⟨∅, by simp, ?_⟩
    simp
  | succ k ih =>
    intro 𝒰 h𝒰
    rcases 𝒰.eq_empty_or_nonempty with hE | hne
    · refine ⟨∅, by simp, ?_⟩
      simp [hE]
    · obtain ⟨i, hi⟩ := ws_pick ω hω Ω A hSum hΩ hA 𝒰 h𝒰 hne
      have hsplit := Finset.card_filter_add_card_filter_not (s := 𝒰) (fun S => i ∈ S)
      have hsplitR : ((𝒰.filter fun S => i ∈ S).card : ℝ) + ((𝒰.filter fun S => ¬ i ∈ S).card : ℝ)
          = (𝒰.card : ℝ) := by exact_mod_cast hsplit
      have hcard : ((𝒰.filter fun S => i ∉ S).card : ℝ) ≤ (1 - A / Ω) * (𝒰.card : ℝ) := by
        have : ((𝒰.filter fun S => i ∉ S).card : ℝ) = ((𝒰.filter fun S => ¬ i ∈ S).card : ℝ) := rfl
        rw [this]
        linarith
      obtain ⟨L', hL'card, hL'⟩ := ih (𝒰.filter fun S => i ∉ S)
        (fun S hS => h𝒰 S (Finset.mem_filter.1 hS).1)
      refine ⟨insert i L', ?_, ?_⟩
      · exact (Finset.card_insert_le _ _).trans (by omega)
      · have hsub : 𝒰.filter (fun S => ∀ j ∈ S, j ∉ insert i L') ⊆
            (𝒰.filter fun S => i ∉ S).filter (fun S => ∀ j ∈ S, j ∉ L') := by
          intro S hS
          obtain ⟨hSU, hSh⟩ := Finset.mem_filter.1 hS
          have hiS : i ∉ S := fun h => hSh i h (Finset.mem_insert_self _ _)
          exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hSU, hiS⟩,
            fun j hj hjL => hSh j hj (Finset.mem_insert_of_mem hjL)⟩
        have h1 : ((𝒰.filter fun S => ∀ j ∈ S, j ∉ insert i L').card : ℝ) ≤
            (((𝒰.filter fun S => i ∉ S).filter fun S => ∀ j ∈ S, j ∉ L').card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
        have hpow : 0 ≤ (1 - A / Ω) ^ k := pow_nonneg hpos k
        calc ((𝒰.filter fun S => ∀ j ∈ S, j ∉ insert i L').card : ℝ)
            ≤ (((𝒰.filter fun S => i ∉ S).filter fun S => ∀ j ∈ S, j ∉ L').card : ℝ) := h1
          _ ≤ (1 - A / Ω) ^ k * ((𝒰.filter fun S => i ∉ S).card : ℝ) := hL'
          _ ≤ (1 - A / Ω) ^ k * ((1 - A / Ω) * (𝒰.card : ℝ)) := mul_le_mul_of_nonneg_left hcard hpow
          _ = (1 - A / Ω) ^ (k + 1) * (𝒰.card : ℝ) := by ring

end WS

/-- **Weighted sampling** (`weighted_sampling`).  Proof: greedy choice (`ws_greedy`) with `k = ⌊m log N Ω/A⌋ + 1` steps. -/
theorem weighted_sampling_proof (m : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → ∀ (ι : Type) [Fintype ι] (ω : ι → ℝ) (Ω A : ℝ), (∀ i, 0 ≤ ω i) → ∑ i, ω i ≤ Ω → 0 < A →
    ∀ 𝒯 : Finset (Finset ι), (𝒯.card : ℝ) ≤ (N : ℝ) ^ m → (∀ S ∈ 𝒯, A ≤ ∑ i ∈ S, ω i) →
      ∃ Lst : Finset ι, (Lst.card : ℝ) ≤ C * (logScale N * Ω / A + 1) ∧ ∀ S ∈ 𝒯, ∃ i ∈ S, i ∈ Lst := by
  refine ⟨(m:ℝ) + 1, by positivity, fun N hN ι _ ω Ω A hω hSum hA 𝒯 hcard hS => ?_⟩
  classical
  have hΩ0 : 0 ≤ Ω := le_trans (Finset.sum_nonneg fun i _ => hω i) hSum
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hN2 : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0:ℝ) < N := by linarith
  have hLS : Real.log N ≤ logScale N := by
    unfold logScale RepulsiveChaos.logScale
    exact Real.log_le_log (by linarith) (by linarith)
  have hLS0 : 0 ≤ logScale N := by
    unfold logScale RepulsiveChaos.logScale
    exact Real.log_nonneg (by linarith)
  have hlog : 0 ≤ Real.log N := Real.log_nonneg hN1
  have hY0 : 0 ≤ logScale N * Ω / A := div_nonneg (mul_nonneg hLS0 hΩ0) hA.le
  have hm0 : (0:ℝ) ≤ (m:ℝ) := Nat.cast_nonneg m
  rcases 𝒯.eq_empty_or_nonempty with hE | hne
  · refine ⟨∅, ?_, fun S hS => ?_⟩
    · rw [Finset.card_empty, Nat.cast_zero]
      exact mul_nonneg (by linarith) (by linarith)
    · simp [hE] at hS
  · obtain ⟨S0, hS0⟩ := hne
    have hAΩ : A ≤ Ω := le_trans (hS S0 hS0) (le_trans (Finset.sum_le_univ_sum_of_nonneg fun i => hω i) hSum)
    have hΩpos : 0 < Ω := lt_of_lt_of_le hA hAΩ
    obtain ⟨n, hn⟩ : ∃ n : ℕ, n = ⌊(m:ℝ) * Real.log N * Ω / A⌋₊ + 1 := ⟨_, rfl⟩
    have hy0 : 0 ≤ (m:ℝ) * Real.log N * Ω / A :=
      div_nonneg (mul_nonneg (mul_nonneg hm0 hlog) hΩ0) hA.le
    obtain ⟨L, hLcard, hL⟩ := ws_greedy ω hω Ω A hSum hΩpos hA hAΩ n 𝒯 hS
    have hx0 : 0 < A / Ω := div_pos hA hΩpos
    have hx1 : A / Ω ≤ 1 := (div_le_one hΩpos).2 hAΩ
    have hpow : (1 - A / Ω) ^ n ≤ Real.exp (n * (-(A / Ω))) := by
      rw [Real.exp_natCast_mul]
      exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-(A / Ω))]) n
    have hNm : (N:ℝ) ^ m = Real.exp (m * Real.log N) := by
      rw [Real.exp_natCast_mul, Real.exp_log hN0]
    have hnx : (m:ℝ) * Real.log N < n * (A / Ω) := by
      have hlt : (m:ℝ) * Real.log N * Ω / A < n := by
        rw [hn]
        exact_mod_cast Nat.lt_floor_add_one _
      have hid : ((m:ℝ) * Real.log N * Ω / A) * (A / Ω) = (m:ℝ) * Real.log N := by
        field_simp
      calc (m:ℝ) * Real.log N = ((m:ℝ) * Real.log N * Ω / A) * (A / Ω) := hid.symm
        _ < n * (A / Ω) := mul_lt_mul_of_pos_right hlt hx0
    have hexp : Real.exp (n * (-(A / Ω))) * Real.exp (m * Real.log N) < 1 := by
      rw [← Real.exp_add, Real.exp_lt_one_iff]
      linarith
    have hbound : ((𝒯.filter fun S => ∀ i ∈ S, i ∉ L).card : ℝ) < 1 := by
      calc ((𝒯.filter fun S => ∀ i ∈ S, i ∉ L).card : ℝ)
          ≤ (1 - A / Ω) ^ n * (𝒯.card : ℝ) := hL
        _ ≤ Real.exp (n * (-(A / Ω))) * (N:ℝ) ^ m :=
            mul_le_mul hpow hcard (by positivity) (by positivity)
        _ = Real.exp (n * (-(A / Ω))) * Real.exp (m * Real.log N) := by rw [hNm]
        _ < 1 := hexp
    have hzero : (𝒯.filter fun S => ∀ i ∈ S, i ∉ L).card = 0 := by
      have h1 : (𝒯.filter fun S => ∀ i ∈ S, i ∉ L).card < 1 := by exact_mod_cast hbound
      exact Nat.lt_one_iff.1 h1
    refine ⟨L, ?_, fun S hS => ?_⟩
    · have hLn : (L.card : ℝ) ≤ n := by exact_mod_cast hLcard
      have hnle : (n : ℝ) ≤ (m:ℝ) * Real.log N * Ω / A + 1 := by
        rw [hn]
        push_cast
        have := Nat.floor_le hy0
        linarith
      have hr : Real.log N * Ω / A ≤ logScale N * Ω / A :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hLS hΩ0) hA.le
      have hmY : (m:ℝ) * Real.log N * Ω / A ≤ (m:ℝ) * (logScale N * Ω / A) := by
        calc (m:ℝ) * Real.log N * Ω / A = (m:ℝ) * (Real.log N * Ω / A) := by ring
          _ ≤ (m:ℝ) * (logScale N * Ω / A) := mul_le_mul_of_nonneg_left hr hm0
      nlinarith
    · by_contra hcon
      push_neg at hcon
      have hmem : S ∈ 𝒯.filter fun S => ∀ i ∈ S, i ∉ L := Finset.mem_filter.2 ⟨hS, hcon⟩
      have hpos := Finset.card_pos.2 ⟨S, hmem⟩
      omega

end S9

end ChaosF
