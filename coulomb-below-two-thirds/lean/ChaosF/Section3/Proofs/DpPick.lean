module

public import ChaosF.Section3.Proofs.DpSingle

/-! # Part F, Section 3: the choice of the dyadic triple and the pigeonhole (prefix `dp_`)

`DpPartners` records the partners of a recipient `j` in one dyadic class (level `lf` of the impulse `𝒜_i` of the partner,
speed class `lU` of its initial relative velocity, and level `lg` of the target), with at least `M` contribution times.
`dp_dyadic` gives the dyadic classes of a positive number, and `dp_pigeon` is the pigeonhole step: a total impulse
`A` split over the classes, each class with a bound `a k` on the integral of each partner, forces one class with at
least `A/(|K| a k)` partners. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology

variable {N : ℕ}

/-- The partners of `j` in one dyadic class: `lf` for `𝒜_i`, `lU` for the initial relative speed, `lg` for `max(δ°_j, 𝒜_j)`. -/
structure DpPartners (D : Block N) (H : Entries N) (j : Fin N) (uj : ℝ) (lg lf lU : ℕ) (b' M : ℝ)
    (Pn : Finset (Fin N)) (τ : Fin N → ℝ) : Prop where
  card : M ≤ (Pn.card : ℝ)
  time : ∀ i ∈ Pn, τ i ∈ Icc 0 uj
  disp : ∀ i ∈ Pn, H.Displaced D (τ i) i ∧ i ∉ D.grp j
  close : ∀ i ∈ Pn, D.r (τ i) i j ≤ b'
  level : ∀ i ∈ Pn, 2 ^ lf * sc ed0 N ≤ H.Amax D (τ i) i ∧ H.Amax D (τ i) i ≤ 2 ^ (lf + 1) * sc ed0 N
  speed : ∀ i ∈ Pn, 2 ^ lU * sc eU N ≤ ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ ∧
    ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ ≤ 2 ^ (lU + 1) * sc eU N
  own : 2 ^ lg * sc ed0 N ≤ max (D.δ₀ j) (H.Amax D uj j) ∧ max (D.δ₀ j) (H.Amax D uj j) ≤ 2 ^ (lg + 1) * sc ed0 N

/-- Dyadic classes: every `x ≥ d > 0` lies in `[2^l d, 2^(l+1) d]` for some natural `l`. -/
lemma dp_dyadic {d x : ℝ} (hd : 0 < d) (hx : d ≤ x) : ∃ l : ℕ, 2 ^ l * d ≤ x ∧ x ≤ 2 ^ (l + 1) * d := by
  have hq : 1 ≤ x / d := by rw [le_div_iff₀ hd]; linarith
  have hk1 : 1 ≤ ⌊x / d⌋₊ := Nat.le_floor (by simpa using hq)
  have hkpos : ⌊x / d⌋₊ ≠ 0 := by omega
  have hA : 2 ^ Nat.log 2 ⌊x / d⌋₊ ≤ ⌊x / d⌋₊ := Nat.pow_log_le_self 2 hkpos
  have hB : ⌊x / d⌋₊ < 2 ^ (Nat.log 2 ⌊x / d⌋₊ + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hfl1 : ((⌊x / d⌋₊ : ℕ) : ℝ) ≤ x / d := Nat.floor_le (by positivity)
  have hfl2 : x / d < ((⌊x / d⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
  have hA' : (2 : ℝ) ^ Nat.log 2 ⌊x / d⌋₊ ≤ ((⌊x / d⌋₊ : ℕ) : ℝ) := by exact_mod_cast hA
  have hB' : ((⌊x / d⌋₊ : ℕ) : ℝ) + 1 ≤ (2 : ℝ) ^ (Nat.log 2 ⌊x / d⌋₊ + 1) := by
    have : ⌊x / d⌋₊ + 1 ≤ 2 ^ (Nat.log 2 ⌊x / d⌋₊ + 1) := hB
    exact_mod_cast this
  refine ⟨Nat.log 2 ⌊x / d⌋₊, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_right (hA'.trans hfl1) hd.le
    rwa [div_mul_cancel₀ _ hd.ne'] at this
  · have := mul_le_mul_of_nonneg_right ((lt_of_lt_of_le hfl2 hB').le) hd.le
    rwa [div_mul_cancel₀ _ hd.ne'] at this

/-- **Pigeonhole** (`dp_pigeon`): the impulse `A` of the partners `I`, which is at most the sum over the classes `K` of
the integrals of the partners over their class sets, forces a class `k` with `A/(|K| a k)` partners whose class set is nonempty. -/
lemma dp_pigeon {ι κ : Type*} (I : Finset ι) (K : Finset κ) (hK : K.Nonempty) (u₀ A : ℝ) (F : ι → ℝ → ℝ)
    (Q : ι → κ → Set ℝ) (a : κ → ℝ) (ha : ∀ k ∈ K, 0 < a k)
    (hQm : ∀ i ∈ I, ∀ k ∈ K, MeasurableSet (Q i k)) (hQsub : ∀ i ∈ I, ∀ k ∈ K, Q i k ⊆ Icc 0 u₀)
    (hF0 : ∀ i ∈ I, ∀ u, 0 ≤ F i u) (hFi : ∀ i ∈ I, IntegrableOn (F i) (Icc 0 u₀))
    (hcov : ∀ i ∈ I, ∀ u ∈ Icc 0 u₀, F i u ≠ 0 → ∃ k ∈ K, u ∈ Q i k)
    (hbd : ∀ i ∈ I, ∀ k ∈ K, (Q i k).Nonempty → ∫ u in Q i k, F i u ≤ a k)
    (hA : A ≤ ∑ i ∈ I, ∫ u in Icc 0 u₀, F i u) :
    ∃ k ∈ K, A / ((K.card : ℝ) * a k) ≤ ((I.filter fun i => (Q i k).Nonempty).card : ℝ) := by
  -- the integral over `Icc 0 u₀` is at most the sum of the integrals over the classes
  have hpart : ∀ i ∈ I, (∫ u in Icc 0 u₀, F i u) ≤ ∑ k ∈ K, ∫ u in Q i k, F i u := by
    intro i hi
    have hpt : ∀ u ∈ Icc 0 u₀, F i u ≤ ∑ k ∈ K, (Q i k).indicator (F i) u := by
      intro u hu
      by_cases h0 : F i u = 0
      · rw [h0]
        exact Finset.sum_nonneg fun k hk => by
          by_cases hm : u ∈ Q i k
          · rw [indicator_of_mem hm]; exact hF0 i hi u
          · rw [indicator_of_notMem hm]
      · obtain ⟨k, hk, hmem⟩ := hcov i hi u hu h0
        have hle := Finset.single_le_sum (f := fun k => (Q i k).indicator (F i) u)
          (fun k hk' => by
            by_cases hm : u ∈ Q i k
            · rw [indicator_of_mem hm]; exact hF0 i hi u
            · rw [indicator_of_notMem hm]) hk
        simpa [indicator_of_mem hmem] using hle
    have hint : (∫ u in Icc 0 u₀, F i u) ≤ ∫ u in Icc 0 u₀, ∑ k ∈ K, (Q i k).indicator (F i) u :=
      setIntegral_mono_on (hFi i hi) (integrable_finsetSum _ fun k hk =>
        ((hFi i hi).indicator (hQm i hi k hk)))  measurableSet_Icc hpt
    rw [integral_finsetSum _ fun k hk => ((hFi i hi).indicator (hQm i hi k hk))] at hint
    refine hint.trans (le_of_eq (Finset.sum_congr rfl fun k hk => ?_))
    rw [setIntegral_indicator (hQm i hi k hk), inter_eq_right.2 (hQsub i hi k hk)]
  -- each class contributes at most `a k` per nonempty class set
  have hcard : ∀ i ∈ I, ∀ k ∈ K, (∫ u in Q i k, F i u) ≤ if (Q i k).Nonempty then a k else 0 := by
    intro i hi k hk
    by_cases hne : (Q i k).Nonempty
    · simp only [hne, ite_true]; exact hbd i hi k hk hne
    · rw [not_nonempty_iff_eq_empty.1 hne]; simp
  have hsum : A ≤ ∑ k ∈ K, a k * ((I.filter fun i => (Q i k).Nonempty).card : ℝ) := by
    calc A ≤ ∑ i ∈ I, ∫ u in Icc 0 u₀, F i u := hA
      _ ≤ ∑ i ∈ I, ∑ k ∈ K, ∫ u in Q i k, F i u := Finset.sum_le_sum hpart
      _ = ∑ k ∈ K, ∑ i ∈ I, ∫ u in Q i k, F i u := Finset.sum_comm
      _ ≤ ∑ k ∈ K, ∑ i ∈ I, (if (Q i k).Nonempty then a k else 0) :=
          Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun i hi => hcard i hi k hk
      _ = ∑ k ∈ K, a k * ((I.filter fun i => (Q i k).Nonempty).card : ℝ) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
  -- pigeonhole over the classes
  have hcardpos : (0 : ℝ) < K.card := by exact_mod_cast hK.card_pos
  have hconst : ∑ _k ∈ K, A / (K.card : ℝ) = A := by
    rw [Finset.sum_const, nsmul_eq_mul]
    field_simp
  obtain ⟨k, hk, hle⟩ := Finset.exists_le_of_sum_le hK (f := fun _ => A / (K.card : ℝ))
    (g := fun k => a k * ((I.filter fun i => (Q i k).Nonempty).card : ℝ)) (by rw [hconst]; exact hsum)
  refine ⟨k, hk, ?_⟩
  have hak := ha k hk
  calc A / ((K.card : ℝ) * a k) = (A / (K.card : ℝ)) / a k := (div_div _ _ _).symm
    _ ≤ (a k * ((I.filter fun i => (Q i k).Nonempty).card : ℝ)) / a k := div_le_div_of_nonneg_right hle hak.le
    _ = ((I.filter fun i => (Q i k).Nonempty).card : ℝ) := mul_div_cancel_left₀ _ hak.ne'

end ChaosF.Proofs
