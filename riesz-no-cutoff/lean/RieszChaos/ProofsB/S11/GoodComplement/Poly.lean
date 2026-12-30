module

public import RieszChaos.Infra.Asymptotics

@[expose] public section

open Filter Set Topology
open scoped BigOperators Topology

namespace RieszChaos.ProofsB.S11

open RieszChaos

/-- Eventual polynomial growth of a nonnegative real sequence. -/
def PolyBounded (A : ℕ → ℝ) : Prop :=
  ∃ C K : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, |A N| ≤ C * (N : ℝ) ^ K

lemma PolyBounded.of_bound {A B : ℕ → ℝ} (hA : PolyBounded B)
    (hAB : ∀ᶠ N : ℕ in atTop, |A N| ≤ |B N|) : PolyBounded A := by
  obtain ⟨C, K, hC0, hCK⟩ := hA
  refine ⟨C, K, hC0, ?_⟩
  filter_upwards [hAB, hCK] with N h1 h2
  exact h1.trans h2

lemma PolyBounded.const (c : ℝ) : PolyBounded (fun _ : ℕ => c) := by
  refine ⟨|c|, 0, abs_nonneg c, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hpow : (N : ℝ) ^ (0 : ℝ) = 1 := Real.rpow_zero _
  simp [hpow]

lemma PolyBounded.rpow (δ : ℝ) : PolyBounded (fun N : ℕ => (N : ℝ) ^ δ) := by
  refine ⟨1, δ, zero_le_one, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN0 : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
  have hnn : 0 ≤ (N : ℝ) ^ δ := Real.rpow_nonneg hN0 _
  rw [abs_of_nonneg hnn, one_mul]

lemma PolyBounded.add {A B : ℕ → ℝ} (hA : PolyBounded A) (hB : PolyBounded B) :
    PolyBounded (fun N => A N + B N) := by
  obtain ⟨CA, KA, hCA0, hAev⟩ := hA
  obtain ⟨CB, KB, hCB0, hBev⟩ := hB
  refine ⟨CA + CB, max KA KB, by positivity, ?_⟩
  filter_upwards [hAev, hBev, eventually_ge_atTop 1] with N hAN hBN hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hKA : (N : ℝ) ^ KA ≤ (N : ℝ) ^ max KA KB :=
    Real.rpow_le_rpow_of_exponent_le hN1 (le_max_left _ _)
  have hKB : (N : ℝ) ^ KB ≤ (N : ℝ) ^ max KA KB :=
    Real.rpow_le_rpow_of_exponent_le hN1 (le_max_right _ _)
  calc |A N + B N| ≤ |A N| + |B N| := abs_add_le _ _
    _ ≤ CA * (N : ℝ) ^ KA + CB * (N : ℝ) ^ KB := add_le_add hAN hBN
    _ ≤ CA * (N : ℝ) ^ max KA KB + CB * (N : ℝ) ^ max KA KB :=
        add_le_add (mul_le_mul_of_nonneg_left hKA hCA0)
          (mul_le_mul_of_nonneg_left hKB hCB0)
    _ = (CA + CB) * (N : ℝ) ^ max KA KB := by ring

lemma PolyBounded.mul {A B : ℕ → ℝ} (hA : PolyBounded A) (hB : PolyBounded B) :
    PolyBounded (fun N => A N * B N) := by
  obtain ⟨CA, KA, hCA0, hAev⟩ := hA
  obtain ⟨CB, KB, hCB0, hBev⟩ := hB
  refine ⟨CA * CB, KA + KB, mul_nonneg hCA0 hCB0, ?_⟩
  filter_upwards [hAev, hBev, eventually_ge_atTop 1] with N hAN hBN hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hN)
  calc |A N * B N| = |A N| * |B N| := abs_mul _ _
    _ ≤ (CA * (N : ℝ) ^ KA) * (CB * (N : ℝ) ^ KB) :=
        mul_le_mul hAN hBN (abs_nonneg _) (mul_nonneg hCA0 (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    _ = (CA * CB) * ((N : ℝ) ^ KA * (N : ℝ) ^ KB) := by ring
    _ = (CA * CB) * (N : ℝ) ^ (KA + KB) := by
        rw [← Real.rpow_add hNpos]

lemma PolyBounded.pow {A : ℕ → ℝ} (hA : PolyBounded A) :
    ∀ t : ℕ, PolyBounded (fun N => (A N) ^ t)
  | 0 => by
      simpa using PolyBounded.const (1 : ℝ)
  | t + 1 => by
      have h := (PolyBounded.pow hA t).mul hA
      convert h using 1
      funext N; ring

lemma PolyBounded.abs_nonneg {A : ℕ → ℝ} (hA : PolyBounded A) :
    PolyBounded (fun N => |A N|) := by
  simpa [PolyBounded] using hA

lemma PolyBounded.const_mul {A : ℕ → ℝ} (hA : PolyBounded A) (c : ℝ) :
    PolyBounded (fun N => c * A N) := by
  simpa using (PolyBounded.const c).mul hA

end RieszChaos.ProofsB.S11
