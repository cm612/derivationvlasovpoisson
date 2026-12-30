module

public import RieszChaos.Estimates.SignDefsPart2

@[expose] public section

namespace RieszChaos.ProofsB
open MeasureTheory Filter Set

/-- Only triple multipliers are rescaled. -/
noncomputable def sgcNormalize {N : ℕ} (A : ℝ) : SignBlock N → SignBlock N
  | .pair i j hij => .pair i j hij
  | .triple i j k hij hik hjk Θ =>
    .triple i j k hij hik hjk (fun z w => Θ z w / A)

theorem sgc_indices {N : ℕ} (A : ℝ) (b : SignBlock N) :
    (sgcNormalize A b).indices = b.indices := by cases b <;> rfl

theorem sgc_valid {N : ℕ} (A : ℝ) {b : SignBlock N} (hb : b.valid) :
    (sgcNormalize A b).valid := by
  cases b with
  | pair => trivial
  | triple i j k hij hik hjk Θ =>
    exact (show Measurable (Function.uncurry Θ) from hb).div_const A

theorem sgc_unit {N : ℕ} {A : ℝ} (hA : 0 < A) {row : ScalesRow}
    {b : SignBlock N} {z w : Phase}
    (h : |b.multiplier z w| ≤ A * (if b.isTriple then switchS row N z w else 1)) :
    |(sgcNormalize A b).multiplier z w| ≤
      if (sgcNormalize A b).isTriple then switchS row N z w else 1 := by
  cases b with
  | pair => simp [sgcNormalize, SignBlock.multiplier, SignBlock.isTriple]
  | triple i j k hij hik hjk Θ =>
    change |Θ z w / A| ≤ switchS row N z w
    rw [abs_div, abs_of_pos hA, div_le_iff₀ hA, mul_comm]
    exact h

theorem sgc_triples {N r : ℕ} (A : ℝ) (b : Fin r → SignBlock N) :
    signTripleCount (sgcNormalize A ∘ b) = signTripleCount b := by
  have h (x : SignBlock N) : (sgcNormalize A x).isTriple = x.isTriple := by
    cases x <;> rfl
  simp only [signTripleCount, Function.comp_apply, h]

theorem sgc_triples_le {N r : ℕ} (b : Fin r → SignBlock N) :
    signTripleCount b ≤ r := by
  calc
    _ ≤ ∑ _ : Fin r, 1 := Finset.sum_le_sum fun e _ => by split <;> simp
    _ = r := by simp

theorem sgc_product {α T : ℝ} {f : ℝ → Phase → ℝ} {A : ℝ} (hA : 0 < A)
    (row : ScalesRow) (χ : ℝ → ℝ) (flow : IndependentVlasovFlow α T f) (n : ℕ)
    {N r : ℕ} (b : Fin r → SignBlock N) (s : ℝ) (u : Fin r → ℝ) :
    signProduct row χ flow n b s u = fun Z =>
      A ^ signTripleCount b * signProduct row χ flow n (sgcNormalize A ∘ b) s u Z := by
  funext Z
  unfold signProduct signTripleCount
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro e _
  simp only [Function.comp_apply]
  cases b e with
  | pair => simp [SignBlock.isTriple, sgcNormalize, SignBlock.value]
  | triple =>
    simp only [SignBlock.isTriple, ite_true, pow_one, SignBlock.value, sgcNormalize]
    field_simp

/-- Spend one equal share of the loss on the unit estimate and one for
each possible triple. This includes an empty family and a zero multiplier. -/
theorem sgc_loss {N r k : ℕ} (hN : 1 ≤ N) (hk : k ≤ r)
    {K C M R δ η : ℝ} (hK : 1 ≤ K) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hR : 0 ≤ R) (hδ : 0 < δ) (he : δ * (r : ℝ) + δ = η) :
    (K * (N : ℝ) ^ δ) ^ k * (C * (N : ℝ) ^ δ * R * M) ≤
      K ^ r * C * (N : ℝ) ^ η * M * R := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hp : (0 : ℝ) < N := zero_lt_one.trans_le hn
  have hA := one_le_mul_of_one_le_of_one_le hK (Real.one_le_rpow hn hδ.le)
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hA hk) (by positivity :
    0 ≤ C * (N : ℝ) ^ δ * R * M)).trans_eq ?_
  rw [mul_pow, ← Real.rpow_mul_natCast hp.le, ← he, Real.rpow_add hp]
  ring

#print axioms sgc_indices
#print axioms sgc_valid
#print axioms sgc_unit
#print axioms sgc_triples
#print axioms sgc_triples_le
#print axioms sgc_product
#print axioms sgc_loss

end RieszChaos.ProofsB
