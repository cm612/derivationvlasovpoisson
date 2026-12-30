module

public import RieszChaos.ProofsB.Cut.RepSymPath
public import RieszChaos.ProofsB.Cut.RepSymTrunc
public import RieszChaos.ProofsB.Cut.RepSymMark
public import RieszChaos.ProofsB.Cut.CutMicroRows
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

namespace RieszChaos.ProofsB

open Set MeasureTheory Filter
open scoped ENNReal

/-- An envelope at fixed offset for the two-symbol prediction. -/
theorem cut_forest_symbol_envelope (D : CutTrial) (hf : BaseProfile D.α D.T D.g)
    (ha : ∀ N, UniformPolynomialSymbolBounds D.T (D.a N))
    (ha0 : ∃ a, ∀ N, D.a N = a) :
    ∃ k : ℕ, ∃ A e : ℝ, 0 ≤ A ∧ ∀ N : ℕ, 1 ≤ N →
      ∀ s ∈ Icc 0 D.T, ∀ n : ℕ, 0 < n → ∀ i j : Fin N, i ≠ j →
      ∀ u ∈ Icc 0 (signH D.row N), ∀ Z, |cut_raw D n N s i j u Z| ≤ A * (N : ℝ) ^ e *
        (japaneseBracket (Z i) ^ k + japaneseBracket (Z j) ^ k) := by
  obtain ⟨a, haeq⟩ := ha0
  have hag : UniformPolynomialSymbolBounds D.T a := haeq 0 ▸ ha 0
  obtain ⟨k,L,hL,hval⟩ := hag.bound 0
  obtain ⟨B,hB,hpath⟩ := cut_repeat_sym_global_phase D.hα hf D.hχ D.hrow
  let e := ((D.row.b : ℝ) * D.α) * (k : ℝ) + (D.row.a : ℝ) * D.α
  refine ⟨k, 2 * L * B ^ k, e, by positivity, ?_⟩
  intro N hN s hs n hn i j hij u hu Z
  let h := signH D.row N
  let a₁ := fun t => a (flowClamp D.T t)
  have hraw : ∀ u Z, cut_raw D n N s i j u Z =
      cutPredictedSymbol a₁ D.χ D.row D.flow n s i j u Z := by
    intro u Z
    simp only [cut_raw, haeq N, a₁]
  have hNp : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  let S := japaneseBracket (Z i) ^ k + japaneseBracket (Z j) ^ k
  let Q := L * (B * (N : ℝ) ^ ((D.row.b : ℝ) * D.α)) ^ k * S
  have hS : 0 ≤ S := add_nonneg (pow_nonneg (japaneseBracket_pos _).le _) (pow_nonneg (japaneseBracket_pos _).le _)
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  have hlocal (u : ℝ) (hu : u ∈ Icc 0 h) :
      |cut_raw D n N s i j u Z| ≤ 2 * Q * signA D.row N ^ (-D.α) := by
    rw [hraw]
    apply cut_repeat_sym_amplitude D.hα D.row D.hrow D.hχ D.flow n s hN i j u hQ Z
    intro z hz
    have htime : s + u ∈ profileTimeInterval D.T :=
      ⟨add_nonneg hs.1 hu.1, by linarith [hs.2, hu.2, signH_le_one D.hrow hN]⟩
    have hvalu := hval (s + u) htime z
    rw [norm_iteratedFDeriv_zero] at hvalu
    dsimp [a₁]
    rw [flowClamp_eq_of_mem htime]
    have aux (k' : Fin N) (hk : k' = i ∨ k' = j)
        (hz' : z = predictedPath D.α D.χ D.row D.flow.Φ n s N i j k' u Z) :
        japaneseBracket z ≤ B * (N : ℝ) ^ ((D.row.b : ℝ) * D.α) * japaneseBracket (Z k') := by
      rw [hz']
      exact hpath N hN s hs n hn i j k' Z hij hk u hu
    have hpow (k' : Fin N) (hk : k' = i ∨ k' = j) : japaneseBracket (Z k') ^ k ≤ S := by
      rcases hk with hki | hkj
      · subst k'
        exact le_add_of_nonneg_right (pow_nonneg (japaneseBracket_pos _).le _)
      · subst k'
        exact le_add_of_nonneg_left (pow_nonneg (japaneseBracket_pos _).le _)
    have hz' : z = predictedPath D.α D.χ D.row D.flow.Φ n s N i j i u Z ∨
        z = predictedPath D.α D.χ D.row D.flow.Φ n s N i j j u Z := by simpa using hz
    obtain ⟨k', hk, hz'⟩ : ∃ k', (k' = i ∨ k' = j) ∧
        z = predictedPath D.α D.χ D.row D.flow.Φ n s N i j k' u Z := by
      rcases hz' with he | he
      · exact ⟨i, Or.inl rfl, he⟩
      · exact ⟨j, Or.inr rfl, he⟩
    refine hvalu.trans ?_
    calc
      _ ≤ L * ((B * (N : ℝ) ^ ((D.row.b : ℝ) * D.α) * japaneseBracket (Z k')) ^ k) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (japaneseBracket_pos z).le (aux k' hk hz') _) hL
      _ ≤ Q := by rw [mul_pow, ← mul_assoc]; exact mul_le_mul_of_nonneg_left (hpow k' hk) (by positivity)
  exact (hlocal u hu).trans_eq (by
    have hA : signA D.row N ^ (-D.α) = (N : ℝ) ^ ((D.row.a : ℝ) * D.α) := by
      dsimp [signA, lengthScale]
      rw [← Real.rpow_mul hNp.le, show -(D.row.a : ℝ) * -D.α = (D.row.a : ℝ) * D.α by ring]
    dsimp only [Q, e, S]
    rw [hA, mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ ((D.row.b : ℝ) * D.α)) k,
      ← Real.rpow_mul hNp.le, Real.rpow_add hNp]
    ring)

end RieszChaos.ProofsB
