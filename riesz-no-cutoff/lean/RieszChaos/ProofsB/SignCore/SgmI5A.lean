module

public import RieszChaos.ProofsB.Cut.RepSymMoment
public import RieszChaos.ProofsB.Cut.RepTailLaw
public import RieszChaos.ProofsB.SignCore.SgmI4A

/-! # Pointwise symbol bound for `sgm_bad_ordinary` (part A)

For an ordinary trial, the symbol is either the velocity score of the base profile
(uniformly bounded by `BaseProfile`) or a constant with polynomial bounds. In both
cases the raw symbol difference is bounded pointwise by a power of `N` times a
polynomial in the japanese brackets of the two labels. -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory Metric
open scoped ENNReal

/-- The symbol of an ordinary trial, or of a mixture trial with `F = g`, is either bounded by a
power of the particle number or a fixed symbol with polynomial bounds. -/
lemma sgmj_symbol_cases (D : CutTrial) (hF : ∀ N, D.F N = D.g) (hb : BaseProfile D.α D.T D.g) :
    (∃ C e : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N → ∀ t ∈ profileTimeInterval D.T, ∀ z,
      ‖D.a N t z‖ ≤ C * (N : ℝ) ^ e) ∨
      ∃ A : ℝ → Phase → Pos, UniformPolynomialSymbolBounds D.T A ∧ ∀ N, D.a N = A := by
  have hscore (h : ∀ N, D.a N = velocityScore D.g) :
      ∃ C e : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N → ∀ t ∈ profileTimeInterval D.T, ∀ z,
        ‖D.a N t z‖ ≤ C * (N : ℝ) ^ e := by
    obtain ⟨C, hC0, hC⟩ := hb.score_boundedLipschitz.bounded
    refine ⟨C, 0, hC0, fun N _ t ht z => ?_⟩
    rw [h N, Real.rpow_zero, mul_one]
    exact hC t ht z
  rcases D.regime with ⟨-, -, hcase⟩ | ⟨-, hsc | ⟨-, hs⟩⟩
  · rcases hcase with ⟨-, hs⟩ | ⟨-, -, A, hA, hAN⟩
    · exact Or.inl (hscore hs)
    · exact Or.inr ⟨A, hA, hAN⟩
  · exact Or.inl (hscore fun N => by rw [hsc N, hF N])
  · obtain ⟨C, hC, H⟩ := hs.jets 0 one_pos
    refine Or.inl ⟨C, 1, hC, fun N hN t ht z => ?_⟩
    simpa only [norm_iteratedFDeriv_zero] using (H N hN t ht).2 0 le_rfl z

/-- The amplitude of the normalised symbol factor `signA^(-α)` is a power of `N`. -/
lemma sgmj_signA_rpow (D : CutTrial) {N : ℕ} (hN : 1 ≤ N) :
    signA D.row N ^ (-D.α) = (N : ℝ) ^ ((D.row.a : ℝ) * D.α) := by
  have hNp : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  dsimp [signA, lengthScale]
  rw [← Real.rpow_mul hNp.le, show -(D.row.a : ℝ) * -D.α = (D.row.a : ℝ) * D.α by ring]

/-- Bounded symbol: the raw symbol difference is bounded by a power of `N`, uniformly
in all labels. -/
lemma sgmj_raw_score (D : CutTrial) {C e₀ : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ N : ℕ, 1 ≤ N → ∀ t ∈ profileTimeInterval D.T, ∀ z,
      ‖D.a N t z‖ ≤ C * (N : ℝ) ^ e₀) :
    ∃ A e : ℝ, 0 ≤ A ∧ ∀ N : ℕ, 1 ≤ N → ∀ s ∈ Icc 0 D.T, ∀ n : ℕ, 0 < n →
      ∀ i j : Fin N, ∀ u ∈ Icc 0 (signH D.row N), ∀ Z : Config N,
        |cut_raw D n N s i j u Z| ≤ A * (N : ℝ) ^ e := by
  refine ⟨2 * C, e₀ + (D.row.a : ℝ) * D.α, by positivity, ?_⟩
  intro N hN s hs n hn i j u hu Z
  have hNp : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hscore : ∀ z ∈ ({predictedPath D.α D.χ D.row D.flow.Φ n s N i j i u Z,
      predictedPath D.α D.χ D.row D.flow.Φ n s N i j j u Z} : Set Phase),
      ‖(fun t => D.a N (flowClamp D.T t)) (s + u) z‖ ≤ C * (N : ℝ) ^ e₀ := by
    intro z _
    exact hC N hN _ (flowClamp_mem D.hT _) z
  have hraw := cut_repeat_sym_amplitude (a := fun t => D.a N (flowClamp D.T t)) D.hα D.row D.hrow D.hχ
    D.flow n s hN i j u (by positivity) Z hscore
  unfold cut_raw
  refine hraw.trans (le_of_eq ?_)
  rw [sgmj_signA_rpow D hN, Real.rpow_add hNp]
  ring

/-- Polynomial symbol: the raw symbol difference is bounded by a power of `N` times a
polynomial in the japanese brackets of the two labels, uniformly in `u`, `s`, `n`. -/
lemma sgmj_raw_poly (D : CutTrial) (hf : BaseProfile D.α D.T D.g) (A : ℝ → Phase → Pos)
    (hA : UniformPolynomialSymbolBounds D.T A) (hAN : ∀ N, D.a N = A) :
    ∃ (k : ℕ) (K e : ℝ), 0 ≤ K ∧ ∀ N : ℕ, 1 ≤ N → ∀ s ∈ Icc 0 D.T, ∀ n : ℕ, 0 < n →
      ∀ i j : Fin N, i ≠ j → ∀ u ∈ Icc 0 (signH D.row N), ∀ Z : Config N,
        |cut_raw D n N s i j u Z| ≤
          K * (N : ℝ) ^ e * (japaneseBracket (Z i) ^ k + japaneseBracket (Z j) ^ k) := by
  obtain ⟨B, hB, hpath⟩ := cut_repeat_sym_global_phase D.hα hf D.hχ D.hrow
  obtain ⟨k, L, hL, hval⟩ := hA.bound 0
  refine ⟨k, 2 * L * B ^ k, ((D.row.b : ℝ) * D.α) * (k : ℝ) + (D.row.a : ℝ) * D.α,
    by positivity, ?_⟩
  intro N hN s hs n hn i j hij u hu Z
  have hh := signH_pos D.row hN
  have hNp : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  let S := japaneseBracket (Z i) ^ k + japaneseBracket (Z j) ^ k
  let Q := L * (B * (N : ℝ) ^ ((D.row.b : ℝ) * D.α)) ^ k * S
  have hS : 0 ≤ S := add_nonneg (pow_nonneg (japaneseBracket_pos _).le _)
    (pow_nonneg (japaneseBracket_pos _).le _)
  have hQ : 0 ≤ Q := by
    dsimp only [Q]
    have := hL
    positivity
  have hscore : ∀ z ∈ ({predictedPath D.α D.χ D.row D.flow.Φ n s N i j i u Z,
      predictedPath D.α D.χ D.row D.flow.Φ n s N i j j u Z} : Set Phase),
      ‖(fun t => D.a N (flowClamp D.T t)) (s + u) z‖ ≤ Q := by
    intro z hz
    have htime : s + u ∈ profileTimeInterval D.T :=
      ⟨add_nonneg hs.1 hu.1, by linarith [hs.2, hu.2, signH_le_one D.hrow hN]⟩
    have hvalu := hval (s + u) htime z
    rw [norm_iteratedFDeriv_zero] at hvalu
    show ‖D.a N (flowClamp D.T (s + u)) z‖ ≤ Q
    rw [hAN N, flowClamp_eq_of_mem htime]
    have aux (k' : Fin N) (hk : k' = i ∨ k' = j)
        (hz' : z = predictedPath D.α D.χ D.row D.flow.Φ n s N i j k' u Z) :
        japaneseBracket z ≤ B * (N : ℝ) ^ ((D.row.b : ℝ) * D.α) * japaneseBracket (Z k') := by
      rw [hz']
      exact hpath N hN s hs n hn i j k' Z hij hk u hu
    have hpow (k' : Fin N) (hk : k' = i ∨ k' = j) : japaneseBracket (Z k') ^ k ≤ S := by
      rcases hk with hki | hkj
      · subst hki
        exact le_add_of_nonneg_right (pow_nonneg (japaneseBracket_pos _).le _)
      · subst hkj
        exact le_add_of_nonneg_left (pow_nonneg (japaneseBracket_pos _).le _)
    have hz'' : z = predictedPath D.α D.χ D.row D.flow.Φ n s N i j i u Z ∨
        z = predictedPath D.α D.χ D.row D.flow.Φ n s N i j j u Z := by simpa using hz
    obtain ⟨k', hk, hz'⟩ : ∃ k', (k' = i ∨ k' = j) ∧
        z = predictedPath D.α D.χ D.row D.flow.Φ n s N i j k' u Z := by
      rcases hz'' with he | he
      · exact ⟨i, Or.inl rfl, he⟩
      · exact ⟨j, Or.inr rfl, he⟩
    refine hvalu.trans ?_
    calc
      _ ≤ L * ((B * (N : ℝ) ^ ((D.row.b : ℝ) * D.α) * japaneseBracket (Z k')) ^ k) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (japaneseBracket_pos z).le (aux k' hk hz') _) hL
      _ ≤ Q := by
        rw [mul_pow, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left (hpow k' hk) (by positivity)
  have hraw := cut_repeat_sym_amplitude (a := fun t => D.a N (flowClamp D.T t)) D.hα D.row D.hrow D.hχ
    D.flow n s hN i j u hQ Z hscore
  unfold cut_raw
  refine hraw.trans (le_of_eq ?_)
  rw [sgmj_signA_rpow D hN]
  dsimp only [Q, S]
  rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ ((D.row.b : ℝ) * D.α)) k,
    ← Real.rpow_mul hNp.le, Real.rpow_add hNp]
  ring

/-- The pointwise bound for all ordinary trials, with the symbol cases combined. -/
lemma sgmj_raw_bound (D : CutTrial) (hf : BaseProfile D.α D.T D.g) (hF : ∀ N, D.F N = D.g) :
    ∃ (k : ℕ) (K e : ℝ), 0 ≤ K ∧ ∀ N : ℕ, 1 ≤ N → ∀ s ∈ Icc 0 D.T, ∀ n : ℕ, 0 < n →
      ∀ i j : Fin N, i ≠ j → ∀ u ∈ Icc 0 (signH D.row N), ∀ Z : Config N,
        |cut_raw D n N s i j u Z| ≤
          K * (N : ℝ) ^ e * (japaneseBracket (Z i) ^ k + japaneseBracket (Z j) ^ k) := by
  rcases sgmj_symbol_cases D hF hf with ⟨C, e₀, hC0, ha⟩ | ⟨A, hA, hAN⟩
  · obtain ⟨K, e, hK, h⟩ := sgmj_raw_score D hC0 ha
    refine ⟨0, K, e, hK, fun N hN s hs n hn i j _ u hu Z => ?_⟩
    have h1 := h N hN s hs n hn i j u hu Z
    have h2 : 0 ≤ K * (N : ℝ) ^ e := mul_nonneg hK (Real.rpow_nonneg (by
      exact_mod_cast (show 0 ≤ N by omega)) _)
    simp only [pow_zero]
    linarith
  · exact sgmj_raw_poly D hf A hA hAN

end RieszChaos.ProofsB
