module

public import RieszChaos.ProofsB.CutTransport.FinB2a

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.GfsSplit

open RieszChaos
open RieszChaos.ProofsB
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S11
open RieszChaos.ProofsB.CutAssembly
open RieszChaos.ProofsB.CutBIII

/-! ## Part FB, step B2b: the one-particle tail of the product law -/

/-- One-particle Markov bound under the product law: the probability that the bracket of
particle `k` is at least `x` is at most `C / x^m`. -/
lemma fib_marg (T : ℝ) (F : ℕ → ℝ → Phase → ℝ) (hDecay : CutLawDecay T F) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N → ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (k : Fin N) (x : ℝ),
      0 < x → (productLaw (F N) s N).real {Z : Config N | x ≤ japaneseBracket (Z k)} ≤
        C / x ^ m := by
  obtain ⟨C, hC0, hmom⟩ := cut_jb_pow_moment_of_decay hDecay m
  refine ⟨C, hC0, fun N hN s hs k x hx => ?_⟩
  haveI : IsProbabilityMeasure (vlasovMeasure (F N) s) := hDecay.probability N hN s hs
  have hpm : MeasurePreserving (Function.eval k) (productLaw (F N) s N)
      (vlasovMeasure (F N) s) :=
    measurePreserving_eval (fun _ : Fin N => vlasovMeasure (F N) s) k
  have hA : MeasurableSet {z : Phase | x ≤ japaneseBracket z} :=
    measurableSet_le measurable_const jb_measurable
  have hsame : (productLaw (F N) s N).real {Z : Config N | x ≤ japaneseBracket (Z k)} =
      (vlasovMeasure (F N) s).real {z : Phase | x ≤ japaneseBracket z} := by
    rw [measureReal_def, measureReal_def]
    congr 1
    exact hpm.measure_preimage hA.nullMeasurableSet
  rw [hsame]
  obtain ⟨hint, hbd⟩ := hmom N hN s hs
  have hmark : x ^ m * (vlasovMeasure (F N) s).real {z : Phase | x ^ m ≤ japaneseBracket z ^ m} ≤
      ∫ z, japaneseBracket z ^ m ∂(vlasovMeasure (F N) s) :=
    mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall fun z => pow_nonneg (japaneseBracket_pos z).le m) hint (x ^ m)
  have hsub : {z : Phase | x ≤ japaneseBracket z} ⊆
      {z : Phase | x ^ m ≤ japaneseBracket z ^ m} := by
    intro z hz
    exact pow_le_pow_left₀ hx.le hz m
  have hmono := measureReal_mono (μ := vlasovMeasure (F N) s) hsub
  have hle : x ^ m * (vlasovMeasure (F N) s).real {z : Phase | x ≤ japaneseBracket z} ≤ C := by
    have h1 := mul_le_mul_of_nonneg_left hmono (pow_pos hx m).le
    linarith
  rw [le_div_iff₀ (pow_pos hx m), mul_comm]
  exact hle

/-- The off-ball probability: for every exponent `r`, eventually in `N`, uniformly in
`s ∈ [0,T]`, `i ≠ j` and `u ∈ [0, signH]`, the off-ball event has probability at most
`N^(-r)`. -/
lemma fib_prob (D : CutTrial) (hBase : BaseProfile D.α D.T D.g) (n : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (r : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) D.T, ∀ (i j : Fin N), i ≠ j →
      ∀ u ∈ Set.Icc (0 : ℝ) (signH D.row N),
        (productLaw (D.F N) s N).real (fibE D ((N : ℝ) ^ δ) n s i j u) ≤ (N : ℝ) ^ (-r) := by
  obtain ⟨m, hm⟩ := exists_nat_ge ((r + 1) / δ)
  have hm' : r + 1 ≤ δ * m := by
    have h := (div_le_iff₀ hδ).mp hm
    linarith [mul_comm δ (m : ℝ)]
  obtain ⟨C, hC0, hmarg⟩ := fib_marg D.T D.F (cutLawDecay_of_cutTrial D) m
  have hdev := fib_pred_dev D hBase n
  have hgood := PB.m1_good_meas_of_trial D
  have hR : ∀ᶠ N : ℕ in atTop, 2 * (profileFieldBound hBase + 2) ≤ (N : ℝ) ^ δ := by
    have ht : Tendsto (fun N : ℕ => (N : ℝ) ^ δ) atTop atTop :=
      (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
    exact ht.eventually_ge_atTop _
  have hNQ : ∀ᶠ N : ℕ in atTop, 2 * (C * 4 ^ m) ≤ (N : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [hdev, hgood, hR, hNQ, eventually_ge_atTop (1 : ℕ)] with N hdN hgN hRN hNQN hN1
  intro s hs i j hij u hu
  haveI : IsProbabilityMeasure (productLaw (D.F N) s N) := by
    haveI := (cutLawDecay_of_cutTrial D).probability N hN1 s hs
    change IsProbabilityMeasure (Measure.pi fun _ : Fin N => vlasovMeasure (D.F N) s)
    infer_instance
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hN1)
  have hN1r : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  set R : ℝ := (N : ℝ) ^ δ with hRdef
  have hRpos : 0 < R := Real.rpow_pos_of_pos hN0 δ
  have hsub : fibE D R n s i j u ⊆
      {Z : Config N | R / 4 ≤ japaneseBracket (Z i)} ∪
        {Z : Config N | R / 4 ≤ japaneseBracket (Z j)} := by
    rintro Z ⟨hg, hnb⟩
    have hdi := hdN s hs i j hij u hu Z hg i (Or.inl rfl)
    have hdj := hdN s hs i j hij u hu Z hg j (Or.inr rfl)
    unfold gfsBall at hnb
    push_neg at hnb
    by_cases hi : ‖predictedPath D.α D.χ D.row D.flow.Φ n s N i j i u Z‖ < R
    · right
      have hj := hnb hi
      have hjb := fib_norm_le_jb (Z j)
      show R / 4 ≤ japaneseBracket (Z j)
      linarith
    · left
      push_neg at hi
      have hib := fib_norm_le_jb (Z i)
      show R / 4 ≤ japaneseBracket (Z i)
      linarith
  have hA := hmarg N hN1 s hs i (R / 4) (by positivity)
  have hB := hmarg N hN1 s hs j (R / 4) (by positivity)
  have hRm : R ^ m = (N : ℝ) ^ (δ * m) := by
    rw [hRdef, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
  have hdm : (N : ℝ) ^ (r + 1) ≤ (N : ℝ) ^ (δ * m) :=
    Real.rpow_le_rpow_of_exponent_le hN1r hm'
  have hQ0 : 0 ≤ C * 4 ^ m := mul_nonneg hC0 (by positivity)
  have hY : C / (R / 4) ^ m ≤ C * 4 ^ m * (N : ℝ) ^ (-(r + 1)) := by
    rw [div_pow, div_div_eq_mul_div, hRm, Real.rpow_neg hN0.le, div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_left _ hQ0
    exact inv_anti₀ (Real.rpow_pos_of_pos hN0 _) hdm
  have hY0 : 0 ≤ (N : ℝ) ^ (-(r + 1)) := Real.rpow_nonneg hN0.le _
  have hNr : (N : ℝ) ^ (-r) = (N : ℝ) * (N : ℝ) ^ (-(r + 1)) := by
    rw [show -r = 1 + -(r + 1) by ring, Real.rpow_add hN0, Real.rpow_one]
  have hsplit := measureReal_mono (μ := productLaw (D.F N) s N) hsub
  have hU := measureReal_union_le (μ := productLaw (D.F N) s N)
    {Z : Config N | R / 4 ≤ japaneseBracket (Z i)} {Z : Config N | R / 4 ≤ japaneseBracket (Z j)}
  have hAB : (productLaw (D.F N) s N).real
      ({Z : Config N | R / 4 ≤ japaneseBracket (Z i)} ∪
        {Z : Config N | R / 4 ≤ japaneseBracket (Z j)}) ≤
      2 * (C * 4 ^ m * (N : ℝ) ^ (-(r + 1))) := by
    linarith
  rw [hNr]
  calc (productLaw (D.F N) s N).real (fibE D R n s i j u)
      ≤ 2 * (C * 4 ^ m * (N : ℝ) ^ (-(r + 1))) := hsplit.trans hAB
    _ = (2 * (C * 4 ^ m)) * (N : ℝ) ^ (-(r + 1)) := by ring
    _ ≤ (N : ℝ) * (N : ℝ) ^ (-(r + 1)) := mul_le_mul_of_nonneg_right hNQN hY0

end RieszChaos.ProofsB.GfsSplit
