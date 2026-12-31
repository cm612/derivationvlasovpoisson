module

public import RieszChaos.ProofsB.SignCore.SgmI5A

/-! # Moments and the set estimate for `sgm_bad_ordinary` (part B)

Power means of a finite sum, an estimate of the integral of a nonnegative function over
a set by its second moment and the measure of the set, and uniform moments of the sum
of the japanese brackets of the marks. -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory Metric
open scoped ENNReal

/-- Power mean: the `q`-th power of a sum of `N` nonnegative numbers is at most
`N^q` times one plus the sum of the `q`-th powers. -/
lemma sgmj_pow_sum_le {N : ℕ} (hN : 1 ≤ N) (x : Fin N → ℝ) (hx : ∀ l, 0 ≤ x l) (q : ℕ) :
    (∑ l, x l) ^ q ≤ (N : ℝ) ^ q * (1 + ∑ l, x l ^ q) := by
  have hnn : 0 ≤ ∑ l, x l ^ q := Finset.sum_nonneg fun l _ => pow_nonneg (hx l) q
  cases q with
  | zero =>
      simp only [pow_zero, one_mul] at hnn ⊢
      linarith
  | succ n =>
      have hc := pow_sum_div_card_le_sum_pow (s := (Finset.univ : Finset (Fin N)))
        (f := x) (fun i _ => hx i) n
      rw [Finset.card_univ, Fintype.card_fin] at hc
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      have hp : 0 < (N : ℝ) ^ n := pow_pos hNpos n
      have h1 : (∑ l, x l) ^ (n + 1) ≤ (N : ℝ) ^ n * ∑ l, x l ^ (n + 1) := by
        rw [div_le_iff₀ hp] at hc
        linarith
      have h2 : (N : ℝ) ^ n ≤ (N : ℝ) ^ (n + 1) :=
        pow_le_pow_right₀ (by exact_mod_cast hN) (Nat.le_succ n)
      calc (∑ l, x l) ^ (n + 1) ≤ (N : ℝ) ^ n * ∑ l, x l ^ (n + 1) := h1
        _ ≤ (N : ℝ) ^ (n + 1) * (1 + ∑ l, x l ^ (n + 1)) :=
            mul_le_mul h2 (by linarith) hnn (by positivity)

/-- An estimate of the integral of a nonnegative function over a set: at most its second
moment divided by `2t` plus `t` times the measure of the set divided by two. -/
lemma sgmj_setIntegral_le_sq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (f : Ω → ℝ) (hf1 : Integrable f μ)
    (hf2 : Integrable (fun x => f x ^ 2) μ) {S : Set Ω} (hS : MeasurableSet S) {t : ℝ}
    (ht : 0 < t) :
    ∫ x in S, f x ∂μ ≤ (∫ x, f x ^ 2 ∂μ) / (2 * t) + t * μ.real S / 2 := by
  have key : ∀ x, S.indicator f x ≤
      (f x ^ 2 / t + t * S.indicator (fun _ => (1 : ℝ)) x) / 2 := by
    intro x
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
      have h1 : f x ^ 2 / t + t - 2 * f x = (f x - t) ^ 2 / t := by
        field_simp
        ring
      have h2 : 0 ≤ (f x - t) ^ 2 / t := div_nonneg (sq_nonneg _) ht.le
      linarith
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
      have : 0 ≤ f x ^ 2 / t := div_nonneg (sq_nonneg _) ht.le
      linarith
  have hI1 : Integrable (fun x => S.indicator (fun _ => (1 : ℝ)) x) μ :=
    (integrable_const (1 : ℝ)).indicator hS
  have hR : Integrable (fun x => (f x ^ 2 / t + t * S.indicator (fun _ => (1 : ℝ)) x) / 2) μ :=
    (((hf2.div_const t).add (hI1.const_mul t))).div_const 2
  have hB : ∫ x, t * S.indicator (fun _ => (1 : ℝ)) x ∂μ = t * μ.real S := by
    rw [integral_const_mul, integral_indicator_const _ hS, smul_eq_mul, mul_one]
  rw [← integral_indicator hS]
  calc ∫ x, S.indicator f x ∂μ
      ≤ ∫ x, (f x ^ 2 / t + t * S.indicator (fun _ => (1 : ℝ)) x) / 2 ∂μ :=
        integral_mono (hf1.indicator hS) hR key
    _ = (∫ x, f x ^ 2 ∂μ) / (2 * t) + t * μ.real S / 2 := by
        rw [integral_div, integral_add (hf2.div_const t) (hI1.const_mul t), integral_div, hB]
        field_simp

/-- Measurability of the sum of the `m`-th powers of the japanese brackets of the marks. -/
lemma sgmj_bracket_sum_meas {N : ℕ} (m : ℕ) :
    Measurable (fun Z : Config N => ∑ l : Fin N, japaneseBracket (Z l) ^ m) := by
  have hc : Continuous fun z : Phase => japaneseBracket z := by
    unfold japaneseBracket phaseNormSq; fun_prop
  have hl : ∀ l : Fin N, Measurable (fun Z : Config N => japaneseBracket (Z l) ^ m) :=
    fun l => ((hc.measurable.comp (measurable_pi_apply l))).pow_const m
  exact Finset.measurable_sum _ fun l _ => hl l

/-- Uniform moments of the sum of the `m`-th powers of the japanese brackets under the
product law: the expectation is at most `N` times a constant depending only on `m`. -/
lemma sgmj_sum_moment {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hf : BaseProfile α T f) (hfr : IsVlasovFrame α T f Φ) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N → ∀ s ∈ Icc 0 T,
      Integrable (fun Z : Config N => ∑ l : Fin N, japaneseBracket (Z l) ^ m)
        (productLaw f s N) ∧
      ∫ Z : Config N, ∑ l : Fin N, japaneseBracket (Z l) ^ m ∂(productLaw f s N)
        ≤ (N : ℝ) * C := by
  obtain ⟨C, hC0, hC⟩ := cut_repeat_sym_mark_moment hf m
  refine ⟨C, hC0, fun N _ s hs => ?_⟩
  have hs' := profileTimeInterval_subset hs
  haveI hv : IsProbabilityMeasure (vlasovMeasure f s) :=
    hf.isProbabilityMeasure_vlasovMeasure hfr hs'
  have hint : ∀ l : Fin N, Integrable (fun Z : Config N => japaneseBracket (Z l) ^ m)
      (productLaw f s N) := fun l => cut_repeat_sym_integrable_eval hf hs' N l m
  refine ⟨integrable_finsetSum _ fun l _ => hint l, ?_⟩
  rw [integral_finsetSum _ fun l _ => hint l]
  calc ∑ l : Fin N, ∫ Z : Config N, japaneseBracket (Z l) ^ m ∂(productLaw f s N)
      = ∑ _l : Fin N, ∫ z : Phase, japaneseBracket z ^ m ∂(vlasovMeasure f s) :=
        Finset.sum_congr rfl fun l _ => cut_repeat_sym_moment_eval (T := T) N l m
    _ ≤ ∑ _l : Fin N, C := Finset.sum_le_sum fun l _ => hC s hs'
    _ = (N : ℝ) * C := by simp

/-- The `q`-th power of the sum of the `k`-th powers of the brackets is integrable under
the product law, with an expectation at most `N^q` times `1 + N C`. -/
lemma sgmj_sum_pow_moment {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hf : BaseProfile α T f) (hfr : IsVlasovFrame α T f Φ) (k q : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N → ∀ s ∈ Icc 0 T,
      Integrable (fun Z : Config N => (∑ l : Fin N, japaneseBracket (Z l) ^ k) ^ q)
        (productLaw f s N) ∧
      ∫ Z : Config N, (∑ l : Fin N, japaneseBracket (Z l) ^ k) ^ q ∂(productLaw f s N)
        ≤ (N : ℝ) ^ q * (1 + (N : ℝ) * C) := by
  obtain ⟨C, hC0, hC⟩ := sgmj_sum_moment hf hfr (k * q)
  refine ⟨C, hC0, fun N hN s hs => ?_⟩
  obtain ⟨hint, hbd⟩ := hC N hN s hs
  haveI hv : IsProbabilityMeasure (oneParticleMeasure (f s)) :=
    hf.isProbabilityMeasure_vlasovMeasure hfr (profileTimeInterval_subset hs)
  haveI : IsProbabilityMeasure (productLaw f s N) := by
    unfold productLaw productMeasure
    infer_instance
  have hpt : ∀ Z : Config N, (∑ l : Fin N, japaneseBracket (Z l) ^ k) ^ q ≤
      (N : ℝ) ^ q * (1 + ∑ l : Fin N, japaneseBracket (Z l) ^ (k * q)) := by
    intro Z
    have h := sgmj_pow_sum_le (N := N) hN (fun l => japaneseBracket (Z l) ^ k)
      (fun l => pow_nonneg (japaneseBracket_pos _).le _) q
    simpa only [← pow_mul] using h
  have hRint : Integrable (fun Z : Config N => (N : ℝ) ^ q * (1 + ∑ l : Fin N,
      japaneseBracket (Z l) ^ (k * q))) (productLaw f s N) :=
    ((integrable_const (1 : ℝ)).add hint).const_mul _
  have hmeas : Measurable (fun Z : Config N => (∑ l : Fin N, japaneseBracket (Z l) ^ k) ^ q) :=
    (sgmj_bracket_sum_meas k).pow_const q
  have hI : Integrable (fun Z : Config N => (∑ l : Fin N, japaneseBracket (Z l) ^ k) ^ q)
      (productLaw f s N) := by
    refine Integrable.mono' hRint hmeas.aestronglyMeasurable (ae_of_all _ fun Z => ?_)
    have hnn : 0 ≤ (∑ l : Fin N, japaneseBracket (Z l) ^ k) := Finset.sum_nonneg fun l _ =>
      pow_nonneg (japaneseBracket_pos _).le _
    rw [Real.norm_of_nonneg (pow_nonneg hnn _)]
    exact hpt Z
  refine ⟨hI, ?_⟩
  have hmono := integral_mono hI hRint (fun Z => hpt Z)
  have hval : ∫ Z : Config N, (N : ℝ) ^ q * (1 + ∑ l : Fin N, japaneseBracket (Z l) ^ (k * q))
      ∂(productLaw f s N)
      = (N : ℝ) ^ q * (1 + ∫ Z : Config N, ∑ l : Fin N, japaneseBracket (Z l) ^ (k * q)
          ∂(productLaw f s N)) := by
    rw [integral_const_mul, integral_add (integrable_const _) hint, integral_const]
    simp
  have hX : (N : ℝ) ^ q * (1 + ∫ Z : Config N, ∑ l : Fin N, japaneseBracket (Z l) ^ (k * q)
      ∂(productLaw f s N)) ≤ (N : ℝ) ^ q * (1 + (N : ℝ) * C) :=
    mul_le_mul_of_nonneg_left (by linarith [hbd]) (pow_nonneg (Nat.cast_nonneg N) q)
  rw [hval] at hmono
  exact hmono.trans hX

end RieszChaos.ProofsB
