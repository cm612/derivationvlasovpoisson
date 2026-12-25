module

public import RieszChaos.ProofsB.IndDbPi

@[expose] public section

/-!
# IndF pair averages (`indf_pairAvg_L1`)

For a measurable kernel `Q` on phase space with finite `μ ⊗ μ`-norm `I = ∫∫ |Q|`, `μ` the
one-particle law `vlasovMeasure f s`, the pair average `B_N(Q) = N⁻¹ Σ_{i<j} Q(Z_i,Z_j)` is
integrable under the product law and `E|B_N(Q)| ≤ N I`. This is the abstract input of the
tail estimate `IndFTail`.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal

namespace RieszChaos.ProofsB

open RieszChaos

/-- Integrability and an `L¹` bound for the pair average of a measurable kernel `Q`
with finite `μ⊗μ`-absolute integral. -/
theorem indf_pairAvg_L1 {f : ℝ → Phase → ℝ} {s : ℝ} {N : ℕ}
    [IsProbabilityMeasure (vlasovMeasure f s)]
    (Q : Phase → Phase → ℝ) (hQ : Measurable (fun p : Phase × Phase => Q p.1 p.2))
    (hfin : ∫⁻ z, ∫⁻ w, ENNReal.ofReal |Q z w| ∂(vlasovMeasure f s) ∂(vlasovMeasure f s) ≠ ⊤) :
    Integrable (fun Z : Config N => pairKernelAverage Q Z) (productLaw f s N) ∧
    ∫ Z : Config N, |pairKernelAverage Q Z| ∂(productLaw f s N) ≤
      (N : ℝ) * (∫⁻ z, ∫⁻ w, ENNReal.ofReal |Q z w| ∂(vlasovMeasure f s)
        ∂(vlasovMeasure f s)).toReal := by
  set I := ∫⁻ z, ∫⁻ w, ENNReal.ofReal |Q z w| ∂(vlasovMeasure f s) ∂(vlasovMeasure f s) with hI
  have hmeas : ∀ i k : Fin N, Measurable (fun Z : Config N => Q (Z i) (Z k)) := by
    intro i k
    have hpm : Measurable (fun Z : Config N => ((Z i, Z k) : Phase × Phase)) :=
      (measurable_pi_apply i).prodMk (measurable_pi_apply k)
    exact hQ.comp hpm
  have hQabs : Measurable (fun p : Phase × Phase => |Q p.1 p.2|) :=
    continuous_abs.measurable.comp hQ
  have hpair : ∀ i k : Fin N, i ≠ k → Integrable (fun Z : Config N => Q (Z i) (Z k))
      (productLaw f s N) := by
    intro i k hik
    refine ⟨(hmeas i k).aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    have hF : Measurable (fun p : Phase × Phase => ENNReal.ofReal |Q p.1 p.2|) :=
      hQabs.ennreal_ofReal
    have := inddb_pair_lintegral (f := f) (s := s) (N := N) hik
      (fun z w => ENNReal.ofReal |Q z w|) hF
    simp only [Real.eNorm_eq_ofReal_abs]
    rw [this]
    exact lt_top_iff_ne_top.2 hfin
  have hterm : ∀ i j : Fin N, Integrable (fun Z : Config N =>
      if i < j then Q (Z i) (Z j) else 0) (productLaw f s N) := by
    intro i j
    by_cases hij : i < j
    · simp only [hij, ite_true]
      exact hpair i j (ne_of_lt hij)
    · simp only [hij, ite_false]
      exact integrable_zero _ _ _
  have hBint : Integrable (fun Z : Config N => pairKernelAverage Q Z) (productLaw f s N) := by
    unfold pairKernelAverage
    refine Integrable.const_mul ?_ _
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hterm i j
  refine ⟨hBint, ?_⟩
  -- pointwise domination by the absolute terms
  have hpt : ∀ Z : Config N, |pairKernelAverage Q Z| ≤
      (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, |if i < j then Q (Z i) (Z j) else 0| := by
    intro Z
    unfold pairKernelAverage
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ)⁻¹)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    apply Finset.sum_le_sum fun i _ => ?_
    exact Finset.abs_sum_le_sum_abs _ _
  have hterm_abs : ∀ i j : Fin N, ∫ Z : Config N, |if i < j then Q (Z i) (Z j) else 0|
      ∂(productLaw f s N) ≤ I.toReal := by
    intro i j
    by_cases hij : i < j
    · simp only [hij, ite_true]
      have hlin : ∫⁻ Z : Config N, ENNReal.ofReal |Q (Z i) (Z j)| ∂(productLaw f s N) = I :=
        inddb_pair_lintegral (f := f) (s := s) (N := N) (ne_of_lt hij)
          (fun z w => ENNReal.ofReal |Q z w|) (hQabs.ennreal_ofReal)
      have hn : ∀ Z : Config N, |Q (Z i) (Z j)| = ‖Q (Z i) (Z j)‖ :=
        fun Z => (Real.norm_eq_abs _).symm
      simp only [hn]
      rw [integral_norm_eq_lintegral_eNorm (hmeas i j).aestronglyMeasurable]
      simp only [Real.eNorm_eq_ofReal_abs]
      rw [hlin]
    · simp only [hij, ite_false, abs_zero, integral_zero]
      exact ENNReal.toReal_nonneg
  have hRHSint : Integrable (fun Z : Config N => (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
      |if i < j then Q (Z i) (Z j) else 0|) (productLaw f s N) :=
    Integrable.const_mul (integrable_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun j _ => (hterm i j).abs) _
  calc ∫ Z : Config N, |pairKernelAverage Q Z| ∂(productLaw f s N)
      ≤ ∫ Z : Config N, (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
          |if i < j then Q (Z i) (Z j) else 0| ∂(productLaw f s N) :=
        integral_mono hBint.abs hRHSint (fun Z => hpt Z)
    _ = (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
          ∫ Z : Config N, |if i < j then Q (Z i) (Z j) else 0| ∂(productLaw f s N) := by
        rw [integral_const_mul, integral_finsetSum _ fun i _ =>
          integrable_finsetSum _ fun j _ => (hterm i j).abs]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_finsetSum _ fun j _ => (hterm i j).abs]
    _ ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, I.toReal := by
        gcongr with i _ j _
        exact hterm_abs i j
    _ = (N : ℝ) * I.toReal := by
        rcases Nat.eq_zero_or_pos N with h0 | hpos
        · subst h0; simp
        · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have : (N : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
          field_simp

end RieszChaos.ProofsB
