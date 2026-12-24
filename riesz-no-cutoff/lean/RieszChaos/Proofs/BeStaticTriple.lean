module

public import RieszChaos.Proofs.BeStaticEst
public import RieszChaos.Proofs.BeCross

/-!
# Component bound for the distinct triple sum (FILE 3)

For a scalar kernel `gc`, centred in its second argument and bounded by `C`, and a scalar kernel
`Lc`, the expectation of `|∑_{i,j,k distinct} gc(ω_i, ω_j) Lc(ω_i, ω_k)|` is at most
`N² C √N ∫∫|Lc|`.
-/

@[expose] public section

open MeasureTheory Finset

namespace RieszChaos.Proofs

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- Factoring the `L`-term out of the inner `j`-sum of the distinct triple sum. -/
theorem bs_inner_j_factor {N : ℕ} (G : Fin N → ℝ) (L : ℝ) (i k : Fin N) :
    (∑ j : Fin N, if i ≠ j ∧ i ≠ k ∧ j ≠ k then G j * L else 0)
      = (if i ≠ k then L * ∑ j : Fin N, if j ≠ i ∧ j ≠ k then G j else 0 else 0) := by
  by_cases hik : i = k
  · subst hik; simp
  rw [if_pos hik, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h1 : j = i
  · subst h1; simp
  by_cases h2 : j = k
  · subst h2; simp
  simp [h1, h2, hik, Ne.symm h1, Ne.symm h2, mul_comm]

/-- The inner sum `∑_j [j ≠ i, j ≠ k] gc(a_i, a_j)` is bounded by `N C`. -/
theorem bs_inner_j_bound {N : ℕ} (G : Fin N → ℝ) (C : ℝ) (hC : 0 ≤ C) (hG : ∀ j, |G j| ≤ C)
    (i k : Fin N) : |∑ j : Fin N, if j ≠ i ∧ j ≠ k then G j else 0| ≤ (N : ℝ) * C := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ j ∈ (Finset.univ : Finset (Fin N)),
      |(if j ≠ i ∧ j ≠ k then G j else 0)| ≤ C := by
    intro j _
    split_ifs with h
    · exact hG j
    · simpa using hC
  refine (Finset.sum_le_sum hterm).trans_eq ?_
  simp

theorem bs_comp_triple_L1 {N : ℕ} {gc Lc : X → X → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hg : Measurable (fun p : X × X => gc p.1 p.2))
    (hgb : ∀ x y, |gc x y| ≤ C) (hgc : ∀ x, ∫ y, gc x y ∂μ = 0)
    (hL : Measurable (fun p : X × X => Lc p.1 p.2))
    (hLI : Integrable (fun p : X × X => Lc p.1 p.2) (μ.prod μ)) :
    ∫ ω, |∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
        if i ≠ j ∧ i ≠ k ∧ j ≠ k then gc (ω i) (ω j) * Lc (ω i) (ω k) else 0|
      ∂(Measure.pi fun _ : Fin N => μ)
      ≤ (N : ℝ) ^ 2 * (C * Real.sqrt N * ∫ x, ∫ y, |Lc x y| ∂μ ∂μ) := by
  set I : ℝ := ∫ x, ∫ y, |Lc x y| ∂μ ∂μ with hIdef
  have hI0 : 0 ≤ I := integral_nonneg fun x => integral_nonneg fun y => abs_nonneg _
  have hc0 : 0 ≤ C * Real.sqrt N * I := mul_nonneg (mul_nonneg hC (Real.sqrt_nonneg _)) hI0
  set F : Fin N → Fin N → (Fin N → X) → ℝ := fun i k ω =>
    if i ≠ k then |Lc (ω i) (ω k)| * |∑ j : Fin N, if j ≠ i ∧ j ≠ k then gc (ω i) (ω j) else 0|
    else 0 with hF
  have hpt : ∀ ω : Fin N → X, |∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
        if i ≠ j ∧ i ≠ k ∧ j ≠ k then gc (ω i) (ω j) * Lc (ω i) (ω k) else 0|
      ≤ ∑ i : Fin N, ∑ k : Fin N, F i k ω := by
    intro ω
    have hsum : (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
        if i ≠ j ∧ i ≠ k ∧ j ≠ k then gc (ω i) (ω j) * Lc (ω i) (ω k) else 0)
        = ∑ i : Fin N, ∑ k : Fin N, (if i ≠ k then Lc (ω i) (ω k) *
          ∑ j : Fin N, if j ≠ i ∧ j ≠ k then gc (ω i) (ω j) else 0 else 0) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      exact bs_inner_j_factor (fun j => gc (ω i) (ω j)) (Lc (ω i) (ω k)) i k
    rw [hsum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    simp only [hF]
    by_cases hik : i ≠ k
    · simp [hik, abs_mul]
    · simp [hik]
  have hmeasS : ∀ i k : Fin N, Measurable (fun ω : Fin N → X =>
      ∑ j : Fin N, if j ≠ i ∧ j ≠ k then gc (ω i) (ω j) else 0) := by
    intro i k
    refine Finset.measurable_sum _ fun j _ => ?_
    by_cases hj : j ≠ i ∧ j ≠ k
    · simp only [if_pos hj]
      have hp : Measurable (fun ω : Fin N → X => (ω i, ω j)) :=
        (measurable_pi_apply i).prodMk (measurable_pi_apply j)
      exact hg.comp hp
    · simp only [if_neg hj]
      exact measurable_const
  have hLk : ∀ i k : Fin N, i ≠ k → Integrable (fun ω : Fin N → X => |Lc (ω i) (ω k)|)
      (Measure.pi fun _ : Fin N => μ) := fun i k hk =>
    be_integrable_pair (μ := μ) hk (G := fun q : X × X => |Lc q.1 q.2|)
      (continuous_abs.measurable.comp hL) hLI.abs
  have hint : ∀ i k : Fin N, Integrable (fun ω => F i k ω) (Measure.pi fun _ : Fin N => μ) := by
    intro i k
    by_cases hk : i ≠ k
    · have hmeasF : Measurable (fun ω : Fin N → X => F i k ω) := by
        have hp : Measurable (fun ω : Fin N → X => (ω i, ω k)) :=
          (measurable_pi_apply i).prodMk (measurable_pi_apply k)
        have h1 : Measurable (fun ω : Fin N → X => |Lc (ω i) (ω k)|) :=
          continuous_abs.measurable.comp (hL.comp hp)
        have h2 : Measurable (fun ω : Fin N → X => |∑ j : Fin N, if j ≠ i ∧ j ≠ k then gc (ω i) (ω j) else 0|) :=
          continuous_abs.measurable.comp (hmeasS i k)
        have := h1.mul h2
        simp only [hF, if_pos hk]
        exact this
      refine Integrable.mono' ((hLk i k hk).mul_const ((N : ℝ) * C))
        hmeasF.aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
      simp only [hF, if_pos hk, Real.norm_eq_abs]
      rw [abs_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
      have := bs_inner_j_bound (fun j => gc (ω i) (ω j)) C hC (fun j => hgb _ _) i k
      exact mul_le_mul_of_nonneg_left this (abs_nonneg _)
    · simp only [hF, if_neg hk]
      exact integrable_const _
  have hsumInt : Integrable (fun ω => ∑ i : Fin N, ∑ k : Fin N, F i k ω)
      (Measure.pi fun _ : Fin N => μ) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => hint i k
  have hpair : ∀ i k : Fin N, ∫ ω, F i k ω ∂(Measure.pi fun _ : Fin N => μ)
      ≤ if i ≠ k then C * Real.sqrt N * I else 0 := by
    intro i k
    by_cases hk : i ≠ k
    · rw [if_pos hk]
      have := be_cross_bound (μ := μ) (N := N) (i := i) (k := k) hk (g := gc) (C := C) hg hgb hgc
        (a := fun x y => |Lc x y|) (fun x y => abs_nonneg _)
        (continuous_abs.measurable.comp hL) hLI.abs
      have heq : ∫ ω, F i k ω ∂(Measure.pi fun _ : Fin N => μ)
          = ∫ ω, |Lc (ω i) (ω k)| * |∑ j : Fin N, if j ≠ i ∧ j ≠ k then gc (ω i) (ω j) else 0|
              ∂(Measure.pi fun _ : Fin N => μ) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
        simp [hF, hk]
      rw [heq]
      exact this
    · have h0 : ∀ ω, F i k ω = 0 := fun ω => by simp [hF, hk]
      rw [if_neg hk]
      simp only [h0, integral_zero, le_refl]
  calc ∫ ω, |∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
        if i ≠ j ∧ i ≠ k ∧ j ≠ k then gc (ω i) (ω j) * Lc (ω i) (ω k) else 0|
      ∂(Measure.pi fun _ : Fin N => μ)
      ≤ ∫ ω, ∑ i : Fin N, ∑ k : Fin N, F i k ω ∂(Measure.pi fun _ : Fin N => μ) :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => abs_nonneg _) hsumInt
          (Filter.Eventually.of_forall hpt)
    _ = ∑ i : Fin N, ∑ k : Fin N, ∫ ω, F i k ω ∂(Measure.pi fun _ : Fin N => μ) := by
        rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun k _ => hint i k)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_finsetSum _ (fun k _ => hint i k)]
    _ ≤ ∑ i : Fin N, ∑ k : Fin N, (if i ≠ k then C * Real.sqrt N * I else 0) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => hpair i k
    _ ≤ ∑ i : Fin N, ∑ _k : Fin N, C * Real.sqrt N * I :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => by
          split_ifs
          · exact le_rfl
          · exact hc0
    _ = (N : ℝ) ^ 2 * (C * Real.sqrt N * I) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sq]
        ring

end RieszChaos.Proofs
