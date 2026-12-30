module

public import RieszChaos.ProofsB.Dense.CellDiagonalL2
public import RieszChaos.Proofs.TbGram2

/-! # Exact same-group compression of the time-integrated kernel -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory Metric
open scoped ENNReal

/-- A coefficient of the uncentered lattice compression lives on the
product of its two support balls. Its squared test norm is the product
of the two bump denominators. -/
theorem dense_retained_grid_diagonal_compression (μ : Measure Phase) [IsFiniteMeasure μ]
    {m : ℕ} (hm : 0 < m) (R : ℝ) (V : Finset Phase) (hV : V ⊆ tbCentres R m) (side : Phase → Bool)
    (J : Phase × Phase → ℝ) (hJ : Measurable J) {U : Set (Phase × Phase)}
    {B : ℝ≥0∞}
    (hU : ∀ a ∈ V, ∀ b ∈ V, side a = side b →
      ball a (1/(2*(m:ℝ))) ×ˢ ball b (1/(2*(m:ℝ))) ⊆ U)
    (hB : ∀ a ∈ V, ∀ b ∈ V,
      ENNReal.ofReal (tbDen μ m a * tbDen μ m b) ≤ B) :
    ENNReal.ofReal (∑ q ∈ (V ×ˢ V).filter
      (fun p => side p.1 = side p.2),
      (∫ p : Phase × Phase, bumpAt m q.1 p.1 * bumpAt m q.2 p.2 * J p ∂(μ.prod μ))^2)
      ≤ B * (∫⁻ p in U, ENNReal.ofReal (J p^2) ∂(μ.prod μ)) := by
  classical
  let I := (V ×ˢ V).filter (fun p => side p.1 = side p.2)
  let S (q : Phase × Phase) := ball q.1 (1/(2*(m:ℝ))) ×ˢ ball q.2 (1/(2*(m:ℝ)))
  let a (q p : Phase × Phase) := bumpAt m q.1 p.1 * bumpAt m q.2 p.2
  have hS (q : Phase × Phase) : MeasurableSet (S q) := measurableSet_ball.prod measurableSet_ball
  have hsupport (q p : Phase × Phase) (hp : p ∉ S q) : a q p = 0 := by
    by_contra hn
    obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hn
    exact hp ⟨by rwa [← support_bumpAt m hm],by rwa [← support_bumpAt m hm]⟩
  have hmem (q : Phase × Phase) (hq : q ∈ I) :
      q.1 ∈ V ∧ q.2 ∈ V ∧ side q.1 = side q.2 := by
    simpa only [I, Finset.mem_filter, Finset.mem_product, and_assoc] using hq
  have hd : Set.PairwiseDisjoint (I : Set (Phase × Phase)) S := by
    intro q hq r hr hqr
    have hq' := hmem q hq
    have hr' := hmem r hr
    change Disjoint (S q) (S r)
    rw [Set.disjoint_left]
    intro p hp hp'
    by_cases he : q.1 = r.1
    · have hn : q.2 ≠ r.2 := fun H => hqr (Prod.ext he H)
      have h := tb_bump_support_disjoint hm (tb_centres_sep hm (hV hq'.2.1) (hV hr'.2.1) hn)
      rw [support_bumpAt m hm, support_bumpAt m hm, Set.disjoint_left] at h
      exact h hp.2 hp'.2
    · have h := tb_bump_support_disjoint hm (tb_centres_sep hm (hV hq'.1) (hV hr'.1) he)
      rw [support_bumpAt m hm, support_bumpAt m hm, Set.disjoint_left] at h
      exact h hp.1 hp'.1
  have hab (q : Phase × Phase) : AEMeasurable (a q) ((μ.prod μ).restrict (S q)) :=
    (((bumpAt_isSmoothBounded m q.1).contDiff.continuous.measurable.comp measurable_fst).mul
      ((bumpAt_isSmoothBounded m q.2).contDiff.continuous.measurable.comp measurable_snd)).aemeasurable
  have hb (q : Phase × Phase) (hq : q ∈ I) :
      (∫⁻ p in S q, ENNReal.ofReal (a q p^2) ∂(μ.prod μ)) ≤ B := by
    have hqa := hmem q hq
    have hbump (c : Phase) : Integrable (fun p => bumpAt m c p ^ 2) μ := by
      simpa only [pow_two] using ((bumpAt_isSmoothBounded m c).mul
        (bumpAt_isSmoothBounded m c)).memLp (μ := μ) |>.integrable (by norm_num)
    have hi : Integrable (fun p : Phase × Phase => a q p ^ 2) (μ.prod μ) := by
      simpa only [a,mul_pow] using (hbump q.1).mul_prod (hbump q.2)
    calc
      _ ≤ ∫⁻ p, ENNReal.ofReal (a q p^2) ∂(μ.prod μ) := lintegral_mono' Measure.restrict_le_self (fun _ => le_rfl)
      _ = ENNReal.ofReal (tbDen μ m q.1 * tbDen μ m q.2) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun p=>sq_nonneg _)]
        simp only [a,mul_pow,tbDen]
        exact congrArg ENNReal.ofReal (integral_prod_mul
          (fun p : Phase => bumpAt m q.1 p ^ 2) (fun p : Phase => bumpAt m q.2 p ^ 2))
      _ ≤ B := hB q.1 hqa.1 q.2 hqa.2.1
  have he (q : Phase × Phase) :
      (∫ p in S q, a q p * J p ∂(μ.prod μ)) =
        ∫ p, a q p * J p ∂(μ.prod μ) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun p hp=>by rw [hsupport q p hp,zero_mul])
  have H := dense_disjoint_cell_entries (μ.prod μ) I S a J (fun q _=>hS q)
    (fun q hq=>let h := hmem q hq; hU q.1 h.1 q.2 h.2.1 h.2.2) hd (fun q _=>hab q) hJ hb
  simp_rw [he] at H
  exact H

theorem dense_grid_diagonal_compression (μ : Measure Phase) [IsFiniteMeasure μ]
    {m : ℕ} (hm : 0 < m) (R : ℝ) (side : Phase → Bool)
    (J : Phase × Phase → ℝ) (hJ : Measurable J) {U : Set (Phase × Phase)}
    {B : ℝ≥0∞}
    (hU : ∀ a ∈ tbCentres R m, ∀ b ∈ tbCentres R m, side a = side b →
      ball a (1/(2*(m:ℝ))) ×ˢ ball b (1/(2*(m:ℝ))) ⊆ U)
    (hB : ∀ a ∈ tbCentres R m, ∀ b ∈ tbCentres R m,
      ENNReal.ofReal (tbDen μ m a * tbDen μ m b) ≤ B) :
    ENNReal.ofReal (∑ q ∈ ((tbCentres R m) ×ˢ (tbCentres R m)).filter
      (fun p => side p.1 = side p.2),
      (∫ p : Phase × Phase, bumpAt m q.1 p.1 * bumpAt m q.2 p.2 * J p ∂(μ.prod μ))^2)
      ≤ B * (∫⁻ p in U, ENNReal.ofReal (J p^2) ∂(μ.prod μ)) := by
  exact dense_retained_grid_diagonal_compression μ hm R (tbCentres R m)
    (fun _ h=>h) side J hJ hU hB

end RieszChaos.ProofsB
