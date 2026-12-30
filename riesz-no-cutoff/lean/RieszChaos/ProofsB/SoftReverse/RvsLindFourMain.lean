module

public import RieszChaos.ProofsB.SoftReverse.RvsLindFour

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory ProbabilityTheory Set Finset
open scoped NNReal

namespace RieszChaos.ProofsB

variable {m N : ℕ}

lemma rvsMom_of {P : Measure (RvsV m)} (hP : RvsMom P) {ν : Measure (RvsV m)}
    (hν : ν = P ∨ ν = rvsGamma m) : RvsMom ν := by
  rcases hν with rfl | rfl
  · exact hP
  · exact rvsMom_gamma m

/-- Elementary arithmetic behind the fourth-moment bound. -/
lemma rvs_four_arith (K R L a c n A S : ℝ) (hK : 0 ≤ K) (hR : 0 ≤ R) (hL : 0 ≤ L) (ha : 0 ≤ a)
    (hac : a ≤ c) (hc : 0 < c) (hn : 1 ≤ n) (hnc : n ≤ c) (hA0 : 0 ≤ A)
    (hA : A ≤ (K + 1) * R ^ 4) (hS : S ≤ a * ((K ^ 2 + K) * R ^ 4 + L ^ 2 * R ^ 2)) :
    c⁻¹ ^ 4 * (3 * a ^ 2 * A + S)
      ≤ (3 * (K + 1) + K ^ 2 + K + 1) * ((n⁻¹) ^ 2 * R ^ 4 + (n⁻¹) ^ 3 * R ^ 2 * L ^ 2) := by
  have ht0 : 0 < c⁻¹ := inv_pos.2 hc
  have ht : 0 ≤ c⁻¹ := ht0.le
  have hn0 : 0 < n := by linarith
  have hu0 : 0 ≤ n⁻¹ := (inv_pos.2 hn0).le
  have hu1 : n⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hn
  have htu : c⁻¹ ≤ n⁻¹ := inv_anti₀ hn0 hnc
  have hat : a * c⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hc]
    exact hac
  have hat0 : 0 ≤ a * c⁻¹ := mul_nonneg ha ht
  have hsq1 : (a * c⁻¹) ^ 2 ≤ 1 := pow_le_one₀ hat0 hat
  have ht2 : c⁻¹ ^ 2 ≤ n⁻¹ ^ 2 := pow_le_pow_left₀ ht htu 2
  have ht3 : c⁻¹ ^ 3 ≤ n⁻¹ ^ 3 := pow_le_pow_left₀ ht htu 3
  set u := n⁻¹ with hu
  set t := c⁻¹ with htdef
  set C := (K ^ 2 + K) * R ^ 4 + L ^ 2 * R ^ 2 with hC
  have hu3 : u ^ 3 ≤ u ^ 2 := by
    have : u ^ 3 = u ^ 2 * u := by ring
    rw [this]
    exact mul_le_of_le_one_right (by positivity) hu1
  -- first term
  have T1 : t ^ 4 * (3 * a ^ 2 * A) ≤ 3 * (K + 1) * R ^ 4 * u ^ 2 := by
    have e : t ^ 4 * (3 * a ^ 2 * A) = 3 * (a * t) ^ 2 * (t ^ 2 * A) := by ring
    rw [e]
    have hpos : 0 ≤ t ^ 2 * A := by positivity
    calc 3 * (a * t) ^ 2 * (t ^ 2 * A) ≤ 3 * 1 * (t ^ 2 * A) := by
          apply mul_le_mul_of_nonneg_right _ hpos
          exact mul_le_mul_of_nonneg_left hsq1 (by norm_num)
      _ ≤ 3 * 1 * (u ^ 2 * ((K + 1) * R ^ 4)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact mul_le_mul ht2 hA hA0 (by positivity)
      _ = 3 * (K + 1) * R ^ 4 * u ^ 2 := by ring
  -- second term
  have T2 : t ^ 4 * S ≤ u ^ 2 * (K ^ 2 + K) * R ^ 4 + u ^ 3 * L ^ 2 * R ^ 2 := by
    have h1 : t ^ 4 * S ≤ t ^ 4 * (a * C) := mul_le_mul_of_nonneg_left hS (by positivity)
    have e : t ^ 4 * (a * C) = (a * t) * t ^ 3 * C := by ring
    have hCnn : 0 ≤ C := by rw [hC]; positivity
    have h2 : (a * t) * t ^ 3 * C ≤ 1 * u ^ 3 * C := by
      have hA1 : (a * t) * t ^ 3 ≤ 1 * u ^ 3 := mul_le_mul hat ht3 (by positivity) (by norm_num)
      exact mul_le_mul_of_nonneg_right hA1 hCnn
    have h3 : u ^ 3 * C ≤ u ^ 2 * (K ^ 2 + K) * R ^ 4 + u ^ 3 * L ^ 2 * R ^ 2 := by
      have e2 : u ^ 3 * C = u ^ 3 * (K ^ 2 + K) * R ^ 4 + u ^ 3 * L ^ 2 * R ^ 2 := by rw [hC]; ring
      rw [e2]
      have hKR : 0 ≤ (K ^ 2 + K) * R ^ 4 := by positivity
      nlinarith [mul_le_mul_of_nonneg_right hu3 hKR]
    linarith [h1, e, h2, h3]
  have hsplit : c⁻¹ ^ 4 * (3 * a ^ 2 * A + S) = t ^ 4 * (3 * a ^ 2 * A) + t ^ 4 * S := by
    ring
  rw [hsplit]
  have hfin : 0 ≤ u ^ 2 * R ^ 4 := by positivity
  have hfin2 : 0 ≤ u ^ 3 * R ^ 2 * L ^ 2 := by positivity
  have hK' : u ^ 2 * (K ^ 2 + K) * R ^ 4 ≤ (K ^ 2 + K) * (u ^ 2 * R ^ 4) := by
    nlinarith
  nlinarith [T1, T2, hK', hfin, hfin2, mul_nonneg hK (sq_nonneg K), sq_nonneg K]

/-- Fourth moment of the normalised linear form `⟪c⁻¹ Σ_{j∈F} h x_j, y⟫` over the product law
of the coordinates (each `P` or `γ`) and the mark `ν` (`P` or `γ`). -/
lemma rvs_four_main {P : Measure (RvsV m)} [IsProbabilityMeasure P] (hP : RvsMom P)
    (h : RvsV m →L[ℝ] RvsV m) (hs : h.IsSymmetric) {R L : ℝ} (hR : 0 ≤ R) (hL : 0 ≤ L)
    (hPR : ∀ᵐ x ∂P, ‖h x‖ ≤ R) (hPL : ∀ᵐ z ∂(P.prod P), |inner ℝ z.1 (h z.2)| ≤ L)
    (hHS : ∑ a : Fin m, ‖h (EuclideanSpace.single a 1)‖ ^ 2 ≤ R ^ 2)
    (ρ : Fin N → Measure (RvsV m)) [∀ j, IsProbabilityMeasure (ρ j)]
    (hρ : ∀ j, ρ j = P ∨ ρ j = rvsGamma m)
    (ν : Measure (RvsV m)) [IsProbabilityMeasure ν] (hν : ν = P ∨ ν = rvsGamma m)
    (F : Finset (Fin N)) {cc : ℝ} (hcc : 0 < cc) (hFc : (F.card : ℝ) ≤ cc)
    {n : ℕ} (hn : 1 ≤ n) (hnc : (n : ℝ) ≤ cc) :
    ∫ y, ∫ x, inner ℝ (cc⁻¹ • ∑ j ∈ F, h (x j)) y ^ 4 ∂(Measure.pi ρ) ∂ν
      ≤ (3 * (Wiener.gaussFourth + 1) + Wiener.gaussFourth ^ 2 + Wiener.gaussFourth + 1)
        * (((n : ℝ)⁻¹) ^ 2 * R ^ 4 + ((n : ℝ)⁻¹) ^ 3 * R ^ 2 * L ^ 2) := by
  have hK := Wiener.gaussFourth_nonneg
  have hmomν : RvsMom ν := rvsMom_of hP hν
  have hρm : ∀ j, RvsMom (ρ j) := fun j => rvsMom_of hP (hρ j)
  have hid : ∀ (x : Fin N → RvsV m) (y : RvsV m),
      inner ℝ (cc⁻¹ • ∑ j ∈ F, h (x j)) y ^ 4 = cc⁻¹ ^ 4 * (∑ j ∈ F, inner ℝ (x j) (h y)) ^ 4 := by
    intro x y
    have e : inner ℝ (∑ j ∈ F, h (x j)) y = ∑ j ∈ F, inner ℝ (x j) (h y) := by
      rw [sum_inner]
      exact Finset.sum_congr rfl fun j _ => hs (x j) y
    rw [real_inner_smul_left, e, mul_pow]
  -- the one-coordinate fourth moments ψ_j(y) = ∫ ⟪x, h y⟫⁴ dρ_j(x)
  set ψ : Fin N → RvsV m → ℝ := fun j y => ∫ x, inner ℝ x (h y) ^ 4 ∂(ρ j) with hψdef
  have hψnn : ∀ j y, 0 ≤ ψ j y := fun j y => integral_nonneg fun x => by positivity
  have hψm : ∀ j, StronglyMeasurable (fun y => ψ j y) := fun j => by
    have hf : StronglyMeasurable (fun p : RvsV m × RvsV m => inner ℝ p.2 (h p.1) ^ 4) :=
      (by fun_prop : Continuous fun p : RvsV m × RvsV m => inner ℝ p.2 (h p.1) ^ 4).stronglyMeasurable
    exact hf.integral_prod_right' (ν := ρ j)
  have hψbd : ∀ j y, ψ j y ≤ (∫ x, ‖x‖ ^ 4 ∂(ρ j)) * ‖h y‖ ^ 4 := by
    intro j y
    rw [← integral_mul_const]
    refine integral_mono (rvsMom_int4_swap (hρm j) (h y))
      ((rvs_norm4_integrable (ρ j) (hρm j).2.2).mul_const _) fun x => ?_
    have hc := abs_real_inner_le_norm x (h y)
    calc inner ℝ x (h y) ^ 4 = |inner ℝ x (h y)| ^ 4 := (Even.pow_abs ⟨2, rfl⟩ _).symm
      _ ≤ (‖x‖ * ‖h y‖) ^ 4 := pow_le_pow_left₀ (abs_nonneg _) hc 4
      _ = ‖x‖ ^ 4 * ‖h y‖ ^ 4 := by ring
  have hψint : ∀ j, Integrable (fun y => ψ j y) ν := fun j => by
    have hg : Integrable (fun y : RvsV m => (∫ x, ‖x‖ ^ 4 ∂(ρ j)) * ‖h y‖ ^ 4) ν :=
      (rvs_norm4_integrable_lin ν hmomν.2.2 h).const_mul _
    refine hg.mono' (hψm j).aestronglyMeasurable (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hψnn j y)]
    exact hψbd j y
  -- pointwise bound in y
  have hstep2 : ∀ y : RvsV m, ∫ x, inner ℝ (cc⁻¹ • ∑ j ∈ F, h (x j)) y ^ 4 ∂(Measure.pi ρ)
      ≤ cc⁻¹ ^ 4 * (3 * (F.card : ℝ) ^ 2 * ‖h y‖ ^ 4 + ∑ j ∈ F, ψ j y) := by
    intro y
    simp_rw [hid]
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have := rvsPi_four hρm F (h y)
    calc ∫ x, (∑ j ∈ F, inner ℝ (x j) (h y)) ^ 4 ∂(Measure.pi ρ)
        ≤ 3 * ((F.card : ℝ) * ‖h y‖ ^ 2) ^ 2 + ∑ j ∈ F, ∫ y', inner ℝ y' (h y) ^ 4 ∂(ρ j) := this
      _ = 3 * (F.card : ℝ) ^ 2 * ‖h y‖ ^ 4 + ∑ j ∈ F, ψ j y := by
        simp only [hψdef]; ring
  have hΨint : Integrable (fun y : RvsV m => cc⁻¹ ^ 4 * (3 * (F.card : ℝ) ^ 2 * ‖h y‖ ^ 4
      + ∑ j ∈ F, ψ j y)) ν :=
    ((((rvs_norm4_integrable_lin ν hmomν.2.2 h).const_mul _).add
      (integrable_finsetSum F fun j _ => hψint j)).const_mul _)
  have hmain := integral_mono_of_nonneg (ae_of_all _ fun y => integral_nonneg fun x => by positivity)
    hΨint (ae_of_all _ hstep2)
  -- evaluate the outer integral
  have hA : ∫ y, ‖h y‖ ^ 4 ∂ν ≤ (Wiener.gaussFourth + 1) * R ^ 4 := by
    rcases hν with rfl | rfl
    · have := rvsP_norm4 hP h hs hR hPR hHS
      nlinarith [this, hK, pow_nonneg hR 4]
    · have := rvsG_norm4_le h hs hHS
      nlinarith [this, hK, pow_nonneg hR 4]
  have hB : ∀ j, ∫ y, ψ j y ∂ν ≤ (Wiener.gaussFourth ^ 2 + Wiener.gaussFourth) * R ^ 4
      + L ^ 2 * R ^ 2 := fun j =>
    rvs_Q_all hP h hs hR hL hPR hPL hHS (ρ j) ν (hρ j) hν
  have hIΨ : ∫ y, cc⁻¹ ^ 4 * (3 * (F.card : ℝ) ^ 2 * ‖h y‖ ^ 4 + ∑ j ∈ F, ψ j y) ∂ν
      = cc⁻¹ ^ 4 * (3 * (F.card : ℝ) ^ 2 * ∫ y, ‖h y‖ ^ 4 ∂ν + ∑ j ∈ F, ∫ y, ψ j y ∂ν) := by
    rw [integral_const_mul, integral_add ((rvs_norm4_integrable_lin ν hmomν.2.2 h).const_mul _)
      (integrable_finsetSum F fun j _ => hψint j), integral_const_mul,
      integral_finsetSum F fun j _ => hψint j]
  have hS : ∑ j ∈ F, ∫ y, ψ j y ∂ν
      ≤ (F.card : ℝ) * ((Wiener.gaussFourth ^ 2 + Wiener.gaussFourth) * R ^ 4 + L ^ 2 * R ^ 2) := by
    calc ∑ j ∈ F, ∫ y, ψ j y ∂ν
        ≤ ∑ j ∈ F, ((Wiener.gaussFourth ^ 2 + Wiener.gaussFourth) * R ^ 4 + L ^ 2 * R ^ 2) :=
          Finset.sum_le_sum fun j _ => hB j
      _ = (F.card : ℝ) * ((Wiener.gaussFourth ^ 2 + Wiener.gaussFourth) * R ^ 4 + L ^ 2 * R ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hA0 : 0 ≤ ∫ y, ‖h y‖ ^ 4 ∂ν := integral_nonneg fun y => by positivity
  have hSnn : 0 ≤ ∑ j ∈ F, ∫ y, ψ j y ∂ν :=
    Finset.sum_nonneg fun j _ => integral_nonneg fun y => hψnn j y
  calc ∫ y, ∫ x, inner ℝ (cc⁻¹ • ∑ j ∈ F, h (x j)) y ^ 4 ∂(Measure.pi ρ) ∂ν
      ≤ ∫ y, cc⁻¹ ^ 4 * (3 * (F.card : ℝ) ^ 2 * ‖h y‖ ^ 4 + ∑ j ∈ F, ψ j y) ∂ν := hmain
    _ = cc⁻¹ ^ 4 * (3 * (F.card : ℝ) ^ 2 * ∫ y, ‖h y‖ ^ 4 ∂ν + ∑ j ∈ F, ∫ y, ψ j y ∂ν) := hIΨ
    _ ≤ _ := rvs_four_arith Wiener.gaussFourth R L (F.card : ℝ) cc (n : ℝ) _ _ hK hR hL
          (Nat.cast_nonneg _) hFc (lt_of_lt_of_le (by norm_num) (hn1.trans hnc)) hn1 hnc hA0 hA hS

end RieszChaos.ProofsB
