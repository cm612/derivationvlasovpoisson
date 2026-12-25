module

public import ChaosF.Final.Proofs.TrjNearB

/-! # Part F, `trj_near` N2' (prefix `trn_`): the near force on one inner step, two list sizes

`trn_step_pairs2`: the pairs with `i` in a list `S` (components of size `≤ m`) are bounded by the virial
bound of their component; the pairs with `i ∉ S` lie in the complement `Sᶜ` (of size `≤ K₀`), and their
sum is bounded by twice the virial bound of `Sᶜ` (`trn_virial`, applied once). -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical Finset
open ChaosF

/-- The full double sum over a finset is twice the sum over the pairs `i < j`, for a symmetric kernel
with zero diagonal. -/
theorem trn_sum_full {N : ℕ} (A : Finset (Fin N)) (g : Fin N → Fin N → ℝ) (hsym : ∀ i j, g i j = g j i)
    (hdiag : ∀ i, g i i = 0) :
    ∑ i ∈ A, ∑ j ∈ A, g i j = 2 * ∑ i ∈ A, ∑ j ∈ A.filter (fun j => i < j), g i j := by
  have hsplit : ∀ i j, g i j = (if i < j then g i j else 0) + (if j < i then g i j else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · simp [h, not_lt.2 h.le]
    · subst h; simp [hdiag]
    · simp [h, not_lt.2 h.le]
  have h2 : ∑ i ∈ A, ∑ j ∈ A, (if j < i then g i j else 0) = ∑ i ∈ A, ∑ j ∈ A, (if i < j then g i j else 0) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    by_cases hxy : x < y
    · simp [hxy, hsym]
    · simp [hxy]
  calc ∑ i ∈ A, ∑ j ∈ A, g i j
      = ∑ i ∈ A, ∑ j ∈ A, ((if i < j then g i j else 0) + (if j < i then g i j else 0)) := by
        apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; exact hsplit i j
    _ = ∑ i ∈ A, ∑ j ∈ A, (if i < j then g i j else 0) + ∑ i ∈ A, ∑ j ∈ A, (if i < j then g i j else 0) := by
        simp only [Finset.sum_add_distrib]; rw [h2]
    _ = 2 * ∑ i ∈ A, ∑ j ∈ A.filter (fun j => i < j), g i j := by
        simp only [Finset.sum_filter]; ring

theorem trn_step_pairs2 : ∃ Cs : ℝ, 0 < Cs ∧ ∀ (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (ε : ℝ) (hε : 0 < ε) (N : ℕ)
    (hN : 1 ≤ N) (Z : ℝ → Config N)
    (hZ : ∀ t, HasDerivAt Z (CoulombCutoff.particleField (coreForce ζ ε) (Z t)) t)
    (hdist : ∀ t, ∀ i j : Fin N, i ≠ j → (Z t i).1 ≠ (Z t j).1)
    (I : ChaosF.Step N) (hab : I.a ≤ I.b) (S : Finset (Fin N)) (Λ : ℝ) (m₁ : ℕ) (hL : I.IsList Z Λ m₁ S)
    (r : ℝ) (hrd : r ≤ I.d) (hεd : ε ≤ I.d) (Cf : ℝ) (hCf : 0 ≤ Cf)
    (hfar : ∀ u ∈ Icc I.a I.b, ∀ l : Fin N, ∑ j ∈ univ.erase l, charge N / max I.d ‖(Z u l).1 - (Z u j).1‖ ^ 2 ≤ Cf)
    (K₀ m : ℕ) (hK1 : 1 ≤ K₀) (hm : 1 ≤ m) (hKS : ((Sᶜ).card : ℝ) ≤ K₀) (hKm : (m₁ : ℝ) ≤ m),
    (∫ u in I.a..I.b, ∑ i : Fin N, ∑ j ∈ (univ.erase i).filter (fun j => ‖(Z u i).1 - (Z u j).1‖ < r),
        charge N * ‖coreForce ζ ε ((Z u i).1 - (Z u j).1)‖) ≤
      2 * (Cs * ((K₀ : ℝ) ^ 3 * Real.sqrt (charge N / ε) + (K₀ : ℝ) ^ 2 * Cf * (I.b - I.a))) +
      2 * (trjPairCount Z I.a I.b r : ℝ) *
        (Cs * ((m : ℝ) ^ 3 * Real.sqrt (charge N / ε) + (m : ℝ) ^ 2 * Cf * (I.b - I.a))) := by
  obtain ⟨Cv, hCv, hV⟩ := trn_virial
  refine ⟨Cv, hCv, ?_⟩
  intro ζ hζ ε hε N hN Z hZ hdist I hab S Λ m₁ hL r hrd hεd Cf hCf hfar K₀ m hK1 hm hKS hKm
  classical
  have hZc : Continuous Z := continuous_iff_continuousAt.2 fun t => (hZ t).continuousAt
  have hcomp : ∀ i : Fin N, Continuous fun u => (Z u i).1 := fun i =>
    continuous_fst.comp ((continuous_apply i).comp hZc)
  have hfnn : ∀ i j u, 0 ≤ charge N * ‖coreForce ζ ε ((Z u i).1 - (Z u j).1)‖ := fun i j u =>
    mul_nonneg (by unfold charge; positivity) (norm_nonneg _)
  have hfsymm : ∀ i j u, charge N * ‖coreForce ζ ε ((Z u i).1 - (Z u j).1)‖ =
      charge N * ‖coreForce ζ ε ((Z u j).1 - (Z u i).1)‖ := by
    intro i j u
    rw [← neg_sub (Z u i).1 (Z u j).1, sv_coreForce_neg, norm_neg]
  have hfzero : ∀ u i, charge N * ‖coreForce ζ ε ((Z u i).1 - (Z u i).1)‖ = 0 := by
    intro u i
    rw [sub_self]
    unfold coreForce
    simp
  have hfcont : ∀ i j, Continuous fun u => charge N * ‖coreForce ζ ε ((Z u i).1 - (Z u j).1)‖ := fun i j =>
    continuous_const.mul ((sv_norm_coreForce_cont hζ hε).comp ((hcomp i).sub (hcomp j)))
  -- the pairs which come within `r` on the step
  set P : Finset (Fin N × Fin N) := univ.filter (fun p => p.1 ≠ p.2 ∧
    ∃ u ∈ Icc I.a I.b, ‖(Z u p.1).1 - (Z u p.2).1‖ < r) with hP
  have hIntP : ∀ p : Fin N × Fin N, IntervalIntegrable
      (fun u => charge N * ‖coreForce ζ ε ((Z u p.1).1 - (Z u p.2).1)‖) volume I.a I.b :=
    fun p => (hfcont p.1 p.2).intervalIntegrable _ _
  have hsumcont : ∀ (A : Finset (Fin N × Fin N)), Continuous fun u => ∑ p ∈ A,
      charge N * ‖coreForce ζ ε ((Z u p.1).1 - (Z u p.2).1)‖ := fun A =>
    continuous_finsetSum _ fun p _ => hfcont p.1 p.2
  -- the pointwise comparison with the sum over `P`
  have hpt : ∀ u ∈ Icc I.a I.b, (∑ i : Fin N, ∑ j ∈ (univ.erase i).filter (fun j => ‖(Z u i).1 - (Z u j).1‖ < r),
      charge N * ‖coreForce ζ ε ((Z u i).1 - (Z u j).1)‖) ≤
      ∑ p ∈ P, charge N * ‖coreForce ζ ε ((Z u p.1).1 - (Z u p.2).1)‖ := by
    intro u hu
    have hL' : ∀ i : Fin N, ∑ j ∈ (univ.erase i).filter (fun j => ‖(Z u i).1 - (Z u j).1‖ < r),
        charge N * ‖coreForce ζ ε ((Z u i).1 - (Z u j).1)‖ =
        ∑ j : Fin N, if ‖(Z u i).1 - (Z u j).1‖ < r then charge N * ‖coreForce ζ ε ((Z u i).1 - (Z u j).1)‖ else 0 := by
      intro i
      rw [Finset.sum_filter, Finset.sum_erase]
      rw [hfzero]
      simp
    have hR : ∑ p ∈ P, charge N * ‖coreForce ζ ε ((Z u p.1).1 - (Z u p.2).1)‖ =
        ∑ i : Fin N, ∑ j : Fin N, if (i ≠ j ∧ ∃ u ∈ Icc I.a I.b, ‖(Z u i).1 - (Z u j).1‖ < r)
          then charge N * ‖coreForce ζ ε ((Z u i).1 - (Z u j).1)‖ else 0 := by
      rw [hP, Finset.sum_filter, Fintype.sum_prod_type]
    simp only [hL']
    rw [hR]
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    by_cases h : ‖(Z u i).1 - (Z u j).1‖ < r
    · by_cases hij : i = j
      · subst hij
        rw [if_pos h, hfzero u i]
        split_ifs <;> first | exact hfnn i i u | exact le_rfl
      · rw [if_pos h, if_pos ⟨hij, u, hu, h⟩]
    · rw [if_neg h]
      split_ifs <;> first | exact hfnn i j u | exact le_rfl
  -- the number of pairs
  have hcardP : (P.card : ℝ) ≤ 2 * (trjPairCount Z I.a I.b r : ℝ) := by
    set Q : Finset (Fin N × Fin N) := univ.filter (fun p => p.1 < p.2 ∧
      ∃ u ∈ Icc I.a I.b, ‖(Z u p.1).1 - (Z u p.2).1‖ ≤ r) with hQ
    have hQc : Q.card = trjPairCount Z I.a I.b r := rfl
    have hsub : P ⊆ Q ∪ Q.image Prod.swap := by
      intro p hp
      rw [hP, Finset.mem_filter] at hp
      obtain ⟨-, hne, u, hu, hr⟩ := hp
      rcases lt_or_gt_of_ne hne with h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h, u, hu, hr.le⟩)
      · apply Finset.mem_union_right
        refine Finset.mem_image.2 ⟨(p.2, p.1), Finset.mem_filter.2 ⟨Finset.mem_univ _, h, u, hu, ?_⟩, rfl⟩
        rw [norm_sub_rev]
        exact hr.le
    have hc : P.card ≤ 2 * Q.card := by
      calc P.card ≤ (Q ∪ Q.image Prod.swap).card := Finset.card_le_card hsub
        _ ≤ Q.card + (Q.image Prod.swap).card := Finset.card_union_le _ _
        _ ≤ Q.card + Q.card := Nat.add_le_add_left Finset.card_image_le _
        _ = 2 * Q.card := by ring
    rw [hQc] at hc
    exact_mod_cast hc
  have hBd0 : 0 ≤ Cv * ((m : ℝ) ^ 3 * Real.sqrt (charge N / ε) + (m : ℝ) * ((m : ℝ) * Cf * (I.b - I.a))) := by
    have h1 : 0 ≤ (m : ℝ) * ((m : ℝ) * Cf * (I.b - I.a)) := by
      apply mul_nonneg (Nat.cast_nonneg m)
      apply mul_nonneg (mul_nonneg (Nat.cast_nonneg m) hCf) (by linarith)
    exact mul_nonneg hCv.le (add_nonneg (mul_nonneg (by positivity) (Real.sqrt_nonneg _)) h1)
  have hBS0 : 0 ≤ Cv * ((K₀ : ℝ) ^ 3 * Real.sqrt (charge N / ε) + (K₀ : ℝ) * ((K₀ : ℝ) * Cf * (I.b - I.a))) := by
    have h1 : 0 ≤ (K₀ : ℝ) * ((K₀ : ℝ) * Cf * (I.b - I.a)) := by
      apply mul_nonneg (Nat.cast_nonneg K₀)
      apply mul_nonneg (mul_nonneg (Nat.cast_nonneg K₀) hCf) (by linarith)
    exact mul_nonneg hCv.le (add_nonneg (mul_nonneg (by positivity) (Real.sqrt_nonneg _)) h1)
  -- the pairs of `P` with `i ∈ S`: each one is bounded by the virial bound of its component (`m`)
  have hP1 : ∀ p ∈ P.filter (fun p => p.1 ∈ S), ∫ u in I.a..I.b, charge N * ‖coreForce ζ ε ((Z u p.1).1 - (Z u p.2).1)‖ ≤
      Cv * ((m : ℝ) ^ 3 * Real.sqrt (charge N / ε) + (m : ℝ) * ((m : ℝ) * Cf * (I.b - I.a))) := by
    rintro ⟨i, j⟩ hp
    rw [Finset.mem_filter, hP, Finset.mem_filter] at hp
    obtain ⟨⟨-, hne, u0, hu0, hu0r⟩, hiS⟩ := hp
    have hadj : (I.graph Z).Adj i j := by
      unfold ChaosF.Step.graph
      rw [SimpleGraph.fromRel_adj]
      exact ⟨hne, Or.inl ⟨u0, hu0, hu0r.le.trans hrd⟩⟩
    have hjmem : j ∈ I.comp Z i := (trn_comp_mem I Z i j).2 hadj.reachable
    have hcl := trn_comp_closed I Z i
    have hiA : i ∈ I.comp Z i := (trn_comp_mem I Z i i).2 (SimpleGraph.Reachable.refl i)
    have hcardA : ((I.comp Z i).card : ℝ) ≤ m :=
      le_trans (by exact_mod_cast hL.bounded i hiS) hKm
    have hVA := hV ζ hζ ε hε N hN Z hZ hdist (I.comp Z i) m hm hcardA I.a I.b hab I.d Cf hCf hεd
      (trn_sep I Z (I.comp Z i) hcl) (fun u hu l _ => hfar u hu l)
    have hle := intervalIntegral.integral_mono_on hab (hIntP (i, j))
      (((continuous_finsetSum _ fun l _ => continuous_finsetSum _ fun l' _ => hfcont l l').intervalIntegrable (μ := volume) _ _))
      (fun u _ => trn_pair_le (I.comp Z i) (fun x y => charge N * ‖coreForce ζ ε ((Z u x).1 - (Z u y).1)‖)
        (fun x y => hfnn x y u) (fun x y => hfsymm x y u) hiA hjmem hne)
    exact hle.trans hVA
  -- the pairs of `P` with `i ∉ S`: they lie in `Sᶜ × Sᶜ`, and their sum is at most twice the virial sum of `Sᶜ`
  have hcl : ∀ l ∈ Sᶜ, I.comp Z l ⊆ Sᶜ := fun l hl x hx =>
    Finset.mem_compl.2 (trn_compl_closed I Z S hL.closed l (Finset.mem_compl.1 hl) x hx)
  have hP2sub : ∀ u, ∑ p ∈ P.filter (fun p => p.1 ∉ S), charge N * ‖coreForce ζ ε ((Z u p.1).1 - (Z u p.2).1)‖ ≤
      ∑ i ∈ Sᶜ, ∑ j ∈ Sᶜ, charge N * ‖coreForce ζ ε ((Z u i).1 - (Z u j).1)‖ := by
    intro u
    rw [← Finset.sum_product']
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      rw [Finset.mem_filter, hP, Finset.mem_filter] at hp
      obtain ⟨⟨-, hne, u0, hu0, hu0r⟩, hiS⟩ := hp
      have hadj : (I.graph Z).Adj p.1 p.2 := by
        unfold ChaosF.Step.graph
        rw [SimpleGraph.fromRel_adj]
        exact ⟨hne, Or.inl ⟨u0, hu0, hu0r.le.trans hrd⟩⟩
      have hjmem : p.2 ∈ I.comp Z p.1 := (trn_comp_mem I Z p.1 p.2).2 hadj.reachable
      have hjS : p.2 ∉ S := fun hjS => trn_compl_closed I Z S hL.closed p.1 hiS p.2 hjmem hjS
      exact Finset.mem_product.2 ⟨Finset.mem_compl.2 hiS, Finset.mem_compl.2 hjS⟩
    · intro p _ _
      exact hfnn p.1 p.2 u
  have hP2 : ∫ u in I.a..I.b, ∑ p ∈ P.filter (fun p => p.1 ∉ S), charge N * ‖coreForce ζ ε ((Z u p.1).1 - (Z u p.2).1)‖ ≤
      2 * (Cv * ((K₀ : ℝ) ^ 3 * Real.sqrt (charge N / ε) + (K₀ : ℝ) * ((K₀ : ℝ) * Cf * (I.b - I.a)))) := by
    have hVA := hV ζ hζ ε hε N hN Z hZ hdist Sᶜ K₀ hK1 hKS I.a I.b hab I.d Cf hCf hεd
      (trn_sep I Z Sᶜ hcl) (fun u hu l _ => hfar u hu l)
    have hcont : Continuous fun u => ∑ i ∈ Sᶜ, ∑ j ∈ Sᶜ, charge N * ‖coreForce ζ ε ((Z u i).1 - (Z u j).1)‖ :=
      continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => hfcont i j
    have hsym : ∀ u, ∑ i ∈ Sᶜ, ∑ j ∈ Sᶜ, charge N * ‖coreForce ζ ε ((Z u i).1 - (Z u j).1)‖ =
        2 * ∑ i ∈ Sᶜ, ∑ j ∈ Sᶜ.filter (fun j => i < j), charge N * ‖coreForce ζ ε ((Z u i).1 - (Z u j).1)‖ :=
      fun u => trn_sum_full Sᶜ (fun i j => charge N * ‖coreForce ζ ε ((Z u i).1 - (Z u j).1)‖)
        (fun i j => hfsymm i j u) (fun i => hfzero u i)
    have hle := intervalIntegral.integral_mono_on hab
      ((continuous_finsetSum _ fun p _ => hfcont p.1 p.2).intervalIntegrable (μ := volume) _ _)
      (hcont.intervalIntegrable (μ := volume) _ _) (fun u _ => hP2sub u)
    have hsymInt : ∫ u in I.a..I.b, ∑ i ∈ Sᶜ, ∑ j ∈ Sᶜ, charge N * ‖coreForce ζ ε ((Z u i).1 - (Z u j).1)‖ =
        ∫ u in I.a..I.b, 2 * ∑ i ∈ Sᶜ, ∑ j ∈ Sᶜ.filter (fun j => i < j), charge N * ‖coreForce ζ ε ((Z u i).1 - (Z u j).1)‖ :=
      intervalIntegral.integral_congr (fun u _ => hsym u)
    rw [hsymInt, intervalIntegral.integral_const_mul] at hle
    have h2 : (0 : ℝ) ≤ 2 := by norm_num
    linarith [mul_le_mul_of_nonneg_left hVA h2]
  -- the integral of the sum over `P`, split into the two parts
  have hsplit : ∀ u, ∑ p ∈ P, charge N * ‖coreForce ζ ε ((Z u p.1).1 - (Z u p.2).1)‖ =
      ∑ p ∈ P.filter (fun p => p.1 ∈ S), charge N * ‖coreForce ζ ε ((Z u p.1).1 - (Z u p.2).1)‖ +
      ∑ p ∈ P.filter (fun p => p.1 ∉ S), charge N * ‖coreForce ζ ε ((Z u p.1).1 - (Z u p.2).1)‖ :=
    fun u => (Finset.sum_filter_add_sum_filter_not P _ _).symm
  have hI1 : ∫ u in I.a..I.b, ∑ p ∈ P.filter (fun p => p.1 ∈ S), charge N * ‖coreForce ζ ε ((Z u p.1).1 - (Z u p.2).1)‖ ≤
      (P.card : ℝ) * (Cv * ((m : ℝ) ^ 3 * Real.sqrt (charge N / ε) + (m : ℝ) * ((m : ℝ) * Cf * (I.b - I.a)))) := by
    rw [intervalIntegral.integral_finsetSum (fun p _ => hIntP p)]
    calc ∑ p ∈ P.filter (fun p => p.1 ∈ S), ∫ u in I.a..I.b, charge N * ‖coreForce ζ ε ((Z u p.1).1 - (Z u p.2).1)‖
        ≤ ∑ p ∈ P.filter (fun p => p.1 ∈ S), (Cv * ((m : ℝ) ^ 3 * Real.sqrt (charge N / ε) + (m : ℝ) * ((m : ℝ) * Cf * (I.b - I.a)))) :=
          Finset.sum_le_sum hP1
      _ ≤ (P.card : ℝ) * (Cv * ((m : ℝ) ^ 3 * Real.sqrt (charge N / ε) + (m : ℝ) * ((m : ℝ) * Cf * (I.b - I.a)))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _) hBd0
  have hBm0' : 0 ≤ 2 * (trjPairCount Z I.a I.b r : ℝ) *
      (Cv * ((m : ℝ) ^ 3 * Real.sqrt (charge N / ε) + (m : ℝ) * ((m : ℝ) * Cf * (I.b - I.a)))) :=
    mul_nonneg (mul_nonneg two_pos.le (Nat.cast_nonneg _)) hBd0
  by_cases hT : IntervalIntegrable (fun u => ∑ i : Fin N, ∑ j ∈ (univ.erase i).filter
      (fun j => ‖(Z u i).1 - (Z u j).1‖ < r), charge N * ‖coreForce ζ ε ((Z u i).1 - (Z u j).1)‖) volume I.a I.b
  · have hmono := intervalIntegral.integral_mono_on hab hT ((hsumcont P).intervalIntegrable (μ := volume) _ _) hpt
    have hsplitInt : ∫ u in I.a..I.b, ∑ p ∈ P, charge N * ‖coreForce ζ ε ((Z u p.1).1 - (Z u p.2).1)‖ =
        ∫ u in I.a..I.b, (∑ p ∈ P.filter (fun p => p.1 ∈ S), charge N * ‖coreForce ζ ε ((Z u p.1).1 - (Z u p.2).1)‖ +
          ∑ p ∈ P.filter (fun p => p.1 ∉ S), charge N * ‖coreForce ζ ε ((Z u p.1).1 - (Z u p.2).1)‖) :=
      intervalIntegral.integral_congr (fun u _ => hsplit u)
    have hadd : ∫ u in I.a..I.b, (∑ p ∈ P.filter (fun p => p.1 ∈ S), charge N * ‖coreForce ζ ε ((Z u p.1).1 - (Z u p.2).1)‖ +
          ∑ p ∈ P.filter (fun p => p.1 ∉ S), charge N * ‖coreForce ζ ε ((Z u p.1).1 - (Z u p.2).1)‖) =
        (∫ u in I.a..I.b, ∑ p ∈ P.filter (fun p => p.1 ∈ S), charge N * ‖coreForce ζ ε ((Z u p.1).1 - (Z u p.2).1)‖) +
        ∫ u in I.a..I.b, ∑ p ∈ P.filter (fun p => p.1 ∉ S), charge N * ‖coreForce ζ ε ((Z u p.1).1 - (Z u p.2).1)‖ :=
      intervalIntegral.integral_add
        ((hsumcont (P.filter (fun p => p.1 ∈ S))).intervalIntegrable (μ := volume) I.a I.b)
        ((hsumcont (P.filter (fun p => p.1 ∉ S))).intervalIntegrable (μ := volume) I.a I.b)
    have hcardm : (P.card : ℝ) * (Cv * ((m : ℝ) ^ 3 * Real.sqrt (charge N / ε) + (m : ℝ) * ((m : ℝ) * Cf * (I.b - I.a)))) ≤
        2 * (trjPairCount Z I.a I.b r : ℝ) *
          (Cv * ((m : ℝ) ^ 3 * Real.sqrt (charge N / ε) + (m : ℝ) * ((m : ℝ) * Cf * (I.b - I.a)))) :=
      mul_le_mul_of_nonneg_right hcardP hBd0
    linarith [hmono, hsplitInt, hadd, hI1, hP2, hcardm]
  · rw [intervalIntegral.integral_undef hT]
    have h2BS : 0 ≤ 2 * (Cv * ((K₀ : ℝ) ^ 3 * Real.sqrt (charge N / ε) + (K₀ : ℝ) * ((K₀ : ℝ) * Cf * (I.b - I.a)))) :=
      mul_nonneg two_pos.le hBS0
    linarith [hBm0', h2BS]

end ChaosF.Proofs
