module

public import ChaosF.Final.Proofs.TrjNearA

/-! # Part F, `trj_near` N2: the near force on one inner step (prefix `trn_`)

`trn_step_pairs`: on a step `I` with a list `S` (a union of whole components, `IsList`), the integral of
`∑_i ∑_{j ≠ i, r_ij ≤ r} q ‖K_ε(x_ij)‖` is at most `2 · trjPairCount · Bd`, where `Bd` is the virial bound of
`trn_virial` with the common integer `K ≥ |Sᶜ|, |B|` (`B` a component of `S`).  A pair which comes within `r`
lies in one component of the graph; the complement `Sᶜ` and each component are closed under the graph,
so `trn_virial` applies to them. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical Finset
open ChaosF

theorem trn_pair_le {N : ℕ} (A : Finset (Fin N)) (g : Fin N → Fin N → ℝ) (hg : ∀ i j, 0 ≤ g i j)
    (hsymm : ∀ i j, g i j = g j i) {i j : Fin N} (hi : i ∈ A) (hj : j ∈ A) (hij : i ≠ j) :
    g i j ≤ ∑ l ∈ A, ∑ l' ∈ A.filter (fun l' => l < l'), g l l' := by
  have key : ∀ x y : Fin N, x ∈ A → y ∈ A → x < y → g x y ≤ ∑ l ∈ A, ∑ l' ∈ A.filter (fun l' => l < l'), g l l' := by
    intro x y hx hy hxy
    have h1 : g x y ≤ ∑ l' ∈ A.filter (fun l' => x < l'), g x l' :=
      Finset.single_le_sum (fun l' _ => hg x l') (Finset.mem_filter.2 ⟨hy, hxy⟩)
    have h2 : ∑ l' ∈ A.filter (fun l' => x < l'), g x l' ≤ ∑ l ∈ A, ∑ l' ∈ A.filter (fun l' => l < l'), g l l' :=
      Finset.single_le_sum (f := fun l => ∑ l' ∈ A.filter (fun l' => l < l'), g l l')
        (fun l _ => Finset.sum_nonneg fun l' _ => hg l l') hx
    exact h1.trans h2
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i j hi hj h
  · rw [hsymm]
    exact key j i hj hi h

theorem trn_comp_mem {N : ℕ} (I : ChaosF.Step N) (Z : ℝ → Config N) (i x : Fin N) :
    x ∈ I.comp Z i ↔ (I.graph Z).Reachable i x := by
  unfold ChaosF.Step.comp
  simp [Finset.mem_filter]

theorem trn_comp_closed {N : ℕ} (I : ChaosF.Step N) (Z : ℝ → Config N) (i : Fin N) :
    ∀ l ∈ I.comp Z i, I.comp Z l ⊆ I.comp Z i := by
  intro l hl x hx
  rw [trn_comp_mem] at hl hx ⊢
  exact hl.trans hx

theorem trn_compl_closed {N : ℕ} (I : ChaosF.Step N) (Z : ℝ → Config N) (S : Finset (Fin N))
    (hS : ∀ i ∈ S, I.comp Z i ⊆ S) : ∀ l ∉ S, ∀ x ∈ I.comp Z l, x ∉ S := by
  intro l hl x hx hxS
  apply hl
  have hlx : l ∈ I.comp Z x := by
    rw [trn_comp_mem] at hx ⊢
    exact hx.symm
  exact hS x hxS hlx

theorem trn_step_pairs : ∃ Cs : ℝ, 0 < Cs ∧ ∀ (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (ε : ℝ) (hε : 0 < ε) (N : ℕ)
    (hN : 1 ≤ N) (Z : ℝ → Config N)
    (hZ : ∀ t, HasDerivAt Z (CoulombCutoff.particleField (coreForce ζ ε) (Z t)) t)
    (hdist : ∀ t, ∀ i j : Fin N, i ≠ j → (Z t i).1 ≠ (Z t j).1)
    (I : ChaosF.Step N) (hab : I.a ≤ I.b) (S : Finset (Fin N)) (Λ : ℝ) (m₁ : ℕ) (hL : I.IsList Z Λ m₁ S)
    (r : ℝ) (hrd : r ≤ I.d) (hεd : ε ≤ I.d) (Cf : ℝ) (hCf : 0 ≤ Cf)
    (hfar : ∀ u ∈ Icc I.a I.b, ∀ l : Fin N, ∑ j ∈ univ.erase l, charge N / max I.d ‖(Z u l).1 - (Z u j).1‖ ^ 2 ≤ Cf)
    (K : ℕ) (hK1 : 1 ≤ K) (hKS : ((Sᶜ).card : ℝ) ≤ K) (hKm : (m₁ : ℝ) ≤ K),
    (∫ u in I.a..I.b, ∑ i : Fin N, ∑ j ∈ (univ.erase i).filter (fun j => ‖(Z u i).1 - (Z u j).1‖ ≤ r),
        charge N * ‖coreForce ζ ε ((Z u i).1 - (Z u j).1)‖) ≤
      2 * (trjPairCount Z I.a I.b r : ℝ) * (Cs * ((K : ℝ) ^ 3 * Real.sqrt (charge N / ε) +
        (K : ℝ) * ((K : ℝ) * Cf * (I.b - I.a)))) := by
  obtain ⟨Cv, hCv, hV⟩ := trn_virial
  refine ⟨Cv, hCv, ?_⟩
  intro ζ hζ ε hε N hN Z hZ hdist I hab S Λ m₁ hL r hrd hεd Cf hCf hfar K hK1 hKS hKm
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
    ∃ u ∈ Icc I.a I.b, ‖(Z u p.1).1 - (Z u p.2).1‖ ≤ r) with hP
  -- the pairs which come within `r` on the step
  set P : Finset (Fin N × Fin N) := univ.filter (fun p => p.1 ≠ p.2 ∧
    ∃ u ∈ Icc I.a I.b, ‖(Z u p.1).1 - (Z u p.2).1‖ ≤ r) with hP
  set Bd : ℝ := Cv * ((K : ℝ) ^ 3 * Real.sqrt (charge N / ε) + (K : ℝ) * ((K : ℝ) * Cf * (I.b - I.a))) with hBd
  have hIntP : ∀ p : Fin N × Fin N, IntervalIntegrable
      (fun u => charge N * ‖coreForce ζ ε ((Z u p.1).1 - (Z u p.2).1)‖) volume I.a I.b :=
    fun p => (hfcont p.1 p.2).intervalIntegrable _ _
  -- the pointwise comparison with the sum over `P`
  have hpt : ∀ u ∈ Icc I.a I.b, (∑ i : Fin N, ∑ j ∈ (univ.erase i).filter (fun j => ‖(Z u i).1 - (Z u j).1‖ ≤ r),
      charge N * ‖coreForce ζ ε ((Z u i).1 - (Z u j).1)‖) ≤
      ∑ p ∈ P, charge N * ‖coreForce ζ ε ((Z u p.1).1 - (Z u p.2).1)‖ := by
    intro u hu
    have hL' : ∀ i : Fin N, ∑ j ∈ (univ.erase i).filter (fun j => ‖(Z u i).1 - (Z u j).1‖ ≤ r),
        charge N * ‖coreForce ζ ε ((Z u i).1 - (Z u j).1)‖ =
        ∑ j : Fin N, if ‖(Z u i).1 - (Z u j).1‖ ≤ r then charge N * ‖coreForce ζ ε ((Z u i).1 - (Z u j).1)‖ else 0 := by
      intro i
      rw [Finset.sum_filter, Finset.sum_erase]
      rw [hfzero]
      simp
    have hR : ∑ p ∈ P, charge N * ‖coreForce ζ ε ((Z u p.1).1 - (Z u p.2).1)‖ =
        ∑ i : Fin N, ∑ j : Fin N, if (i ≠ j ∧ ∃ u ∈ Icc I.a I.b, ‖(Z u i).1 - (Z u j).1‖ ≤ r)
          then charge N * ‖coreForce ζ ε ((Z u i).1 - (Z u j).1)‖ else 0 := by
      rw [hP, Finset.sum_filter, Fintype.sum_prod_type]
    simp only [hL']
    rw [hR]
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    by_cases h : ‖(Z u i).1 - (Z u j).1‖ ≤ r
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
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h, u, hu, hr⟩)
      · apply Finset.mem_union_right
        refine Finset.mem_image.2 ⟨(p.2, p.1), Finset.mem_filter.2 ⟨Finset.mem_univ _, h, u, hu, ?_⟩, rfl⟩
        rw [norm_sub_rev]
        exact hr
    have hc : P.card ≤ 2 * Q.card := by
      calc P.card ≤ (Q ∪ Q.image Prod.swap).card := Finset.card_le_card hsub
        _ ≤ Q.card + (Q.image Prod.swap).card := Finset.card_union_le _ _
        _ ≤ Q.card + Q.card := Nat.add_le_add_left Finset.card_image_le _
        _ = 2 * Q.card := by ring
    rw [hQc] at hc
    exact_mod_cast hc
  -- each pair of `P` is bounded by the virial bound of its closed set
  have hpair : ∀ p ∈ P, ∫ u in I.a..I.b, charge N * ‖coreForce ζ ε ((Z u p.1).1 - (Z u p.2).1)‖ ≤ Bd := by
    rintro ⟨i, j⟩ hp
    rw [hP, Finset.mem_filter] at hp
    obtain ⟨-, hne, u0, hu0, hu0r⟩ := hp
    have hadj : (I.graph Z).Adj i j := by
      unfold ChaosF.Step.graph
      rw [SimpleGraph.fromRel_adj]
      exact ⟨hne, Or.inl ⟨u0, hu0, hu0r.trans hrd⟩⟩
    have hjmem : j ∈ I.comp Z i := (trn_comp_mem I Z i j).2 hadj.reachable
    by_cases hiS : i ∈ S
    · have hcl := trn_comp_closed I Z i
      have hiA : i ∈ I.comp Z i := (trn_comp_mem I Z i i).2 (SimpleGraph.Reachable.refl i)
      have hcardA : ((I.comp Z i).card : ℝ) ≤ K :=
        le_trans (by exact_mod_cast hL.bounded i hiS) hKm
      have hVA := hV ζ hζ ε hε N hN Z hZ hdist (I.comp Z i) K hK1 hcardA I.a I.b hab I.d Cf hCf hεd
        (trn_sep I Z (I.comp Z i) hcl) (fun u hu l _ => hfar u hu l)
      have hle := intervalIntegral.integral_mono_on hab (hIntP (i, j))
        (((continuous_finsetSum _ fun l _ => continuous_finsetSum _ fun l' _ => hfcont l l').intervalIntegrable _ _))
        (fun u _ => trn_pair_le (I.comp Z i) (fun x y => charge N * ‖coreForce ζ ε ((Z u x).1 - (Z u y).1)‖)
          (fun x y => hfnn x y u) (fun x y => hfsymm x y u) hiA hjmem hne)
      exact hle.trans hVA
    · have hiC : i ∈ Sᶜ := Finset.mem_compl.2 hiS
      have hjC : j ∈ Sᶜ := Finset.mem_compl.2 (fun hjS => trn_compl_closed I Z S hL.closed i hiS j hjmem hjS)
      have hcl : ∀ l ∈ Sᶜ, I.comp Z l ⊆ Sᶜ := fun l hl x hx =>
        Finset.mem_compl.2 (trn_compl_closed I Z S hL.closed l (Finset.mem_compl.1 hl) x hx)
      have hVA := hV ζ hζ ε hε N hN Z hZ hdist Sᶜ K hK1 (le_trans (by exact_mod_cast le_refl _) hKS) I.a I.b hab I.d Cf hCf hεd
        (trn_sep I Z Sᶜ hcl) (fun u hu l _ => hfar u hu l)
      have hle := intervalIntegral.integral_mono_on hab (hIntP (i, j))
        (((continuous_finsetSum _ fun l _ => continuous_finsetSum _ fun l' _ => hfcont l l').intervalIntegrable _ _))
        (fun u _ => trn_pair_le Sᶜ (fun x y => charge N * ‖coreForce ζ ε ((Z u x).1 - (Z u y).1)‖)
          (fun x y => hfnn x y u) (fun x y => hfsymm x y u) hiC hjC hne)
      exact hle.trans hVA
  -- the integral of the sum over `P`
  have hsumP : ∫ u in I.a..I.b, ∑ p ∈ P, charge N * ‖coreForce ζ ε ((Z u p.1).1 - (Z u p.2).1)‖ ≤
      (P.card : ℝ) * Bd := by
    rw [intervalIntegral.integral_finsetSum (fun p _ => hIntP p)]
    calc ∑ p ∈ P, ∫ u in I.a..I.b, charge N * ‖coreForce ζ ε ((Z u p.1).1 - (Z u p.2).1)‖
        ≤ ∑ p ∈ P, Bd := Finset.sum_le_sum hpair
      _ = (P.card : ℝ) * Bd := by rw [Finset.sum_const, nsmul_eq_mul]
  have hBd0 : 0 ≤ Bd := by
    rw [hBd]
    have : 0 ≤ (K : ℝ) * ((K : ℝ) * Cf * (I.b - I.a)) := by
      apply mul_nonneg (Nat.cast_nonneg K)
      apply mul_nonneg (mul_nonneg (Nat.cast_nonneg K) hCf) (by linarith)
    exact mul_nonneg hCv.le (add_nonneg (mul_nonneg (by positivity) (Real.sqrt_nonneg _)) this)
  -- the integrand may fail to be integrable; then its integral is zero
  have hfinal : ∫ u in I.a..I.b, (∑ i : Fin N, ∑ j ∈ (univ.erase i).filter (fun j => ‖(Z u i).1 - (Z u j).1‖ ≤ r),
      charge N * ‖coreForce ζ ε ((Z u i).1 - (Z u j).1)‖) ≤ (P.card : ℝ) * Bd := by
    by_cases hT : IntervalIntegrable (fun u => ∑ i : Fin N, ∑ j ∈ (univ.erase i).filter
        (fun j => ‖(Z u i).1 - (Z u j).1‖ ≤ r), charge N * ‖coreForce ζ ε ((Z u i).1 - (Z u j).1)‖) volume I.a I.b
    · have hmono := intervalIntegral.integral_mono_on hab hT
        ((continuous_finsetSum _ fun p _ => hfcont p.1 p.2).intervalIntegrable _ _) hpt
      exact hmono.trans hsumP
    · rw [intervalIntegral.integral_undef hT]
      exact mul_nonneg (Nat.cast_nonneg _) hBd0
  calc _ ≤ (P.card : ℝ) * Bd := hfinal
    _ ≤ 2 * (trjPairCount Z I.a I.b r : ℝ) * Bd := mul_le_mul_of_nonneg_right hcardP hBd0
    _ = _ := by rw [hBd]

end ChaosF.Proofs
