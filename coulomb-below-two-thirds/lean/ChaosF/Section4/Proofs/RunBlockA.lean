module

public import ChaosF.Section4.FrameDefs
public import ChaosF.Section3.Proofs.GtFinal
public import ChaosF.Section3.Proofs.VisitCounts
public import ChaosF.Section3.Proofs.ListCountsSmall
public import ChaosF.Section3.Proofs.ForestTwo
public import ChaosF.Section3.Proofs.OneList
public import ChaosF.Section4.Proofs.TestedProb

/-! # Part F, Section 3, piece 2 (A): calculus of `SampleGood`, closure of omitted sets, monotonicity -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical
open scoped ENNReal
open ChaosF ChaosF.S3

theorem run_sg_const {N : ℕ} {a C C' : ℝ} {μ : Measure (Config N)} {G : Set (Config N)}
    (h : SampleGood a C μ G) (hC : C ≤ C') : SampleGood a C' μ G :=
  ⟨h.1, h.2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le))⟩

theorem run_sg_inter {N : ℕ} {a C₁ C₂ : ℝ} {μ : Measure (Config N)} {G₁ G₂ : Set (Config N)}
    (h₁ : SampleGood a C₁ μ G₁) (h₂ : SampleGood a C₂ μ G₂) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) :
    SampleGood a (C₁ + C₂) μ (G₁ ∩ G₂) := by
  refine ⟨h₁.1.inter h₂.1, ?_⟩
  rw [Set.compl_inter]
  refine (measure_union_le _ _).trans ?_
  refine (add_le_add h₁.2 h₂.2).trans ?_
  rw [← ENNReal.ofReal_add (mul_nonneg hC₁ (Real.exp_pos _).le) (mul_nonneg hC₂ (Real.exp_pos _).le)]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

theorem run_sg_biInter {N : ℕ} {ι : Type*} [DecidableEq ι] {a : ℝ} {μ : Measure (Config N)}
    (G : ι → Set (Config N)) (I : Finset ι) (hG : ∀ i ∈ I, SampleGood a 1 μ (G i)) :
    SampleGood a (I.card : ℝ) μ (⋂ i ∈ I, G i) := by
  induction I using Finset.induction_on with
  | empty =>
    refine ⟨by simp, ?_⟩
    simp
  | @insert i s hi ih =>
    have h1 := hG i (Finset.mem_insert_self i s)
    have h2 := ih (fun j hj => hG j (Finset.mem_insert_of_mem hj))
    have h := run_sg_inter h1 h2 (by norm_num) (Nat.cast_nonneg _)
    rw [Finset.set_biInter_insert, Finset.card_insert_of_notMem hi]
    convert h using 2
    push_cast
    ring

theorem run_sg_weaken {N : ℕ} {a b C : ℝ} {μ : Measure (Config N)} {G : Set (Config N)}
    (h : SampleGood b C μ G) (hab : a + 1 ≤ b) (hC : C ≤ Real.exp (likelihoodScale N)) : SampleGood a 1 μ G := by
  refine ⟨h.1, h.2.trans ?_⟩
  apply ENNReal.ofReal_le_ofReal
  have hp : 0 ≤ likelihoodScale N := by unfold likelihoodScale; positivity
  have h1 : C * Real.exp (-b * likelihoodScale N) ≤ Real.exp (likelihoodScale N) * Real.exp (-b * likelihoodScale N) :=
    mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le
  rw [one_mul]
  refine h1.trans ?_
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith

theorem run_group_eq {N : ℕ} (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (Z : Config N) {i j : Fin N}
    (h : j ∈ group φ t₀ Z i) : group φ t₀ Z j = group φ t₀ Z i := by
  ext x
  unfold group at h ⊢
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
  exact ⟨fun hx => h.trans hx, fun hx => h.symm.trans hx⟩

theorem run_mem_group_self {N : ℕ} (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (Z : Config N) (i : Fin N) :
    i ∈ group φ t₀ Z i := by
  unfold group
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact SimpleGraph.Reachable.refl _

/-- The closure of an omitted set under groups: the closed set contains `Og` and `A`, with the card bound. -/
theorem run_closure {N : ℕ} (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (Z : Config N) (m₀ : ℕ)
    (Og A : Finset (Fin N)) (hc : GroupClosed φ t₀ Z Og) (hsz : ∀ i ∉ Og, (group φ t₀ Z i).card ≤ m₀) :
    ∃ O : Finset (Fin N), Og ⊆ O ∧ A ⊆ O ∧ GroupClosed φ t₀ Z O ∧ (O.card : ℝ) ≤ Og.card + m₀ * A.card := by
  refine ⟨Og ∪ (A \ Og).biUnion (group φ t₀ Z), Finset.subset_union_left, ?_, ?_, ?_⟩
  · intro a ha
    by_cases h : a ∈ Og
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨a, Finset.mem_sdiff.2 ⟨ha, h⟩, run_mem_group_self φ t₀ Z a⟩)
  · intro i hi
    rcases Finset.mem_union.1 hi with h | h
    · exact (hc i h).trans Finset.subset_union_left
    · obtain ⟨a, ha, hia⟩ := Finset.mem_biUnion.1 h
      intro x hx
      rw [run_group_eq φ t₀ Z hia] at hx
      exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨a, ha, hx⟩)
  · have h1 := Finset.card_union_le Og ((A \ Og).biUnion (group φ t₀ Z))
    have h2 : ((A \ Og).biUnion (group φ t₀ Z)).card ≤ ∑ a ∈ A \ Og, (group φ t₀ Z a).card :=
      Finset.card_biUnion_le
    have h3 : ∑ a ∈ A \ Og, (group φ t₀ Z a).card ≤ ∑ a ∈ A \ Og, m₀ :=
      Finset.sum_le_sum (fun a ha => hsz a (Finset.mem_sdiff.1 ha).2)
    have h4 : (A \ Og).card ≤ A.card := Finset.card_le_card Finset.sdiff_subset
    have h5 : ∑ a ∈ A \ Og, m₀ = (A \ Og).card * m₀ := by simp
    have h6 : (A \ Og).card * m₀ ≤ A.card * m₀ := Nat.mul_le_mul_right _ h4
    have hN : (Og ∪ (A \ Og).biUnion (group φ t₀ Z)).card ≤ Og.card + m₀ * A.card := by
      rw [mul_comm m₀]; omega
    exact_mod_cast hN

/-- Monotonicity helper: `c ≤ C P X` with `c ≥ 0`, `C > 0`, `P ≥ 0` gives the same with `C' ≥ C`. -/
theorem run_bound_mono {c C C' P X : ℝ} (h : c ≤ C * P * X) (hc : 0 ≤ c) (hC : 0 < C) (hP : 0 ≤ P)
    (hCC : C ≤ C') : c ≤ C' * P * X := by
  rcases eq_or_lt_of_le hP with hP0 | hP0
  · rw [← hP0] at h ⊢
    simp only [mul_zero, zero_mul] at h ⊢
    linarith
  · have hX : 0 ≤ X := by
      by_contra hX
      have h1 : C * P * X < 0 := mul_neg_of_pos_of_neg (mul_pos hC hP0) (not_le.1 hX)
      linarith
    have h2 : C * P * X ≤ C' * P * X := by
      apply mul_le_mul_of_nonneg_right _ hX
      exact mul_le_mul_of_nonneg_right hCC hP
    exact h.trans h2

theorem run_live_mono {N : ℕ} {O O' : Finset (Fin N)} (Q : Fin N → Prop) (h : O ⊆ O') :
    live O' Q ⊆ live O Q := by
  intro j hj
  simp only [live, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact ⟨fun hO => hj.1 (h hO), hj.2⟩

theorem run_visitOK_mono {N : ℕ} {φ : ℝ → ℝ → Phase → Phase} {t₀ : ℝ} {Z : Config N} {O O' : Finset (Fin N)}
    {m : ℕ} {K C : ℝ} (h : VisitOK φ t₀ Z O m K C) (hOO : O ⊆ O') : VisitOK φ t₀ Z O' m K C := by
  refine ⟨fun τ hτ => ?_, fun τ τ' hτ hτ' D' hD' => ?_⟩
  · refine le_trans ?_ (h.1 τ hτ)
    exact_mod_cast Finset.card_le_card (run_live_mono _ hOO)
  · refine le_trans ?_ (h.2 τ τ' hτ hτ' D' hD')
    exact_mod_cast Finset.card_le_card (run_live_mono _ hOO)

theorem run_listOK_mono {N : ℕ} {φ : ℝ → ℝ → Phase → Phase} {t₀ : ℝ} {Z : Config N} {O O' : Finset (Fin N)}
    {m m₀ : ℕ} {K κ c₁ C : ℝ} (h : ListOK φ t₀ Z O m m₀ K κ c₁ C) (hOO : O ⊆ O') :
    ListOK φ t₀ Z O' m m₀ K κ c₁ C := by
  intro L₁ L₂ D' h1 h2 h3 h4 h5
  obtain ⟨hA, hB⟩ := h L₁ L₂ D' h1 h2 h3 h4 h5
  refine ⟨le_trans ?_ hA, fun hD 𝒯 h𝒯 hT => hB hD 𝒯 h𝒯 (fun T hT' => ⟨Disjoint.mono_right hOO (hT T hT').1, (hT T hT').2⟩)⟩
  exact_mod_cast Finset.card_le_card (run_live_mono _ hOO)

theorem run_forestOK₂_mono {N : ℕ} {φ : ℝ → ℝ → Phase → Phase} {t₀ β k : ℝ} {Z : Config N} {m m₀ : ℕ}
    {K Λ γ γ' : ℝ} (h : ForestOK₂ φ t₀ β k Z m m₀ K Λ γ') (hk : 0 ≤ k) (hγ : γ ≤ γ') :
    ForestOK₂ φ t₀ β k Z m m₀ K Λ γ := by
  intro lists hl S R Aux n T hb hS hSk
  have := h lists hl S R Aux n T hb hS hSk
  have h2 : γ * k ≤ γ' * k := mul_le_mul_of_nonneg_right hγ hk
  linarith

end ChaosF.Proofs

end
