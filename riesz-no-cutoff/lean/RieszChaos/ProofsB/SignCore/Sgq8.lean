module

public import RieszChaos.ProofsB.SignCore.SgqDefs

/-! # SGQ Q8. The hull weights satisfy the three properties of `SgqWeight`. -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set

variable {ι κ P : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

open scoped Classical in
/-- The term of the sum defining `sgqHull`, for the covers of `E`. -/
noncomputable def sgq8T (w : Finset ι → ℝ) (E : Finset ι) (𝓕 : Finset (Finset ι)) : ℝ :=
  if SgqConn 𝓕 ∧ E ⊆ 𝓕.sup id then ∏ F ∈ 𝓕, w F else 0

theorem sgq8_hull_small {w : Finset ι → ℝ} {E : Finset ι} (hE : E.card ≤ 1) :
    sgqHull w E = 1 := by
  unfold sgqHull; rw [if_pos hE]

theorem sgq8_hull_big {w : Finset ι → ℝ} {E : Finset ι} (hE : 2 ≤ E.card) :
    sgqHull w E = ∑ 𝓕 : Finset (Finset ι), sgq8T w E 𝓕 := by
  unfold sgqHull sgq8T
  rw [if_neg (by omega)]

theorem sgq8T_nonneg {w : Finset ι → ℝ} (h0 : ∀ F, 0 ≤ w F) (E : Finset ι)
    (𝓕 : Finset (Finset ι)) : 0 ≤ sgq8T w E 𝓕 := by
  unfold sgq8T
  split_ifs
  · exact Finset.prod_nonneg fun F _ => h0 F
  · exact le_refl _

theorem sgq8T_le_one {w : Finset ι → ℝ} (h0 : ∀ F, 0 ≤ w F) (h1 : ∀ F, w F ≤ 1)
    (E : Finset ι) (𝓕 : Finset (Finset ι)) : sgq8T w E 𝓕 ≤ 1 := by
  unfold sgq8T
  split_ifs
  · exact Finset.prod_le_one₀ (fun F _ => h0 F) (fun F _ => h1 F)
  · exact zero_le_one

theorem sgq8_hull_nonneg {w : Finset ι → ℝ} (h0 : ∀ F, 0 ≤ w F) (E : Finset ι) :
    0 ≤ sgqHull w E := by
  by_cases hE : E.card ≤ 1
  · rw [sgq8_hull_small hE]; exact zero_le_one
  · rw [sgq8_hull_big (E := E) (by omega)]
    exact Finset.sum_nonneg fun 𝓕 _ => sgq8T_nonneg h0 E 𝓕

theorem sgq8_hull_one (w : Finset ι → ℝ) (e : ι) : sgqHull w {e} = 1 :=
  sgq8_hull_small (by simp)

theorem sgq8_sum_le {t : Finset (Finset ι) → ℝ} (h : ∀ 𝓕, t 𝓕 ≤ 1) :
    ∑ 𝓕, t 𝓕 ≤ (Fintype.card (Finset (Finset ι)) : ℝ) := by
  have := Finset.sum_le_card_nsmul Finset.univ t 1 (fun 𝓕 _ => h 𝓕)
  simpa [Finset.card_univ] using this

theorem sgq8_mem_sup {s t : Finset (Finset ι)} (h : s ⊆ t) {a : ι} (ha : a ∈ s.sup id) :
    a ∈ t.sup id :=
  Finset.mem_of_subset (Finset.sup_mono h) ha

/-- Union of two connected families sharing a covered block is connected. -/
theorem sgq8_aux {𝓕₁ 𝓕 𝓖 : Finset (Finset ι)} (h₁ : SgqConn 𝓕₁) (h𝓕₁ : 𝓕₁ ⊆ 𝓕)
    (hG : 𝓖 ⊆ 𝓕) (hA : (𝓖 ∩ 𝓕₁).Nonempty ∧ 𝓖 ∩ 𝓕₁ ≠ 𝓕₁) :
    ((𝓖.sup id) ∩ ((𝓕 \ 𝓖).sup id)).Nonempty := by
  obtain ⟨x, hx⟩ := h₁ (𝓖 ∩ 𝓕₁) Finset.inter_subset_right hA.1 hA.2
  refine ⟨x, Finset.mem_inter.2 ⟨?_, ?_⟩⟩
  · exact sgq8_mem_sup ( Finset.inter_subset_left)
      (Finset.mem_inter.1 hx).1
  · have hsub : 𝓕₁ \ (𝓖 ∩ 𝓕₁) ⊆ 𝓕 \ 𝓖 := by
      intro F hF
      rw [Finset.mem_sdiff] at hF ⊢
      exact ⟨h𝓕₁ hF.1, fun h => hF.2 (Finset.mem_inter.2 ⟨h, hF.1⟩)⟩
    exact sgq8_mem_sup ( hsub) (Finset.mem_inter.1 hx).2

theorem sgq8_conn_union {𝓕₁ 𝓕₂ : Finset (Finset ι)} (h₁ : SgqConn 𝓕₁) (h₂ : SgqConn 𝓕₂)
    {e : ι} (he₁ : e ∈ 𝓕₁.sup id) (he₂ : e ∈ 𝓕₂.sup id) : SgqConn (𝓕₁ ∪ 𝓕₂) := by
  intro 𝓖 hG hne hne'
  have hL : 𝓕₁ ⊆ 𝓕₁ ∪ 𝓕₂ := Finset.subset_union_left
  have hR : 𝓕₂ ⊆ 𝓕₁ ∪ 𝓕₂ := Finset.subset_union_right
  by_cases hA : (𝓖 ∩ 𝓕₁).Nonempty ∧ 𝓖 ∩ 𝓕₁ ≠ 𝓕₁
  · exact sgq8_aux h₁ hL hG hA
  by_cases hB : (𝓖 ∩ 𝓕₂).Nonempty ∧ 𝓖 ∩ 𝓕₂ ≠ 𝓕₂
  · exact sgq8_aux h₂ hR hG hB
  have key1 : (∀ F ∈ 𝓕₁, F ∈ 𝓖) ∨ (∀ F ∈ 𝓕₁, F ∉ 𝓖) := by
    by_contra hc
    apply hA
    obtain ⟨F, hF, hFG⟩ : ∃ F ∈ 𝓕₁, F ∉ 𝓖 := by
      by_contra h'
      exact hc (Or.inl fun F hF => by_contra fun hn => h' ⟨F, hF, hn⟩)
    obtain ⟨F', hF', hF'G⟩ : ∃ F ∈ 𝓕₁, F ∈ 𝓖 := by
      by_contra h'
      exact hc (Or.inr fun F hF hm => h' ⟨F, hF, hm⟩)
    exact ⟨⟨F', Finset.mem_inter.2 ⟨hF'G, hF'⟩⟩,
      fun h => hFG (Finset.mem_inter.1 (by rw [h]; exact hF)).1⟩
  have key2 : (∀ F ∈ 𝓕₂, F ∈ 𝓖) ∨ (∀ F ∈ 𝓕₂, F ∉ 𝓖) := by
    by_contra hc
    apply hB
    obtain ⟨F, hF, hFG⟩ : ∃ F ∈ 𝓕₂, F ∉ 𝓖 := by
      by_contra h'
      exact hc (Or.inl fun F hF => by_contra fun hn => h' ⟨F, hF, hn⟩)
    obtain ⟨F', hF', hF'G⟩ : ∃ F ∈ 𝓕₂, F ∈ 𝓖 := by
      by_contra h'
      exact hc (Or.inr fun F hF hm => h' ⟨F, hF, hm⟩)
    exact ⟨⟨F', Finset.mem_inter.2 ⟨hF'G, hF'⟩⟩,
      fun h => hFG (Finset.mem_inter.1 (by rw [h]; exact hF)).1⟩
  rcases key1 with S1 | D1 <;> rcases key2 with S2 | D2
  · exfalso
    apply hne'
    apply Finset.Subset.antisymm hG
    intro F hF
    rcases Finset.mem_union.1 hF with h | h
    · exact S1 F h
    · exact S2 F h
  · have hsub1 : 𝓕₁ ⊆ 𝓖 := fun F hF => S1 F hF
    have hsub2 : 𝓕₂ ⊆ (𝓕₁ ∪ 𝓕₂) \ 𝓖 := fun F hF => Finset.mem_sdiff.2 ⟨hR hF, D2 F hF⟩
    exact ⟨e, Finset.mem_inter.2 ⟨sgq8_mem_sup ( hsub1) he₁,
      sgq8_mem_sup ( hsub2) he₂⟩⟩
  · have hsub2 : 𝓕₂ ⊆ 𝓖 := fun F hF => S2 F hF
    have hsub1 : 𝓕₁ ⊆ (𝓕₁ ∪ 𝓕₂) \ 𝓖 := fun F hF => Finset.mem_sdiff.2 ⟨hL hF, D1 F hF⟩
    exact ⟨e, Finset.mem_inter.2 ⟨sgq8_mem_sup ( hsub2) he₂,
      sgq8_mem_sup ( hsub1) he₁⟩⟩
  · obtain ⟨G, hGm⟩ := hne
    have hGU : G ∈ 𝓕₁ ∪ 𝓕₂ := hG hGm
    rcases Finset.mem_union.1 hGU with h | h
    · exact absurd hGm (D1 G h)
    · exact absurd hGm (D2 G h)

/-- Product of cover weights is at most the weight of the union. -/
theorem sgq8_prod_le {w : Finset ι → ℝ} (h0 : ∀ F, 0 ≤ w F) (h1 : ∀ F, w F ≤ 1)
    (𝓕₁ 𝓕₂ : Finset (Finset ι)) :
    (∏ F ∈ 𝓕₁, w F) * (∏ F ∈ 𝓕₂, w F) ≤ ∏ F ∈ 𝓕₁ ∪ 𝓕₂, w F := by
  rw [← Finset.prod_union_inter]
  have hi : ∏ F ∈ 𝓕₁ ∩ 𝓕₂, w F ≤ 1 := Finset.prod_le_one₀ (fun F _ => h0 F) (fun F _ => h1 F)
  have hu : 0 ≤ ∏ F ∈ 𝓕₁ ∪ 𝓕₂, w F := Finset.prod_nonneg fun F _ => h0 F
  exact mul_le_of_le_one_right hu hi

theorem sgq8_mono {w : Finset ι → ℝ} (h0 : ∀ F, 0 ≤ w F) (h1 : ∀ F, w F ≤ 1)
    {E₁ E₂ : Finset ι} (hne : E₁.Nonempty) (hsub : E₁ ⊆ E₂) :
    sgqHull w E₂ ≤ ((Fintype.card (Finset (Finset ι)) : ℝ) + 1) ^ 2 * sgqHull w E₁ := by
  have hN : (0 : ℝ) ≤ Fintype.card (Finset (Finset ι)) := Nat.cast_nonneg _
  have hC : (1 : ℝ) ≤ ((Fintype.card (Finset (Finset ι)) : ℝ) + 1) ^ 2 := by nlinarith
  have hcard : E₁.card ≤ E₂.card := Finset.card_le_card hsub
  have hpos : 1 ≤ E₁.card := Finset.card_pos.2 hne
  by_cases hc1 : E₁.card ≤ 1
  · rw [sgq8_hull_small hc1, mul_one]
    by_cases hc2 : E₂.card ≤ 1
    · rw [sgq8_hull_small hc2]; exact hC
    · rw [sgq8_hull_big (E := E₂) (by omega)]
      exact (sgq8_sum_le (t := fun 𝓕 => sgq8T w E₂ 𝓕) (fun 𝓕 => sgq8T_le_one h0 h1 E₂ 𝓕)).trans
        (by nlinarith)
  · have hc2 : ¬ E₂.card ≤ 1 := by omega
    rw [sgq8_hull_big (E := E₂) (by omega), sgq8_hull_big (E := E₁) (by omega)]
    have hle : ∑ 𝓕, sgq8T w E₂ 𝓕 ≤ ∑ 𝓕, sgq8T w E₁ 𝓕 := by
      refine Finset.sum_le_sum fun 𝓕 _ => ?_
      unfold sgq8T
      split_ifs with h2 h1'
      · exact le_refl _
      · exact absurd ⟨h2.1, hsub.trans h2.2⟩ h1'
      · exact Finset.prod_nonneg fun F _ => h0 F
      · exact le_refl _
    have hnn : 0 ≤ ∑ 𝓕, sgq8T w E₁ 𝓕 := Finset.sum_nonneg fun 𝓕 _ => sgq8T_nonneg h0 E₁ 𝓕
    nlinarith

theorem sgq8_mul {w : Finset ι → ℝ} (h0 : ∀ F, 0 ≤ w F) (h1 : ∀ F, w F ≤ 1)
    {E₁ E₂ : Finset ι} (he : (E₁ ∩ E₂).Nonempty) :
    sgqHull w E₁ * sgqHull w E₂ ≤
      ((Fintype.card (Finset (Finset ι)) : ℝ) + 1) ^ 2 * sgqHull w (E₁ ∪ E₂) := by
  obtain ⟨e, he'⟩ := he
  have heE₁ : e ∈ E₁ := (Finset.mem_inter.1 he').1
  have heE₂ : e ∈ E₂ := (Finset.mem_inter.1 he').2
  have hN : (0 : ℝ) ≤ Fintype.card (Finset (Finset ι)) := Nat.cast_nonneg _
  have hC : (1 : ℝ) ≤ ((Fintype.card (Finset (Finset ι)) : ℝ) + 1) ^ 2 := by nlinarith
  by_cases hc1 : E₁.card ≤ 1
  · have hsub : E₁ ⊆ E₂ := fun a ha => by
      rw [Finset.card_le_one.1 hc1 a ha e heE₁]; exact heE₂
    rw [sgq8_hull_small hc1, one_mul, Finset.union_eq_right.2 hsub]
    nlinarith [sgq8_hull_nonneg h0 E₂]
  by_cases hc2 : E₂.card ≤ 1
  · have hsub : E₂ ⊆ E₁ := fun a ha => by
      rw [Finset.card_le_one.1 hc2 a ha e heE₂]; exact heE₁
    rw [sgq8_hull_small hc2, mul_one, Finset.union_eq_left.2 hsub]
    nlinarith [sgq8_hull_nonneg h0 E₁]
  have hU2 : 2 ≤ (E₁ ∪ E₂).card := by
    have := Finset.card_le_card (Finset.subset_union_left : E₁ ⊆ E₁ ∪ E₂)
    omega
  rw [sgq8_hull_big (E := E₁) (by omega), sgq8_hull_big (E := E₂) (by omega),
    sgq8_hull_big (E := E₁ ∪ E₂) hU2]
  set S := ∑ 𝓕 : Finset (Finset ι), sgq8T w (E₁ ∪ E₂) 𝓕 with hSdef
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun 𝓕 _ => sgq8T_nonneg h0 _ 𝓕
  have hpair : ∀ 𝓕₁ 𝓕₂ : Finset (Finset ι),
      sgq8T w E₁ 𝓕₁ * sgq8T w E₂ 𝓕₂ ≤ S := by
    intro 𝓕₁ 𝓕₂
    have hgle : sgq8T w (E₁ ∪ E₂) (𝓕₁ ∪ 𝓕₂) ≤ S :=
      Finset.single_le_sum (f := fun 𝓕 => sgq8T w (E₁ ∪ E₂) 𝓕)
        (fun 𝓕 _ => sgq8T_nonneg h0 _ 𝓕) (Finset.mem_univ _)
    refine le_trans ?_ hgle
    by_cases c1 : SgqConn 𝓕₁ ∧ E₁ ⊆ 𝓕₁.sup id
    · by_cases c2 : SgqConn 𝓕₂ ∧ E₂ ⊆ 𝓕₂.sup id
      · have hconn := sgq8_conn_union c1.1 c2.1 (c1.2 heE₁) (c2.2 heE₂)
        have hcov : E₁ ∪ E₂ ⊆ (𝓕₁ ∪ 𝓕₂).sup id := by
          intro a ha
          rcases Finset.mem_union.1 ha with ha | ha
          · exact sgq8_mem_sup ( (Finset.subset_union_left : 𝓕₁ ⊆ 𝓕₁ ∪ 𝓕₂)) (c1.2 ha)
          · exact sgq8_mem_sup ( (Finset.subset_union_right : 𝓕₂ ⊆ 𝓕₁ ∪ 𝓕₂)) (c2.2 ha)
        have hc : SgqConn (𝓕₁ ∪ 𝓕₂) ∧ E₁ ∪ E₂ ⊆ (𝓕₁ ∪ 𝓕₂).sup id := ⟨hconn, hcov⟩
        unfold sgq8T
        rw [if_pos c1, if_pos c2, if_pos hc]
        exact sgq8_prod_le h0 h1 𝓕₁ 𝓕₂
      · unfold sgq8T
        rw [if_neg c2, mul_zero]
        split_ifs
        · exact Finset.prod_nonneg fun F _ => h0 F
        · exact le_refl _
    · unfold sgq8T
      rw [if_neg c1, zero_mul]
      split_ifs
      · exact Finset.prod_nonneg fun F _ => h0 F
      · exact le_refl _
  rw [Finset.sum_mul_sum]
  have h2 : ∑ 𝓕₁ : Finset (Finset ι), ∑ 𝓕₂ : Finset (Finset ι), sgq8T w E₁ 𝓕₁ * sgq8T w E₂ 𝓕₂
      ≤ ∑ 𝓕₁ : Finset (Finset ι), ∑ 𝓕₂ : Finset (Finset ι), S :=
    Finset.sum_le_sum fun 𝓕₁ _ => Finset.sum_le_sum fun 𝓕₂ _ => hpair 𝓕₁ 𝓕₂
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h2
  nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * (Fintype.card (Finset (Finset ι)) : ℝ) + 1) hS0]

/-- Q8. The generated weights have the three properties. -/
theorem sgq_hull {U : P → Set (ι × κ → ℝ)} (hU : ∀ p, IsOpen (U p))
    {w₀ : P → Finset ι → (ι × κ → ℝ) → ℝ}
    (h₀ : ∀ p E x, 0 ≤ w₀ p E x) (h₁ : ∀ p, ∀ x ∈ U p, ∀ E, w₀ p E x ≤ 1) :
    SgqWeight U (fun p E x => sgqHull (fun F => w₀ p F x) E) := by
  refine ⟨hU, fun p E x => sgq8_hull_nonneg (fun F => h₀ p F x) E, ?_,
    ⟨((Fintype.card (Finset (Finset ι)) : ℝ) + 1) ^ 2, by positivity, ?_⟩,
    ⟨((Fintype.card (Finset (Finset ι)) : ℝ) + 1) ^ 2, by positivity, ?_⟩⟩
  · intro p e x _
    exact sgq8_hull_one _ e
  · intro p x hx E₁ E₂ he
    exact sgq8_mul (fun F => h₀ p F x) (fun F => h₁ p x hx F) he
  · intro p x hx E₁ E₂ hne hsub
    exact sgq8_mono (fun F => h₀ p F x) (fun F => h₁ p x hx F) hne hsub

end RieszChaos.ProofsB
