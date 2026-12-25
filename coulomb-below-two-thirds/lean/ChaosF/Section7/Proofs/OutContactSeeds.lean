module

public import ChaosF.Section7.Proofs.OutContactTests
public import ChaosF.Section7.Proofs.OutContactSegment
public import ChaosF.Section4.Proofs.ContactTouched

/-! # Contacts with discarded labels are covered by the group segments -/

@[expose] public section
namespace ChaosF.Proofs
open Set Finset S7 Classical

theorem out_contact_seeds {N : ℕ} (hN : 16 ≤ N) (I : Step N) (E : Env)
    (Z : ℝ → Config N) (U : Finset (Fin N)) (c R Λ : ℝ) (l : ℕ)
    (ht : I.InTime E.T) (hh : 0<I.h) (hh1 : I.h≤1) (hd : 0<I.d)
    (hR : 50 ≤ R) (hRd : R*I.d ≤ I.h) (hsc : (N:ℝ)*I.h*(R*I.d)^2 ≤ 1)
    (hΛ : 1 ≤ Λ) (hp : likelihoodScale N ≤ I.P) (hc : 0<c)
    (hi : Inherited E Z I U c Λ) (hdata : out_ContactData (Z I.a) I.h I.d R Λ l)
    (𝒮 : Finset Seg) (hcost : ∑ σ ∈ 𝒮, (1+‖σ.v‖) ≤ Λ*I.P)
    (hcov : ∀ j ∈ I.J \ U, ∀ u ∈ Icc I.a I.b, ∃ σ ∈ 𝒮, σ.Near (R*I.d) u (Z u j).1) :
    ((contactSeeds I Z).card:ℝ) ≤ 6*Λ^2*I.P := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hR0 : 0 < R := by linarith
  have hΛ0 := zero_le_one.trans hΛ
  have hP := (show 0 ≤ likelihoodScale N by unfold likelihoodScale; positivity).trans hp
  obtain ⟨D,hD,hT⟩ := hdata.wide
  let z := Z I.a
  let V (σ : Seg) := Dᶜ.filter fun i => ‖(z i).2‖ ≤ logScale N^2 ∧
    ∃ u ∈ Set.Icc 0 I.h, ‖((σ.x+(I.a-σ.lo)•σ.v)+u•σ.v)-((z i).1+u•(z i).2)‖ ≤ 3*(R*I.d)
  have hV (σ : Seg) : ((V σ).card:ℝ) ≤ 4*Λ*(1+‖σ.v‖) := by
    have hT' : out_ContactTube z I.h (R*I.d) (Λ*logScale N^0) D := by
      rw [pow_zero,mul_one]
      exact hT
    refine (out_contact_segment I.h (R*I.d) hN hh hh1 (by positivity) (hRd.trans hh1)
      z D Λ 0 hΛ hdata.box hT' (σ.x+(I.a-σ.lo)•σ.v) σ.v).trans ?_
    rw [pow_zero,mul_one]
    exact (mul_le_mul_of_nonneg_left (show 1+(N:ℝ)*I.h*(R*I.d)^2 ≤ 2 by linarith)
      (by positivity)).trans_eq (by ring)
  have hsub : contactSeeds I Z ⊆ (regularFast z ∪ D) ∪ 𝒮.biUnion V := by
    intro i hseed
    by_cases hi' : i ∈ regularFast z ∪ D
    · exact mem_union_left _ hi'
    obtain ⟨_,hiJ,j,hj,hij⟩ := mem_filter.mp hseed
    have hhit : ∃ u ∈ Set.Icc I.a I.b, ‖(Z u i).1-(Z u j).1‖ ≤ I.d := by
      rcases hij.2 with h | ⟨u,hu,h⟩
      · exact h
      · exact ⟨u,hu,by rwa [norm_sub_rev]⟩
    obtain ⟨u,hu,hij'⟩ := hhit
    have hjU : j ∈ I.J \ U := mem_sdiff.mpr ⟨hj,fun h => (hi.apart i hiJ j h u hu).not_ge hij'⟩
    obtain ⟨σ,hσ,_,hs⟩ := hcov j hjU u hu
    have hslow : ‖(z i).2‖ ≤ logScale N^2 :=
      le_of_not_gt fun h => hi' (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩))
    refine mem_union_right _ (mem_biUnion.mpr ⟨σ,hσ,mem_filter.mpr
      ⟨mem_compl.mpr (fun h => hi' (mem_union_right _ h)),hslow,u-I.a,
        ⟨sub_nonneg.mpr hu.1,by linarith [ht.length,hu.2]⟩,?_⟩⟩)
    rw [show (σ.x+(I.a-σ.lo)•σ.v)+(u-I.a)•σ.v=σ.x+(u-σ.lo)•σ.v by module]
    have herr : ‖(Z u i).1-((z i).1+(u-I.a)•(z i).2)‖ ≤ I.d :=
      (hi.error i hiJ u hu false).2.trans (mul_le_of_le_one_left hd.le
        (Real.rpow_le_one_of_one_le_of_nonpos hn (by linarith)))
    rw [norm_sub_rev] at hs hij'
    refine (norm_sub_le_norm_sub_add_norm_sub _ (Z u j).1 _).trans
      ((add_le_add hs ((norm_sub_le_norm_sub_add_norm_sub _ (Z u i).1 _).trans
        (add_le_add hij' herr))).trans ?_)
    nlinarith
  have hFast : ((regularFast z).card:ℝ) ≤ Λ*likelihoodScale N := by
    calc
      _ = ∑ _i ∈ regularFast z, (1:ℝ) := by simp
      _ ≤ _ := (sum_le_sum fun i _ => le_add_of_nonneg_right (norm_nonneg (z i).2)).trans hdata.fast
  have hU : (((regularFast z ∪ D) ∪ 𝒮.biUnion V).card:ℝ) ≤
      (regularFast z).card + (D.card:ℝ) + ∑ σ ∈ 𝒮, ((V σ).card:ℝ) := by
    exact_mod_cast (Finset.card_union_le _ _).trans (Nat.add_le_add (Finset.card_union_le _ _) card_biUnion_le)
  have hv : ∑ σ ∈ 𝒮, ((V σ).card:ℝ) ≤ 4*Λ*(Λ*I.P) := by
    refine (sum_le_sum (fun σ _ => hV σ)).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left hcost (by positivity)
  refine (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (hU.trans ?_)
  have h₁ := mul_le_mul_of_nonneg_left hp hΛ0
  have h₂ := mul_le_mul_of_nonneg_right (show Λ ≤ Λ^2 by nlinarith) hP
  linarith only [hFast,hD,h₁,h₂,hv]

end ChaosF.Proofs
