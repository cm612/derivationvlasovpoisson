module
public import ChaosF.Section5.Proofs.FutureInternalHit

@[expose] public section
namespace ChaosF.Proofs
open Finset Set

theorem future_price_sym {E : Env} {N : ℕ} (I : Step N) (back : Bool) (x y : Phase) :
    I.pr E back x y=I.pr E back y x ∧ I.pu E back x y=I.pu E back y x := by
  have he : I.pr E back x y=I.pr E back y x := by
    unfold Step.pr
    congr 1
    ext v
    constructor <;> rintro ⟨t,ht,hv⟩ <;> exact ⟨t,ht,by simpa only [norm_sub_rev] using hv⟩
  exact ⟨he,by unfold Step.pu; rw [he,norm_sub_rev]⟩

/-- The near-edge graph on the frozen source list is symmetric,
nonnegative, and has degree exactly controlled by Prices. -/
noncomputable def futureNearMask {N : ℕ} (E : Env) (I : Step N) (back : Bool) (Z : Config N)
    (S : Finset (Fin N)) (i j : Fin N) : ℝ := by
  classical
  exact if i∈S ∧ j∈S ∧ i≠j ∧ I.near E back (Z i) (Z j) then 1 else 0

theorem future_near_mask_facts {E : Env} {N : ℕ} (I : Step N) (back : Bool) (Z : Config N)
    (S : Finset (Fin N)) (Λ : ℝ) (hΛ : 0≤Λ) (hP : I.Prices E back Λ S Z) :
    (∀ i j,0≤futureNearMask E I back Z S i j) ∧
    (∀ i j,futureNearMask E I back Z S i j=futureNearMask E I back Z S j i) ∧
    ∀ i,∑ j,futureNearMask E I back Z S i j≤Λ := by
  classical
  let B := fun i j=> if I.near E back (Z i) (Z j) then (1:ℝ) else 0
  have hB (i j : Fin N) : 0≤B i j := by unfold B; split <;> norm_num
  have hBs (i j : Fin N) : B i j=B j i := by unfold B Step.near; rw [(future_price_sym I back (Z i) (Z j)).1]
  have hr (i : Fin N) (hi : i∈S) : ∑ j∈S.erase i,B i j≤Λ := by
    unfold B; rw [← sum_filter]; simpa using hP.degree i hi
  have he (i j : Fin N) : futureNearMask E I back Z S i j=futureMasked S B i j := by
    unfold futureNearMask futureMasked B
    by_cases h : i∈S ∧ j∈S ∧ i≠j
    · simp [h.1,h.2.1,h.2.2]
    · have hn : ¬(i∈S ∧ j∈S ∧ i≠j ∧ I.near E back (Z i) (Z j)) := fun hh=>h ⟨hh.1,hh.2.1,hh.2.2.1⟩
      rw [if_neg hn,if_neg h]
  simp_rw [he]
  exact future_masked_facts S B hB hBs Λ hΛ hr
end ChaosF.Proofs
