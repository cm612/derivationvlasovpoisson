module
public import ChaosF.Section4.Proofs.RatioGeometry

@[expose] public section
namespace ChaosF.Proofs
open Set Finset Classical
set_option backward.isDefEq.respectTransparency false

theorem contact_price_positive {N : ℕ} (I : Step N) (E : Env) {pad Cf cf : ℝ}
    (hE : E.Good pad Cf cf) (ht : I.InTime E.T) (hN : 2≤N) (hh : 0<I.h) (back : Bool) (z z' : Phase) :
    0<I.pr E back z z' ∧ 0<I.pu E back z z' ∧ 0≤I.pb E back z z' := by
  obtain ⟨_,hr,_,_,_,_⟩ := ratio_price_min I E hE ht hN back z z'
  have hu : 0<I.pu E back z z' := (div_pos hr hh).trans_le (le_max_right _ _)
  exact ⟨hr,hu,by unfold Step.pb charge; positivity⟩

theorem contact_price_pair_sum_mono {κ : Type*} [DecidableEq κ]
    (S S' : Finset κ) (hsub : S'⊆S) (P : κ→κ→Prop) [∀ i j,Decidable (P i j)]
    (f : κ→κ→ℝ) (hf : ∀ i j,0≤f i j) :
    ∑ i∈S',∑ j∈(S'.erase i).filter (P i),f i j ≤
      ∑ i∈S,∑ j∈(S.erase i).filter (P i),f i j := by
  calc
    _ ≤ ∑ i∈S',∑ j∈(S.erase i).filter (P i),f i j := by
      apply Finset.sum_le_sum
      intro i hi
      exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (erase_subset_erase _ hsub)) (fun j _ _=>hf i j)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun i _ _=>sum_nonneg fun j _=>hf i j)

theorem contact_price_triple_sum_mono {κ : Type*} [DecidableEq κ]
    (S S' : Finset κ) (hsub : S'⊆S) (P Q : κ→κ→Prop) [∀ i j,Decidable (P i j)] [∀ i j,Decidable (Q i j)]
    (f : κ→κ→κ→ℝ) (hf : ∀ i j k,0≤f i j k) :
    ∑ i∈S',∑ j∈(S'.erase i).filter (P i),∑ k∈((S'.erase i).erase j).filter (Q i),f i j k ≤
      ∑ i∈S,∑ j∈(S.erase i).filter (P i),∑ k∈((S.erase i).erase j).filter (Q i),f i j k := by
  calc
    _ ≤ ∑ i∈S',∑ j∈(S'.erase i).filter (P i),∑ k∈((S.erase i).erase j).filter (Q i),f i j k := by
      apply sum_le_sum; intro i hi; apply sum_le_sum; intro j hj
      exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (erase_subset_erase _ (erase_subset_erase _ hsub))) (fun k _ _=>hf i j k)
    _ ≤ _ := contact_price_pair_sum_mono S S' hsub P _ (fun i j=>sum_nonneg fun k _=>hf i j k)

theorem contact_prices_restrict {N : ℕ} (I : Step N) (E : Env) {pad Cf cf : ℝ}
    (hE : E.Good pad Cf cf) (ht : I.InTime E.T) (hN : 2≤N) (hh : 0<I.h)
    (back : Bool) (Z : Config N) (S S' : Finset (Fin N)) (hsub : S'⊆S) (Λ Λ' : ℝ) (hΛ : Λ≤Λ')
    (hprice : I.Prices E back Λ S Z) : I.Prices E back Λ' S' Z := by
  have hPr (i j : Fin N) := contact_price_positive I E hE ht hN hh back (Z i) (Z j)
  have hPair (i j : Fin N) : 0≤I.pb E back (Z i) (Z j)^2/I.pu E back (Z i) (Z j) := div_nonneg (sq_nonneg _) (hPr i j).2.1.le
  have hTriple (i j k : Fin N) : 0≤I.h*I.pb E back (Z i) (Z j)*I.pb E back (Z i) (Z k)/I.pr E back (Z i) (Z j) := by
    exact div_nonneg (mul_nonneg (mul_nonneg hh.le (hPr i j).2.2) (hPr i k).2.2) (hPr i j).1.le
  refine ⟨fun i hi=>hprice.speed i (hsub hi),?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    exact ((by exact_mod_cast Finset.card_le_card (filter_subset_filter (fun j=>I.near E back (Z i) (Z j)) (erase_subset_erase i hsub)) : (_:ℝ)≤_).trans (hprice.degree i (hsub hi))).trans hΛ
  · exact (contact_price_pair_sum_mono S S' hsub (fun i j=>I.near E back (Z i) (Z j)) _ hPair).trans
      (hprice.sum₁.trans (mul_le_mul_of_nonneg_right hΛ hh.le))
  · exact (contact_price_triple_sum_mono S S' hsub (fun i j=>I.near E back (Z i) (Z j)) (fun i k=>I.pr E back (Z i) (Z k)≤I.d) _ hTriple).trans
      (hprice.sum₂.trans (mul_le_mul_of_nonneg_right hΛ (mul_nonneg hh.le (Real.sqrt_nonneg _))))
  · exact fun i hi j hj=>hprice.max₁ i (hsub hi) j (hsub hj)
  · exact fun i hi j hj=>hprice.max₂ i (hsub hi) j (hsub hj)
  · exact fun i hi j hj k hk=>hprice.max₃ i (hsub hi) j (hsub hj) k (hsub hk)

theorem contact_inner_prices_restrict {N : ℕ} (I : Step N) (E : Env) {pad Cf cf : ℝ}
    (hE : E.Good pad Cf cf) (ht : I.InTime E.T) (hN : 2≤N) (hh : 0<I.h)
    (back : Bool) (Z : Config N) (S S' : Finset (Fin N)) (hsub : S'⊆S) (Λ Λ' : ℝ) (hΛ : Λ≤Λ')
    (hprice : I.InnerPrices E back Λ S Z) : I.InnerPrices E back Λ' S' Z := by
  have hPr (i j : Fin N) := contact_price_positive I E hE ht hN hh back (Z i) (Z j)
  have hTriple (i j k : Fin N) : 0≤I.h*I.pb E back (Z i) (Z j)*I.pb E back (Z i) (Z k)/I.pr E back (Z i) (Z j) := by
    exact div_nonneg (mul_nonneg (mul_nonneg hh.le (hPr i j).2.2) (hPr i k).2.2) (hPr i j).1.le
  refine ⟨?_,?_,?_,?_⟩
  · exact (contact_price_triple_sum_mono S S' hsub (fun i j=>I.near E back (Z i) (Z j)) (fun i k=>I.pr E back (Z i) (Z k)≤Step.dFlat N) _ hTriple).trans
      (hprice.sum₂.trans (mul_le_mul_of_nonneg_right hΛ (by unfold Step.dFlat scd powScale; positivity)))
  · exact fun i hi j hj=>hprice.max₂ i (hsub hi) j (hsub hj)
  · exact fun i hi j hj k hk=>hprice.max₃ i (hsub hi) j (hsub hj) k (hsub hk)
  · exact fun i hi j hj=>hprice.omega i (hsub hi) j (hsub hj)
end ChaosF.Proofs
