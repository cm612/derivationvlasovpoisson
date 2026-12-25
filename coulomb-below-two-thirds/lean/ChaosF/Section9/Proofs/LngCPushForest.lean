module

public import ChaosF.Section9.Proofs.LngCPushForestCost
public import ChaosF.Section9.Proofs.LngCPushUnion

/-! # The combined forest list at all dyadic levels -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block VisitTest sc)
open S9 Set Classical

theorem lngC_push_forest {N : ℕ} (hN : 2 ≤ N) (P : Pm) (D : Block N)
    (hβ : BetaRange D.β) (hk : 0 ≤ D.k) (hk' : D.k ≤ P.CR * likelihoodScale N)
    (hCR : P.CR ≤ (N : ℝ) ^ P.κ) (hκ : 0 < P.κ ∧ P.κ ≤ 1 / 1000000)
    (hm : 2 ≤ P.m) (S : Finset ℝ) (hs : (S.card : ℝ) ≤ (N : ℝ) ^ P.κ)
    (hS : ∀ x, x ∈ S ↔ IsLvl N x) (L : ℝ → Finset VisitTest)
    (hL : ∀ x, IsLvl N x → FinalList P D (sc xD N) x (L x)) :
    ∃ lists, ForestLists P D lists ∧ ∀ x, IsLvl N x → ∀ τ ∈ L x, (τ, sc (xVs x) N) ∈ lists := by
  let pair := fun (x : ℝ) (τ : VisitTest) => (τ, sc (xVs x) N)
  let F := fun x => (L x).image (pair x)
  have hinj (x : ℝ) : Function.Injective (pair x) := fun _ _ h => congrArg Prod.fst h
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hp : (0 : ℝ) < N := zero_lt_one.trans_le hN₁
  have hA (x : ℝ) (hx : x ∈ S) := hL x ((hS x).mp hx)
  refine ⟨S.biUnion F, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro e he
    obtain ⟨x, hx, he⟩ := Finset.mem_biUnion.mp he
    obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.mp he
    have hlevel := (level_exponents_proof x ((hS x).mp hx).1).2.2.2
    have hm' : (2 : ℝ) ≤ P.m := by exact_mod_cast hm
    refine ⟨(hA x hx).ok τ hτ |>.1, ?_, ?_⟩
    · apply Real.rpow_le_rpow_of_exponent_le hN₁
      have hlow := hlevel.2.1
      norm_num [S3.eW, eta] at hlow
      linarith
    · exact Real.rpow_le_one_of_one_le_of_nonpos hN₁ hlevel.1.le
  · have hcard : ((S.biUnion F).card : ℝ) ≤ ∑ x ∈ S, ((F x).card : ℝ) := by
      exact_mod_cast (Finset.card_biUnion_le (s := S) (t := F))
    refine hcard.trans (lngC_push_sum hN P.κ D.k hk S hs _ fun x hx => ?_)
    rw [show (F x).card = (L x).card from Finset.card_image_of_injective _ (hinj x)]
    have hd : sc xD N ≠ 0 := (Real.rpow_pos_of_pos hp _).ne'
    simpa only [div_self hd, mul_one] using (hA x hx).card
  · let W := fun e : VisitTest × ℝ => cost e.1 * e.2 ^ 3
    have hW (x : ℝ) (hx : x ∈ S) (e : VisitTest × ℝ) (he : e ∈ F x) : 0 ≤ W e := by
      obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.mp he
      exact mul_nonneg (lngC_push_nonneg hN ((hA x hx).ok τ hτ).1).2
        (pow_nonneg (Real.rpow_nonneg hp.le _) _)
    change (N : ℝ) * (∑ e ∈ S.biUnion F, W e) ≤ _
    refine (mul_le_mul_of_nonneg_left (lngC_push_union S F W hW) hp.le).trans ?_
    rw [Finset.mul_sum]
    refine (lngC_push_sum hN P.κ 1 zero_le_one S hs _ (fun x hx => ?_)).trans_eq (mul_one _)
    rw [mul_one, show (∑ e ∈ F x, W e) = ∑ τ ∈ L x, W (pair x τ) from
      Finset.sum_image (fun _ _ _ _ h => hinj x h)]
    dsimp only [W, pair]
    rw [← Finset.sum_mul, ← mul_assoc]
    exact lngC_push_forest_cost hN P D hβ hk hk' hCR hκ x ((hS x).mp hx).1 (L x) (hA x hx)
  · intro x hx τ hτ
    exact Finset.mem_biUnion.mpr ⟨x, (hS x).mpr hx, Finset.mem_image.mpr ⟨τ, hτ, rfl⟩⟩

end ChaosF.Proofs
