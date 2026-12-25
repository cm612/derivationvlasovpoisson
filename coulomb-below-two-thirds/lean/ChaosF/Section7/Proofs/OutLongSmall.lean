module

public import ChaosF.Section7.OuterDefs
public import ChaosF.Section4.Proofs.ContactListRestrict

/-! # Monotonicity of the tests and bounds used on longer steps -/

@[expose] public section

namespace ChaosF.Proofs

open Set S7

/-- The small-pair tests pass to any subset with a larger test constant. -/
theorem out_long_small_mono {N : ℕ} (E : Env) (I : Step N) (b : Bool) (Z : Config N)
    (S S' : Finset (Fin N)) (Λ Λ' : ℝ) (hs : S' ⊆ S) (hΛ : Λ ≤ Λ') (hh : 0 ≤ I.h)
    (h : SmallTests E I b Λ S Z) : SmallTests E I b Λ' S' Z := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    refine le_trans ?_ ((h.ball x).trans hΛ)
    exact_mod_cast Finset.card_le_card (fun i hi => by
      obtain ⟨hiS, hix, j, hjS, hji, hsmall⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨hs hiS, hix, j, hs hjS, hji, hsmall⟩)
  · exact fun i hi j hj => h.slow i (hs hi) j (hs hj)
  · intro i hi j hj hij hp k hk
    exact h.third i (hs hi) j (hs hj) hij hp k (hs hk)
  · intro i hi y hy u hu
    refine le_trans ?_ ((h.degree i (hs hi) y hy u hu).trans (mul_le_mul_of_nonneg_right hΛ (by positivity)))
    exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset_erase _ hs))

/-- Enlarge the error and the budget of a contact list with the same labels. -/
theorem out_long_contact_mono {N : ℕ} (I : Step N) (E : Env) (Z : ℝ → Config N)
    (S : Finset (Fin N)) (m : ℕ) {δ δ' Λ Λ' : ℝ} (hδ : δ ≤ δ') (hΛ : Λ ≤ Λ')
    (hP : 0 ≤ I.P) (hh : 0 ≤ I.h) (hd : 0 < I.d)
    (h : I.IsContactList E Z δ Λ m S) : I.IsContactList E Z δ' Λ' m S := by
  have hb := mul_le_mul_of_nonneg_right hΛ hP
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have h' := contact_list_restrict I E Z δ Λ Λ' hΛ m S S subset_rfl h h.list.closed
    (h.list.missing.trans hb) hq hh hd (h.omitted.trans hb)
  exact { h' with error := fun i hi u hu back => (h'.error i hi u hu back).trans hδ }

/-- The inherited set remains valid with a weaker decay exponent and a
larger allowance coefficient. -/
theorem out_long_inherited_mono {N : ℕ} (hN : 2 ≤ N) (E : Env) (Z : ℝ → Config N)
    (I : Step N) (U : Finset (Fin N)) {c c' Λ Λ' : ℝ} (hc : c' ≤ c) (hΛ : Λ ≤ Λ')
    (hP : 0 ≤ I.P) (hd : 0 ≤ I.d)
    (h : Inherited E Z I U c Λ) : Inherited E Z I U c' Λ' := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hε : (N : ℝ) ^ (-c) * I.d ≤ (N : ℝ) ^ (-c') * I.d :=
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hn (neg_le_neg hc)) hd
  refine ⟨h.sub, h.card.trans (mul_le_mul_of_nonneg_right hΛ hP), ?_, h.apart⟩
  intro i hi u hu back
  obtain ⟨href, hfree⟩ := h.error i hi u hu back
  exact ⟨href.trans hε, hfree.trans hε⟩

end ChaosF.Proofs
