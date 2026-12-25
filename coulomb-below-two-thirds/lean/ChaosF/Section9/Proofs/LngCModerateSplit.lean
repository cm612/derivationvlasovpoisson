module

public import ChaosF.Section9.Proofs.LngCModerateRecord
public import ChaosF.Section9.Proofs.LngBMembers

/-! # Earlier contacts with parents or with regular partners -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries VisitTest sc live)
open S9 Set Classical

theorem lngC_mod_split {N : ℕ} (hN : 2 ≤ N) (P : Pm) (hm : 2 ≤ P.m)
    (D : Block N) (hbox : ∀ i, ‖D.γ 0 i‖ ≤ (N : ℝ) ^ 2)
    (htf : D.tf ≤ 2 * sc xT N) (H : Entries N) (hh : IsHistory D H)
    {n : ℕ} {t : ℝ} (hc : Current D H n t) (hk : ((before D H n).card : ℝ) ≤ D.k)
    (D' : ℝ) (Ex : Finset (Fin N)) (Aux : Finset Pos) (L : ℝ → Finset VisitTest)
    (ha : (Aux.card : ℝ) ≤ D.k) (hb : ∀ v ∈ Aux, ‖v‖ ≤ (N : ℝ) ^ P.m)
    (htarget : ∀ i, i ∉ D.O → i ∉ Ex → D' ≤ imp D H t i → ¬ Sec D i ∧ ∃ x, IsLvl N x ∧ x < xD ∧ ∃ τ ∈ L x, ∃ u₂, Hits P D τ u₂ i ∧ ∃ u₁ ∈ Icc 0 D.tf, u₁ < trg D H D' i ∧ u₁ + sc (xT + x - xD) N ≤ u₂ ∧
              (((∃ v ∈ Aux, ‖(D.γ 0 i).2 - v‖ ≤ P.Lv N * sc (xVs x) N) ∨ ∃ l, l ∈ cur D H u₁ ∧ ‖(D.γ 0 i).2 - (D.γ 0 l).2‖ ≤ P.Lv N * sc (xVs x) N) ∨
                ∃ l, l ∉ cur D H u₁ ∧ l ≠ i ∧ ‖(D.bar u₁ i).2 - (D.bar u₁ l).2‖ ≤ P.Lv N * sc (xVp x) N ∧
                  ‖(D.bar u₁ i).1 - (D.bar u₁ l).1‖ ≤ P.Lv N * (if Sec D l then sc (xT + xf) N else sc (xT + xD) N))) :
    ∃ V : Finset Pos, (V.card : ℝ) ≤ 2 * D.k ∧ (∀ v ∈ V, ‖v‖ ≤ (N : ℝ) ^ P.m) ∧
      (live D.O fun i => D' ≤ imp D H t i) ⊆ Ex ∪
        (live D.O fun i => ∃ x, IsLvl N x ∧ (∃ v ∈ V, ‖(D.γ 0 i).2 - v‖ ≤ P.Lv N * sc (xVs x) N) ∧
          ∃ τ ∈ L x, ∃ u, Hits P D τ u i) ∪
        (live D.O fun i => ∃ x, IsLvl N x ∧ ∃ j, j ∉ D.O ∧ i ≠ j ∧ lngC_mod_contact P D x (L x) i j) := by
  let V := (before D H n).image (fun j => (D.γ 0 j).2)
  refine ⟨Aux ∪ V,?_,?_,?_⟩
  · have hv : (V.card : ℝ) ≤ D.k := (Nat.cast_le.mpr Finset.card_image_le).trans hk
    have h := Nat.cast_le (α := ℝ) |>.mpr (Finset.card_union_le Aux V)
    rw [Nat.cast_add] at h
    linarith
  · intro v hv
    rcases Finset.mem_union.mp hv with h | h
    · exact hb _ h
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
    have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    exact (norm_snd_le (D.γ 0 j)).trans ((hbox j).trans (pow_le_pow_right₀ hn hm))
  intro i hi
  obtain ⟨hi₀,hiO,hiD⟩ := Finset.mem_filter.mp hi
  by_cases hex : i ∈ Ex
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ hex)
  obtain ⟨ho,x,hx,_,τ,hτ,v,hv,u,hu,ht,hsep,h⟩ := htarget i hiO hex hiD
  rcases h with h | ⟨j,hj,hne,hw,hr⟩
  · refine Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨hi₀,hiO,x,hx,?_,τ,hτ,v,hv⟩))
    rcases h with ⟨w,hw,hvel⟩ | ⟨j,hj,hvel⟩
    · exact ⟨w,Finset.mem_union_left _ hw,hvel⟩
    have ht' : trg D H D' i ≤ t := by
      refine csInf_le (a := t) ?_ (Or.inr ⟨⟨hc.2.1,hc.2.2.1⟩,hiD⟩)
      refine ⟨0,?_⟩
      rintro r (hr | hr)
      · rw [mem_singleton_iff.mp hr]
        linarith [hc.2.1,hc.2.2.1]
      · exact hr.1.1
    exact ⟨_,Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨j,lngB_cur_subset D H hh hc (ht.trans_le ht') hj,rfl⟩),hvel⟩
  · have hjO : j ∉ D.O := fun h => hj (Finset.mem_union_left _ h)
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr
      ⟨hi₀,hiO,x,hx,j,hjO,hne.symm,ho,τ,hτ,v,hv,u,⟨hu.1,hu.2.trans htf⟩,hsep,hw,hr⟩)

end ChaosF.Proofs
