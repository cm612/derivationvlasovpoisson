module

public import ChaosF.Section9.Proofs.LngCPushTime
public import ChaosF.Section9.Proofs.LngCPushEdges

/-! # A trigger is covered or has a predecessor velocity -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries VisitTest sc)
open S9 Set Classical

theorem lngC_push_trigger {N : ℕ} (hN : 2 ≤ N) {T pad : ℝ} {f : ℝ → Phase → ℝ}
    (P : Pm) (D : Block N) (hD : Physical D T pad f) (H : Entries N) (hh : IsHistory D H)
    {n : ℕ} {t : ℝ} (hc : Current D H n t)
    (E W Ex : Finset (Fin N)) (A Aux : Finset Pos) (L : ℝ → Finset VisitTest)
    (lists : Finset (VisitTest × ℝ)) (hA : A ⊆ Aux) (hW : ∀ j ∈ W, (D.γ 0 j).2 ∈ Aux)
    (hEx : ∀ i, i ∉ D.O → ∀ j ∈ grp D i, j ∈ E ∨ j ∈ W → grp D i ⊆ Ex)
    (hcov : ∀ i j, i ∉ D.O → j ∉ D.O → i ≠ j →
      lngC_push_edge P D L (i, j) → i ∈ W ∨ j ∈ W)
    (hlists : ∀ x, IsLvl N x → ∀ τ ∈ L x, (τ, sc (xVs x) N) ∈ lists)
    (hvel : ∀ x ∈ Icc xe xD, ∀ u ∈ Icc 0 D.tf, ∀ i j,
      ‖(D.bar u i).2 - (D.bar u j).2‖ ≤ P.Lv N * sc (xVp x) N →
      ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ ≤ P.Lv N * sc (xVs x) N)
    (htarget : ∀ i, i ∉ D.O → i ∉ E → sc xD N ≤ imp D H t i →
      ¬ Sec D i ∧ ∃ x, IsLvl N x ∧ x < xD ∧ ∃ τ ∈ L x, ∃ u₂, Hits P D τ u₂ i ∧
        ∃ u₁ ∈ Icc 0 D.tf, u₁ < trg D H (sc xD N) i ∧ u₁ + sc (xT + x - xD) N ≤ u₂ ∧
          (((∃ v ∈ A, ‖(D.γ 0 i).2 - v‖ ≤ P.Lv N * sc (xVs x) N) ∨
            ∃ l, l ∈ cur D H u₁ ∧ ‖(D.γ 0 i).2 - (D.γ 0 l).2‖ ≤ P.Lv N * sc (xVs x) N) ∨
            ∃ l, l ∉ cur D H u₁ ∧ l ≠ i ∧
              ‖(D.bar u₁ i).2 - (D.bar u₁ l).2‖ ≤ P.Lv N * sc (xVp x) N ∧
              ‖(D.bar u₁ i).1 - (D.bar u₁ l).1‖ ≤
                P.Lv N * (if Sec D l then sc (xT + xf) N else sc (xT + xD) N))) :
    ∀ i < H.len, i < n → ByTrigger D H i → grp D (H.rep i) ⊆ Ex ∨
      ∃ j ∈ grp D (H.rep i), ∃ v,
        Qual P D lists j v ∧ (v ∈ Aux ∨ ∃ l ∈ before D H i, v = (D.γ 0 l).2) := by
  intro i hi hi' htr
  obtain ⟨j, hj, hjtr⟩ := htr.2
  obtain ⟨hjO, hjimp, hsub⟩ := lngC_push_time hN D hD H hh hc hi' hj hjtr
  have hrep : H.rep i ∉ D.O := fun h => hh.new i hi (Finset.mem_union_left _ h)
  by_cases hjE : j ∈ E
  · exact Or.inl (hEx _ hrep j hj (Or.inl hjE))
  by_cases hjW : j ∈ W
  · exact Or.inl (hEx _ hrep j hj (Or.inr hjW))
  obtain ⟨hjsec, x, hx, _, τ, hτ, u₂, hhit, u₁, hu, hutrg, _, htarget'⟩ :=
    htarget j hjO hjE hjimp
  have hqual (v : Pos) (hv : ‖(D.γ 0 j).2 - v‖ ≤ P.Lv N * sc (xVs x) N) :
      Qual P D lists j v := ⟨(τ, sc (xVs x) N), hlists x hx τ hτ, ⟨u₂, hhit⟩, hv⟩
  right
  refine ⟨j, hj, ?_⟩
  rcases htarget' with (⟨v, hvA, hv⟩ | ⟨l, hlcur, hv⟩) | ⟨l, hlcur, hlne, hlv, hlp⟩
  · exact ⟨v, hqual v hv, Or.inl (hA hvA)⟩
  · exact ⟨(D.γ 0 l).2, hqual _ hv, Or.inr ⟨l, hsub u₁ hu hutrg hlcur, rfl⟩⟩
  · have hlO : l ∉ D.O := fun h => hlcur (Finset.mem_union_left _ h)
    have hmeet : Meets D (P.Lv N * sc (xT + (if Sec D l then xf else xD)) N)
        (P.Lv N * sc (xVp x) N) j l := by
      refine ⟨u₁, ⟨hu.1, hu.2.trans hD.range.2⟩, ?_, hlv⟩
      by_cases hs : Sec D l <;> simpa only [hs, ite_true, ite_false] using hlp
    have hedge : lngC_push_edge P D L (j, l) := ⟨hjsec, x, hx, ⟨τ, hτ, u₂, hhit⟩, hmeet⟩
    have hlW := (hcov j l hjO hlO hlne.symm hedge).resolve_left hjW
    have hvel' := hvel x hx.1 u₁ hu j l hlv
    exact ⟨(D.γ 0 l).2, hqual _ hvel', Or.inl (hW l hlW)⟩

end ChaosF.Proofs
