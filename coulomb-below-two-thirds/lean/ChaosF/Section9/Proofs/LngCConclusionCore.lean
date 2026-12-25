module

public import ChaosF.Section9.Proofs.LngCConclusionBuild
public import ChaosF.Section9.Proofs.LngCConclusionMarks

/-! # The forest estimate rules out a prefix with half the entry budget -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries VisitTest)
open S9 Classical

theorem lngC_conc_core {N : ℕ} (P : Pm) (D : Block N) (H : Entries N)
    (hH : IsHistory D H) (hO : Closed D D.O) (hsize : ∀ i, i ∉ D.O → (grp D i).card ≤ P.m₀)
    (hf : ForestOK P D) (hinit : (D.O.card : ℝ) ≤ P.γ / 4 * D.k)
    {Cs : ℝ} {n : ℕ} {t : ℝ} (hp : Prefix D H Cs n t)
    (hmark : (P.m₀ : ℝ) * ((Finset.univ.filter fun j => Marked D H n t j ∧ j ∉ D.O).card : ℝ) ≤
      P.γ / 4 * D.k)
    (henc : ((enteredBy D H (ByEncounter D H) n).card : ℝ) ≤ P.γ / 4 * D.k)
    (hpush : ∃ (Ex : Finset (Fin N)) (Aux : Finset Pos) (lists : Finset (VisitTest × ℝ)),
      (Ex.card : ℝ) ≤ P.γ / 8 * D.k ∧ (Aux.card : ℝ) ≤ P.γ / 8 * D.k ∧
      (∀ v ∈ Aux, ‖v‖ ≤ (N : ℝ) ^ P.m) ∧ ForestLists P D lists ∧
      ∀ i < H.len, i < n → ByTrigger D H i → grp D (H.rep i) ⊆ Ex ∨
        ∃ j ∈ grp D (H.rep i), ∃ v, Qual P D lists j v ∧
          (v ∈ Aux ∨ ∃ l ∈ before D H i, v = (D.γ 0 l).2)) :
    ((before D H n).card : ℝ) < D.k / 2 := by
  by_contra! hlarge
  obtain ⟨Ex, Aux, lists, hEx, hAux, hbounded, hlists, htrigger⟩ := hpush
  obtain ⟨n', trees, roots, hbuilt, hroots⟩ :=
    lngC_conc_build P D H hH hO lists Ex Aux n hp.1.1 hsize hbounded htrigger
  have hforest := hf lists hlists (before D H n) roots Aux n' trees hbuilt hlarge hp.2.1
  have hmarks := (lngC_conc_marks D H hH hO P.m₀ hsize hp.1.1 hp.1.2.2.2.1).trans hmark
  let marks := enteredBy D H (ByMark D H) n
  let encounters := enteredBy D H (ByEncounter D H) n
  have hcard : roots.card ≤ D.O.card + marks.card + encounters.card + Ex.card :=
    calc
      _ ≤ (D.O ∪ marks ∪ encounters ∪ Ex).card := Finset.card_le_card hroots
      _ ≤ (D.O ∪ marks ∪ encounters).card + Ex.card := Finset.card_union_le _ _
      _ ≤ (D.O ∪ marks).card + encounters.card + Ex.card := by
        gcongr
        exact Finset.card_union_le _ _
      _ ≤ _ := by
        gcongr
        exact Finset.card_union_le _ _
  have hcard' : (roots.card : ℝ) ≤ D.O.card + marks.card + encounters.card + Ex.card := by
    exact_mod_cast hcard
  change (marks.card : ℝ) ≤ _ at hmarks
  change (encounters.card : ℝ) ≤ _ at henc
  linarith only [hforest, hcard', hinit, hmarks, henc, hEx, hAux]

end ChaosF.Proofs
