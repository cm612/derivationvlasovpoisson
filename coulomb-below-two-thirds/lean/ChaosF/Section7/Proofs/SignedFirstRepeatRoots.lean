module
public import ChaosF.Section7.Proofs.SignedFirstPhysicalMassGood

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 Classical

/-- Separate the repeated-source price into the two rooted tests.
Re-rooting preserves the entire excluded label set, even for asymmetric impulses. -/
theorem signed_first_repeat_roots {F : Pred} {N : ℕ} (L : Restart N) (A : ℝ)
    (Z : Config N) (S : Finset (Fin N)) (X : Phase → Phase → Phase)
    (hW : ∀ t, 0 ≤ signedFirstWeight (F:=F) L A Z S false t)
    (B D : ℝ) (hB : 0 ≤ B) :
    let I := Finset.univ.filter (fun t : Fin 3 → Fin N => Function.Injective t)
    let R := fun (i : Fin N) (U : Finset (Fin N)) =>
      (∑ j ∈ U.erase i, min (T0 L) ‖X (Z i) (Z j)‖)
    B*(∑ t∈I, signedFirstWeight (F:=F) L A Z S false t*
      (R (t 0) (Finset.univ.image t)+R (t 2) (Finset.univ.image t))) ≤ D →
    ∀ rev : Bool, B*(∑ t∈I, signedFirstWeight (F:=F) L A Z S rev t*
      R (t 0) (Finset.univ.image t)) ≤ D := by
  classical
  let I := Finset.univ.filter (fun t : Fin 3 → Fin N => Function.Injective t)
  let R := fun (i : Fin N) (U : Finset (Fin N)) =>
    (∑ j ∈ U.erase i, min (T0 L) ‖X (Z i) (Z j)‖)
  let w := signedFirstWeight (F:=F) L A Z S false
  dsimp only
  intro hD rev
  change B*(∑ t∈I, w t*(R (t 0) (Finset.univ.image t)+R (t 2) (Finset.univ.image t))) ≤ D at hD
  change B*(∑ t∈I, signedFirstWeight (F:=F) L A Z S rev t*R (t 0) (Finset.univ.image t)) ≤ D
  have hp : 0 ≤ T0 L := by unfold T0 scGam powScale Restart.sq; positivity
  have hR (i : Fin N) (U : Finset (Fin N)) : 0 ≤ R i U :=
    Finset.sum_nonneg fun _ _ => le_min hp (norm_nonneg _)
  have hRe := signed_first_root_reindex (F:=F) L A Z S R
  dsimp only at hRe
  simp only [←signed_first_weight_false,←signed_first_weight_true] at hRe
  change (∑ t∈I, w t*R (t 2) (Finset.univ.image t)) =
    ∑ t∈I, signedFirstWeight (F:=F) L A Z S true t*R (t 0) (Finset.univ.image t) at hRe
  cases rev
  · refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun t (_ : t∈I) => ?_)) hB) hD
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hR _ _)) (hW _)
  · rw [←hRe]
    refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun t (_ : t∈I) => ?_)) hB) hD
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hR _ _)) (hW _)

end ChaosF.S7
