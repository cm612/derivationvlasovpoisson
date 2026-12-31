module

public import RieszChaos.ProofsB.Cut.TreeImpulseTail
public import RieszChaos.ProofsB.Cut.TreeHighTail

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory

/-- Every product of 64 actual unsigned impulses pays a superpolynomial
exceptional-set cost, uniformly in all choices of labels. -/
theorem cut_tree_occurrence_tail (D : CutTrial) (hD : cut_forest_ordinary D)
    {δ : ℝ} (hδ : 0 < δ) (p : ℝ) :
    ∃ C ≥ 0, ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T, ∀ n : ℕ, 0 < n →
    ∀ i j : Fin 64 → Fin N, (∀ a, i a ≠ j a) →
    (∫ Z in (cut_tri_good_marks D s N δ)ᶜ,
      ∏ a, cut_triple_abs_visit D n N s (i a) (j a) Z
        ∂productLaw (D.F N) s N) ≤ C*(N:ℝ)^(-p) := by
  obtain ⟨B,hB,H⟩ := cut_tree_impulse_tail D hD hδ 32 p
  refine ⟨(64:ℝ)^64*B,by positivity,?_⟩
  filter_upwards [H,eventually_ge_atTop (1:ℕ)] with N H hN
  intro s hs n hn i j hij
  let P := fun a => cut_triple_abs_visit D n N s (i a) (j a)
  have hp (a : Fin 64) (Z : Config N) : 0 ≤ P a Z :=
    intervalIntegral.integral_nonneg (signH_pos D.row hN).le (fun _ _ => abs_nonneg _)
  have hi (a : Fin 64) := H s hs n hn (i a) (j a) (hij a)
  simpa only [Fintype.card_fin,mul_assoc,Nat.cast_ofNat,P] using
    cut_tree_product_tail P hp (fun a => by simpa only [Fintype.card_fin] using (hi a).1.integrableOn)
      (fun a => by simpa only [Fintype.card_fin] using (hi a).2)

end RieszChaos.ProofsB
