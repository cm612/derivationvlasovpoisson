module

public import RieszChaos.ProofsB.Cut.CutRepeatTail

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set Filter
open scoped BigOperators

/-- The predicted repeated-pair estimate conditional on the good-set
occupation and mean estimates for a shell decomposition, and on the
bad-set squared moment. The labels may vary with the configuration size. -/
theorem cut_repeat_prediction_conditional {α T : ℝ} {f : ℝ → Phase → ℝ}
    {a : ℝ → Phase → Pos} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ}
    (labels : ∀ N : ℕ, 2 ≤ N → Fin N × Fin N)
    (G : ∀ N, Set (Config N)) (hG : ∀ N, MeasurableSet (G N))
    (I : ℕ → Finset ℕ) (r : ℕ → ℕ → ℝ) (F : ∀ N, ℕ → Config N → ℝ)
    (hd : 0 ≤ (row.d : ℝ)) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    let P := fun N (Z : Config N) => if hN : 2 ≤ N then
      ∫ u in (0 : ℝ)..signH row N,
        |cutPredictedSymbol a χ row flow n s (labels N hN).1 (labels N hN).2 u Z|
      else 0
    StarBound (fun N => (I N).card) (fun _ => 1) →
    (∀ᶠ N : ℕ in atTop, Integrable (fun Z => P N Z ^ 2) (productLaw f s N)) →
    (∀ᶠ N : ℕ in atTop,
      0 ≤ signH row N ∧
      (∀ i ∈ I N, 0 < r N i ∧ r N i ≤ signRstar row N) ∧
      (∀ i ∈ I N, IntegrableOn (F N i) (G N) (productLaw f s N)) ∧
      (∀ᵐ Z ∂(productLaw f s N).restrict (G N), 0 ≤ P N Z ∧ P N Z ≤ ∑ i ∈ I N, F N i Z) ∧
      (∀ i ∈ I N, ∀ᵐ Z ∂(productLaw f s N).restrict (G N),
        0 ≤ F N i Z ∧ F N i Z ≤ A * r N i ^ (-1 + (row.d : ℝ))) ∧
      (∀ i ∈ I N, ∫ Z in G N, F N i Z ∂productLaw f s N ≤
        B * signH row N * r N i ^ (1 + (row.d : ℝ)))) →
    StarBound (fun N => ∫ Z in (G N)ᶜ, P N Z ^ 2 ∂productLaw f s N)
      (fun N => signH row N * signRstar row N ^ (2 * (row.d : ℝ))) →
    StarBound (fun N => ∫ Z, P N Z ^ 2 ∂productLaw f s N)
      (fun N => signH row N * signRstar row N ^ (2 * (row.d : ℝ))) := by
  intro P hcount hP hgood hbad
  refine cut_repeat_star_conditional hA hB I hcount hP hG ?_ hbad
  filter_upwards [hgood] with N hN
  obtain ⟨hh, hr, hi, hpt, hcap, hmean⟩ := hN
  exact (cut_repeat_shell_conditional (I N) hd hh hA hB hr hi hpt hcap hmean).trans_eq
    (by ring)

end RieszChaos.ProofsB
