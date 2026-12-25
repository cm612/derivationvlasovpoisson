module

public import ChaosF.Section7.Proofs.SignedFirstRepeatedEvent

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 ChaosF.Proofs
open scoped ENNReal

/-- Test the four repeated placements of the linear row on one event.
The receiver-specific moment bounds may be different. The retained
list and its tuples remain adaptive on the resulting common event. -/
theorem signed_first_repeated_union {F : Pred} {N : ℕ} (L : Restart N)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf A Λ : ℝ) (h : F.Setup L.I.a P Bs T pad Cf cf N)
    (hL : L.Ok F Λ) (hpad : scTau N ≤ pad/2) (hA : 0 ≤ A) (hΛ : 0 ≤ Λ)
    (ha : L.I.a∈paddedWindow F.E.T pad)
    (hW : Icc L.I.b L.T' ⊆ paddedWindow F.E.T pad)
    (μ : Measure Phase) [IsProbabilityMeasure μ] (n : ℕ) (hn : 1 ≤ n)
    (g : Fin 4 → (Fin 3 → Phase) → ℝ) (hg : ∀ i, Measurable (g i))
    (G : ℝ) (M : Fin 4 → ℝ) (hG : 0 ≤ G) (hM : ∀ i, 0 ≤ M i)
    (hcap : ∀ i z, 0 ≤ g i z ∧ g i z ≤ G)
    (hmean : ∀ i, (∫ z : Fin 3 → Phase,
      signedSuffixVisitKernel F L A (z 0) (z 1)*signedSuffixH F L (z 0) (z 2)*g i z
      ∂(Measure.pi fun _ : Fin 3 => μ)) ≤ M i) :
    let ν := Measure.pi fun _ : Fin N => μ
    ∃ Q : Set (Config N), MeasurableSet Q ∧ ν Qᶜ ≤ 4*ENNReal.ofReal (Real.exp (-(n:ℝ))) ∧
      ∀ Z∈Q, ∀ S : Finset (Fin N), F.Coarse L.I.a Z A Λ S →
      ∀ w : (Fin 3 → Fin N) → ℝ, (∀ t, 0 ≤ w t ∧ w t ≤ 1) → ∀ i,
      (∑ t : Fin 3 → Fin N, if Function.Injective t then
        w t*(signedVisitRow (F:=F) L A Z S (t 0) (t 1) *
          signedRetainedEdge (F:=F) L A Z S .suffix (t 0) (t 2))*g i (Z ∘ t) else 0) ≤
        2*Real.exp 1*((N:ℝ)^3*M i)+2*(n:ℝ)*3*(3*Λ^2*G) := by
  classical
  have hTest (i : Fin 4) := signed_first_repeated_event L P Bs T pad Cf cf A Λ h hL hpad hA hΛ
    ha hW μ n hn (g i) (hg i) G (M i) hG (hM i) (hcap i) (hmean i)
  choose Q hQ hQP hQt using hTest
  refine ⟨⋂ i, Q i, MeasurableSet.iInter hQ,?_,?_⟩
  · rw [compl_iInter]
    refine (measure_iUnion_fintype_le _ _).trans ?_
    refine (Finset.sum_le_sum (fun i _ => hQP i)).trans_eq ?_
    simp [nsmul_eq_mul]
  · intro Z hZ S hS w hw i
    exact hQt i Z (mem_iInter.mp hZ i) S hS w hw

end ChaosF.S7
