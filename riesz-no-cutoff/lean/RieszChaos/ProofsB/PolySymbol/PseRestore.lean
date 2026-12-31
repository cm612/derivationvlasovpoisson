module

public import RieszChaos.ProofsB.PolySymbol.PseRadius
public import RieszChaos.ProofsB.PolySymbol.PseTruncated
public import RieszChaos.ProofsB.Cut.CoulAdd

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory

/-- At particle counts below the asymptotic threshold the zero correction
is admissible, including when there are no pairs. -/
theorem pse_bare (D : CutTrial) (hmix : CutMixture D.α D.T D.g D.flow.Φ D.F)
    {a : ℝ → Phase → Pos} (ha : UniformPolynomialSymbolBounds D.T a)
    (N : ℕ) {s : ℝ} (hs : s ∈ profileTimeInterval D.T) :
    Integrable (pairKernelAverage (N := N)
      (separatelyCentredKernel (vlasovMeasure (D.F N) s) (symbolKernel 2 a s)))
      (productLaw (D.F N) s N) := by
  by_cases hn : N ≤ 1
  · simp only [show ∀ K, pairKernelAverage (N := N) K = fun _ => 0 from
      fun K => funext (pairKernelAverage_of_le_one hn K)]
    exact integrable_zero _ _ _
  have hN : 1 ≤ N := by omega
  let _ := D.prob N hN s hs
  obtain ⟨k,M,_,hM,_,hSym⟩ := cut_discard_symbol_weight ha
  obtain ⟨hi,hj⟩ := pse_symbol_rows D hmix hN (a := a) (k := k)
    (show 0 ≤ 2*M by positivity) (fun t ht => (ha.smooth t ht).continuous.measurable)
    (fun t ht z w => (hSym t ht z w).2.1) hs
  obtain ⟨hm,hk,_⟩ := cut_symbol_center (cut_symbol_symm a s) (pse_symbol_meas (ha.smooth s hs).continuous.measurable) hi hj
  exact cut_symbol_pair N hm hk

/-- Restore the original symbol in a correction estimate, keeping the
sampling law and the correction fixed. -/
theorem pse_restore (D : CutTrial) {N : ℕ} (hN : 1 ≤ N) {s : ℝ}
    {P : ConfigObservable N} {a : ℝ → Phase → Pos} {R : ℝ}
    (hA : D.a N = mthree_truncated_symbol D.χ R a)
    (hi : MicroIntegrable D.T (D.F N) (D.S N) P (cut_symbol_full D N) s)
    (ht : let L := pse_full_error (N := N) (D.F N) a D.χ R s
          Integrable L (productLaw (D.F N) s N) ∧ configL1Norm (D.F N) s L ≤ (N:ℝ)^(-(0:ℝ))) :
    let K := fun t => separatelyCentredKernel (vlasovMeasure (D.F N) t) (symbolKernel 2 a t)
    MicroIntegrable D.T (D.F N) (D.S N) P K s ∧
      microCoulombError D.T (D.F N) (D.S N) P K s ≤
        microCoulombError D.T (D.F N) (D.S N) P (cut_symbol_full D N) s + 1 := by
  intro K
  let X := fun Z => particleTransportDerivative D.T (D.S N) P s Z +
    pairKernelAverage (cut_symbol_full D N s) Z
  let L := pse_full_error (N := N) (D.F N) a D.χ R s
  have he : (fun Z => particleTransportDerivative D.T (D.S N) P s Z +
      pairKernelAverage (K s) Z) = fun Z => X Z + L Z := by
    funext Z
    simp only [X,L,pse_full_error,cut_symbol_full,K,hA]
    ring
  obtain ⟨hli,hl⟩ := ht
  rw [neg_zero, Real.rpow_zero] at hl
  have hpow := Real.rpow_le_one_of_one_le_of_nonpos
    (show (1:ℝ) ≤ N by exact_mod_cast hN) (show -coulombOmega ≤ 0 by norm_num [coulombOmega])
  refine ⟨⟨hi.1,he.symm ▸ (show Integrable (fun Z => X Z + L Z) _ from hi.2.add hli)⟩,?_⟩
  unfold microCoulombError
  rw [he,add_assoc]
  apply add_le_add le_rfl
  refine (mul_le_mul_of_nonneg_left (cut_coul_first_add hi.2 hli)
    (Real.rpow_nonneg (Nat.cast_nonneg N) (-coulombOmega))).trans ?_
  rw [mul_add]
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left hl (by positivity)).trans
    (by rw [mul_one]; exact hpow))

#print axioms pse_bare
#print axioms pse_restore

end RieszChaos.ProofsB
