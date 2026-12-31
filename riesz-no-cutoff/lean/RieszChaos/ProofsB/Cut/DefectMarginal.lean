module

public import RieszChaos.ProofsB.S10.R0.S10RowsR0Marg
public import RieszChaos.Estimates.MicroDefs

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory
open scoped ENNReal

/-- An absolute first row passes to two distinct product marks. -/
theorem cut_defect_pair_row {f : ℝ → Phase → ℝ} {s : ℝ} {N : ℕ}
    [IsProbabilityMeasure (vlasovMeasure f s)] {i j : Fin N} (hij : i ≠ j)
    {G : Phase → Phase → ℝ} (hG : Measurable (Function.uncurry G))
    {B : ℝ} (hB : 0 ≤ B)
    (hrow : ∀ z, (∫⁻ w, ENNReal.ofReal |G z w| ∂vlasovMeasure f s) ≤ ENNReal.ofReal B) :
    Integrable (fun Z : Config N => G (Z i) (Z j)) (productLaw f s N) ∧
      configL1Norm f s (fun Z : Config N => G (Z i) (Z j)) ≤ B := by
  have hmap : Measurable (fun Z : Config N => (Z i,Z j)) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  have hmeas : Measurable (fun Z : Config N => G (Z i) (Z j)) := hG.comp hmap
  have hbound : (∫⁻ Z : Config N, ENNReal.ofReal |G (Z i) (Z j)| ∂productLaw f s N) ≤
      ENNReal.ofReal B := by
    rw [S10.lintegral_pair_productLaw hij (fun z w => ENNReal.ofReal |G z w|)
      hG.abs.ennreal_ofReal]
    exact (lintegral_mono hrow).trans_eq (by simp)
  have hI : Integrable (fun Z : Config N => G (Z i) (Z j)) (productLaw f s N) := by
    refine ⟨hmeas.aestronglyMeasurable,?_⟩
    change (∫⁻ Z : Config N, ‖G (Z i) (Z j)‖ₑ ∂productLaw f s N) < ⊤
    simp_rw [← ofReal_norm,Real.norm_eq_abs]
    exact hbound.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hI,?_⟩
  apply (ENNReal.ofReal_le_ofReal_iff hB).mp
  rw [configL1Norm,ofReal_integral_eq_lintegral_ofReal hI.abs (ae_of_all _ fun _ => abs_nonneg _)]
  exact hbound

/-- A uniform row in the mark independent of the two marks used to
choose a velocity shift also passes to the shifted triple. -/
theorem cut_defect_triple_row {f : ℝ → Phase → ℝ} {s : ℝ} {N : ℕ}
    [IsProbabilityMeasure (vlasovMeasure f s)] {i j k : Fin N}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {G : Phase → Phase → Phase → ℝ}
    (hG : Measurable (fun p : Phase × Phase × Phase => G p.1 p.2.1 p.2.2))
    {B : ℝ} (hB : 0 ≤ B)
    (hrow : ∀ z u, (∫⁻ w, ENNReal.ofReal |G z w u| ∂vlasovMeasure f s) ≤ ENNReal.ofReal B) :
    Integrable (fun Z : Config N => G (Z i) (Z j) (Z k)) (productLaw f s N) ∧
      configL1Norm f s (fun Z : Config N => G (Z i) (Z j) (Z k)) ≤ B := by
  have hmap : Measurable (fun Z : Config N => (Z i,Z j,Z k)) :=
    (measurable_pi_apply i).prodMk ((measurable_pi_apply j).prodMk (measurable_pi_apply k))
  have hmeas : Measurable (fun Z : Config N => G (Z i) (Z j) (Z k)) := hG.comp hmap
  have hSwap : Measurable (fun p : Phase × Phase × Phase => G p.1 p.2.2 p.2.1) :=
    hG.comp (measurable_fst.prodMk (measurable_snd.snd.prodMk measurable_snd.fst))
  have hbound : (∫⁻ Z : Config N, ENNReal.ofReal |G (Z i) (Z j) (Z k)| ∂productLaw f s N) ≤
      ENNReal.ofReal B := by
    rw [S10.lintegral_triple_productLaw hik hij hjk.symm
      (fun z u w => ENNReal.ofReal |G z w u|) hSwap.abs.ennreal_ofReal]
    refine (lintegral_mono fun z => lintegral_mono (hrow z)).trans_eq ?_
    simp
  have hI : Integrable (fun Z : Config N => G (Z i) (Z j) (Z k)) (productLaw f s N) := by
    refine ⟨hmeas.aestronglyMeasurable,?_⟩
    change (∫⁻ Z : Config N, ‖G (Z i) (Z j) (Z k)‖ₑ ∂productLaw f s N) < ⊤
    simp_rw [← ofReal_norm,Real.norm_eq_abs]
    exact hbound.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hI,?_⟩
  apply (ENNReal.ofReal_le_ofReal_iff hB).mp
  rw [configL1Norm,ofReal_integral_eq_lintegral_ofReal hI.abs (ae_of_all _ fun _ => abs_nonneg _)]
  exact hbound

end RieszChaos.ProofsB
