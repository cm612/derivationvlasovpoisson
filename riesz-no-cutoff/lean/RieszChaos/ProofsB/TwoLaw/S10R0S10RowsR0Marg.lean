module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.S10.R0.S10RowsR0Marg
public import RieszChaos.ProofsB.TwoLaw.S3GoodMeasure

/-! Version for two laws of
`RieszChaos.ProofsB.S10.R0.S10RowsR0Marg`:
the paths and the field are those of the profile `f`, the particles are sampled
from `lawN N`, and the estimates for one particle hold for a majorant `lawD`. See `TwoLawBase`. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal

open RieszChaos RieszChaos.ProofsB.TwoLaw

namespace RieszChaos.ProofsB.S10

open RieszChaos

lemma lintegral_pair_productLaw_gen {lawN : ℕ → ℝ → Phase → ℝ} {s : ℝ} {N : ℕ}
    [IsProbabilityMeasure (vlasovMeasure (lawN N) s)] {i k : Fin N} (hik : i ≠ k)
    (F : Phase → Phase → ENNReal)
    (hF : Measurable (fun p : Phase × Phase => F p.1 p.2)) :
    ∫⁻ Z : Config N, F (Z i) (Z k) ∂(productLaw (lawN N) s N) =
      ∫⁻ z : Phase, ∫⁻ w : Phase, F z w ∂(vlasovMeasure (lawN N) s) ∂(vlasovMeasure (lawN N) s) := by
  rw [productLaw_eq_pi_gen (lawN := lawN)]
  let g : Fin 2 → Fin N := fun j => if j = 0 then i else k
  have hg : Function.Injective g := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [g, hik.symm]
  let F2 : (Fin 2 → Phase) → ENNReal := fun y => F (y 0) (y 1)
  have hF2 : Measurable F2 := by
    have hpair : Measurable (fun y : Fin 2 → Phase => (y 0, y 1)) :=
      (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
    exact hF.comp hpair
  have hmarg := lintegral_marginal_comp_injective (μ := vlasovMeasure (lawN N) s) g hg F2 hF2
  have hfun : (fun Z : Config N => F (Z i) (Z k)) =
      fun Z : Config N => F2 (fun j : Fin 2 => Z (g j)) := by
    funext Z
    simp only [F2, g]
    norm_num
  rw [hfun, hmarg, lintegral_fin2_prod]
  exact hF

lemma lintegral_triple_productLaw_gen {lawN : ℕ → ℝ → Phase → ℝ} {s : ℝ} {N : ℕ}
    [IsProbabilityMeasure (vlasovMeasure (lawN N) s)] {i j k : Fin N}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (F : Phase → Phase → Phase → ENNReal)
    (hF : Measurable (fun p : Phase × Phase × Phase => F p.1 p.2.1 p.2.2)) :
    ∫⁻ Z : Config N, F (Z i) (Z j) (Z k) ∂(productLaw (lawN N) s N) =
      ∫⁻ z : Phase, ∫⁻ w : Phase, ∫⁻ u : Phase,
        F z w u ∂(vlasovMeasure (lawN N) s) ∂(vlasovMeasure (lawN N) s) ∂(vlasovMeasure (lawN N) s) := by
  rw [productLaw_eq_pi_gen (lawN := lawN)]
  let g : Fin 3 → Fin N := fun m => if m = 0 then i else if m = 1 then j else k
  have hg : Function.Injective g := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [g, hij.symm, hik.symm, hjk.symm]
  let F3 : (Fin 3 → Phase) → ENNReal := fun y => F (y 0) (y 1) (y 2)
  have hF3 : Measurable F3 := by
    have htriple : Measurable (fun y : Fin 3 → Phase => (y 0, y 1, y 2)) :=
      (measurable_pi_apply 0).prodMk
        ((measurable_pi_apply 1).prodMk (measurable_pi_apply 2))
    exact hF.comp htriple
  have hmarg := lintegral_marginal_comp_injective (μ := vlasovMeasure (lawN N) s) g hg F3 hF3
  have hfun : (fun Z : Config N => F (Z i) (Z j) (Z k)) =
      fun Z : Config N => F3 (fun m : Fin 3 => Z (g m)) := by
    funext Z
    simp only [F3, g]
    norm_num
  rw [hfun, hmarg, lintegral_fin3_prod]
  exact hF

end RieszChaos.ProofsB.S10
