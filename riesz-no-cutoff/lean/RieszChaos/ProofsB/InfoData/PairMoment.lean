module
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory
open scoped ENNReal

/-- Exact two-coordinate marginal of an iid law, for nonnegative
measurable kernels (in particular, the unbounded Coulomb force). -/
theorem w1_lintegral_pair_pi {E : Type*} [MeasurableSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] (N : ℕ) (i j : Fin N) (hij : i≠j)
    (K : E×E→ℝ≥0∞) (hK : Measurable K) :
    ∫⁻ Z : Fin N→E,K (Z i,Z j) ∂(Measure.pi fun _ : Fin N=>μ)=
      ∫⁻ x,∫⁻ y,K (x,y) ∂μ ∂μ := by
  cases N with
  | zero => exact Fin.elim0 i
  | succ n =>
    let α : Fin (n+1)→Type _ := fun _=>E
    let e := MeasurableEquiv.piFinSuccAbove α i
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1)=>μ) i
    obtain ⟨j',hj'⟩ := Fin.exists_succAbove_eq (Ne.symm hij)
    let G := fun p : E×(Fin n→E)=>K (p.1,p.2 j')
    have hG : Measurable G := hK.comp (measurable_fst.prodMk ((measurable_pi_apply j').comp measurable_snd))
    have hcomp : (fun Z : Fin (n+1)→E=>K (Z i,Z j))=fun Z=>G (e Z) := by
      funext Z
      simp [G,e,Fin.removeNth_apply,hj']
    rw [hcomp,hmp.lintegral_comp hG]
    rw [lintegral_prod G hG.aemeasurable]
    apply lintegral_congr
    intro x
    exact (measurePreserving_eval (μ:=fun _ : Fin n=>μ) j').lintegral_comp
      (hK.comp (measurable_const.prodMk measurable_id))

/-- The ordered-pair sum under the product law pays exactly the
number of ordered pairs, with no factor depending on dimension
other than the number of labels. -/
theorem w1_pair_pi_sum_le {E : Type*} [MeasurableSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] (N : ℕ) (K : E×E→ℝ≥0∞)
    (hK : Measurable K) (C : ℝ≥0∞)
    (hrow : ∀ x,∫⁻ y,K (x,y) ∂μ≤C) :
    ∫⁻ Z : Fin N→E,∑ i : Fin N,∑ j ∈ Finset.univ.erase i,K (Z i,Z j)
        ∂(Measure.pi fun _ : Fin N=>μ)≤(N:ℝ≥0∞)*(N-1:ℕ)*C := by
  classical
  have hm (i j : Fin N) : Measurable (fun Z : Fin N→E=>K (Z i,Z j)) :=
    hK.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
  rw [lintegral_finsetSum _ (fun i _=>Finset.measurable_sum _ (fun j _=>hm i j))]
  calc
    _ ≤ ∑ i : Fin N,∑ j ∈ Finset.univ.erase i,C := by
      apply Finset.sum_le_sum
      intro i _
      rw [lintegral_finsetSum _ (fun j _=>hm i j)]
      apply Finset.sum_le_sum
      intro j hj
      rw [w1_lintegral_pair_pi μ N i j (Ne.symm (Finset.mem_erase.mp hj).1) K hK]
      exact (lintegral_mono hrow).trans_eq (by simp)
    _ = _ := by simp [Finset.sum_const,Finset.card_erase_of_mem,nsmul_eq_mul,mul_assoc]

end RieszChaos.ProofsB
