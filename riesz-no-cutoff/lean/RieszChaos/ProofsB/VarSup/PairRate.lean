module
public import RieszChaos.Information.PosteriorMeasure

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory
open scoped ENNReal

/-- Exact two-coordinate marginal of an iid law, for nonnegative
measurable kernels (in particular, the unbounded Coulomb force). -/
private theorem varSup_lintegral_pair_pi {E : Type*} [MeasurableSpace E]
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

/-- Each tagged particle contributes one velocity moment and at most one
weighted interaction row after the normalization by the population. -/
theorem varSup_pair_rate (μ : Measure Phase) [IsProbabilityMeasure μ]
    (N : ℕ) (hN : 2 ≤ N) (W : Phase → ℝ≥0∞) (K : Phase → Phase → ℝ≥0∞)
    (hm : Measurable W) (hk : Measurable (Function.uncurry K)) (C : ℝ≥0∞)
    (hr : ∀ x, (∫⁻ y, K x y ∂μ) ≤ C) :
    (∫⁻ Z : Config N, ∑ i, W (Z i) *
      (‖(Z i).2‖ₑ + (N : ℝ≥0∞)⁻¹ * ∑ j ∈ Finset.univ.erase i, K (Z i) (Z j))
      ∂(Measure.pi fun _ : Fin N => μ)) ≤
      (N : ℝ≥0∞) * ((∫⁻ x, W x * ‖x.2‖ₑ ∂μ) + (∫⁻ x, W x ∂μ) * C) := by
  classical
  let ν := Measure.pi fun _ : Fin N => μ
  let V := fun x : Phase => W x * ‖x.2‖ₑ
  let A := fun p : Phase × Phase => W p.1 * K p.1 p.2
  let M := (∫⁻ x, W x ∂μ) * C
  have hV : Measurable V := hm.mul measurable_snd.eNorm
  have hA : Measurable A := (hm.comp measurable_fst).mul hk
  have hVm (i : Fin N) : Measurable (fun Z : Config N => V (Z i)) :=
    hV.comp (measurable_pi_apply i)
  have hAm (i j : Fin N) : Measurable (fun Z : Config N => A (Z i,Z j)) :=
    hA.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
  have hpair (i j : Fin N) (hij : i≠j) :
      (∫⁻ Z : Config N, A (Z i,Z j) ∂ν) ≤ M := by
    rw [show ν = Measure.pi (fun _ : Fin N=>μ) from rfl,
      varSup_lintegral_pair_pi μ N i j hij A hA]
    calc
      _ = ∫⁻ x, W x * ∫⁻ y, K x y ∂μ ∂μ := by
        refine lintegral_congr fun x => ?_
        have hKx : Measurable (K x) := hk.of_uncurry_left
        exact lintegral_const_mul (W x) hKx
      _ ≤ ∫⁻ x, W x * C ∂μ := lintegral_mono fun x => mul_le_mul_right (hr x) (W x)
      _ = M := lintegral_mul_const _ hm
  have hrow (i : Fin N) :
      (∫⁻ Z : Config N, (N : ℝ≥0∞)⁻¹ * ∑ j ∈ Finset.univ.erase i, A (Z i,Z j) ∂ν) ≤ M := by
    have hsum : Measurable (fun Z : Config N => ∑ j ∈ Finset.univ.erase i, A (Z i,Z j)) :=
      Finset.measurable_sum _ (fun j _ => hAm i j)
    rw [lintegral_const_mul _ hsum, lintegral_finsetSum _ (fun j _ => hAm i j)]
    calc
      _ ≤ (N : ℝ≥0∞)⁻¹ * ∑ j ∈ Finset.univ.erase i, M :=
        mul_le_mul_right (Finset.sum_le_sum
          (fun j hj => hpair i j (Ne.symm (Finset.mem_erase.mp hj).1))) _
      _ ≤ (N : ℝ≥0∞)⁻¹ * ((N : ℝ≥0∞) * M) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have hcard : ((Finset.univ.erase i).card : ℝ≥0∞) ≤ N := by
          exact_mod_cast (Finset.card_le_univ (Finset.univ.erase i)).trans_eq (Fintype.card_fin N)
        exact mul_le_mul_right (mul_le_mul_left hcard M) _
      _ = M := ENNReal.inv_mul_cancel_left (by exact_mod_cast (show N ≠ 0 by omega)) (by simp)
  have he (Z : Config N) (i : Fin N) :
      W (Z i) * (‖(Z i).2‖ₑ + (N : ℝ≥0∞)⁻¹ * ∑ j ∈ Finset.univ.erase i, K (Z i) (Z j)) =
        V (Z i) + (N : ℝ≥0∞)⁻¹ * ∑ j ∈ Finset.univ.erase i, A (Z i,Z j) := by
    unfold V A
    rw [mul_add, mul_left_comm (W (Z i)), Finset.mul_sum]
  simp_rw [he]
  have hterm (i : Fin N) : Measurable (fun Z : Config N =>
      V (Z i) + (N : ℝ≥0∞)⁻¹ * ∑ j ∈ Finset.univ.erase i, A (Z i,Z j)) :=
    (hVm i).add (measurable_const.mul (Finset.measurable_sum _ fun j _ => hAm i j))
  rw [lintegral_finsetSum _ (fun i _ => hterm i)]
  calc
    _ ≤ ∑ _i : Fin N, ((∫⁻ x, V x ∂μ) + M) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [lintegral_add_left (hVm i) (fun Z : Config N =>
        (N : ℝ≥0∞)⁻¹ * ∑ j ∈ Finset.univ.erase i, A (Z i,Z j))]
      exact add_le_add ((measurePreserving_eval (μ:=fun _ : Fin N=>μ) i).lintegral_comp hV).le (hrow i)
    _ = _ := by simp only [M,V,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin]

end RieszChaos.ProofsB
