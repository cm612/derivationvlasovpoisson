module
public import ChaosF.Section7.Proofs.SignedModifiedLeafTree
public import Mathlib.Data.Fin.VecNotation

@[expose] public section
namespace ChaosF.S7
open MeasureTheory
open scoped ENNReal

/-- In the distinct-source four-label star, once the mixed endpoint
has been placed last, the other two leaves retain their ordinary rates. -/
theorem signed_star_repeated_last_moment {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ]
    (J H E X : α → α → ℝ≥0∞)
    (hJ : Measurable (Function.uncurry J)) (hH : Measurable (Function.uncurry H))
    (hE : Measurable (Function.uncurry E)) (hX : Measurable (Function.uncurry X))
    (a b c : ℝ≥0∞)
    (hJ₁ : ∀ x, ∫⁻ y, J x y ∂μ ≤ a) (hH₁ : ∀ x, ∫⁻ y, H x y ∂μ ≤ b)
    (hMix : ∀ x y, ∫⁻ z, E x z*X y z ∂μ ≤ c) (r : Fin 3) :
    ∫⁻ z : Fin 4 → α, J (z 0) (z 1)*H (z 0) (z 2)*(E (z 0) (z 3)*X (z r.castSucc) (z 3))
      ∂(Measure.pi fun _ : Fin 4 => μ) ≤ a*b*c := by
  let θ : Fin 2 → α → α → ℝ≥0∞ := ![J,H]
  let C : Fin 2 → ℝ≥0∞ := ![a,b]
  let parent : Fin 2 → Fin 3 := fun _ => 0
  let Z := fun z : Fin 4 → α => J (z 0) (z 1)*H (z 0) (z 2)*(E (z 0) (z 3)*X (z r.castSucc) (z 3))
  have hθ (i) : Measurable (Function.uncurry (θ i)) := by fin_cases i; exacts [hJ,hH]
  have hθ₁ (i : Fin 2) (x : α) : ∫⁻ y, θ i x y ∂μ ≤ C i := by
    fin_cases i; exacts [hJ₁ x,hH₁ x]
  have hp (i : Fin 2) : (parent i).val < i.val+1 := by unfold parent; simp
  have hPair (g : α→α→ℝ≥0∞) (hg : Measurable (Function.uncurry g)) (i j : Fin 4) :
      Measurable (fun z : Fin 4 → α => g (z i) (z j)) := by
    change Measurable (Function.uncurry g ∘ fun z : Fin 4 → α => (z i,z j))
    exact hg.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
  have hZ : Measurable Z := ((hPair J hJ 0 1).mul (hPair H hH 0 2)).mul
    ((hPair E hE 0 3).mul (hPair X hX r.castSucc 3))
  let Y := fun (z : Fin 3 → α) t => E (z 0) t*X (z r) t
  have hY (z) : Measurable (Y z) :=
    (hE.comp (measurable_const.prodMk measurable_id)).mul (hX.comp (measurable_const.prodMk measurable_id))
  refine (signed_modified_leaf_tree μ parent hp θ hθ C hθ₁ (fun _ => 1) measurable_const Z hZ Y hY c
    (fun z => hMix (z 0) (z r)) ?_).trans_eq ?_
  · intro z t
    have hLast : (Fin.last 3 : Fin 4)=3 := rfl
    have hOld (i : Fin 3) : Fin.insertNth (α:=fun _ : Fin 4 => α) (Fin.last 3) t z i.castSucc=z i := by
      rw [←Fin.succAbove_last_apply,Fin.insertNth_apply_succAbove]
    have ht : Fin.insertNth (α:=fun _ : Fin 4 => α) (Fin.last 3) t z 3=t := by
      rw [←hLast,Fin.insertNth_apply_same]
    have hi0 : (0 : Fin 3).castSucc=(0:Fin 4) := rfl
    have hi1 : (1 : Fin 3).castSucc=(1:Fin 4) := rfl
    have hi2 : (2 : Fin 3).castSucc=(2:Fin 4) := rfl
    have he0 : (0 : Fin 2).succ=(1:Fin 3) := rfl
    have he1 : (1 : Fin 2).succ=(2:Fin 3) := rfl
    rw [show Z (Fin.insertNth (Fin.last 3) t z) =
        J (z 0) (z 1)*H (z 0) (z 2)*(E (z 0) t*X (z r) t) by
          unfold Z
          rw [←hi0,←hi1,←hi2,hOld,hOld,hOld,hOld,ht]]
    rw [Fin.prod_univ_two]
    dsimp only [parent,Y,one_mul]
    rw [he0,he1]
    simp only [one_mul]
    change J (z 0) (z 1)*H (z 0) (z 2)*(E (z 0) t*X (z r) t) ≤ _
    exact (le_rfl : (J (z 0) (z 1)*H (z 0) (z 2)*(E (z 0) t*X (z r) t)) ≤
      J (z 0) (z 1)*H (z 0) (z 2)*(E (z 0) t*X (z r) t))
  · simp only [lintegral_const,measure_univ,mul_one,one_mul,Fin.prod_univ_two,C]
    change c*(a*b)=a*b*c
    ac_rfl

end ChaosF.S7
