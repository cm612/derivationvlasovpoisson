module

public import CoulombCutoff.Long.S4Pair.ShortAverageAssemblyAux

/-! Charge the current omissions to the fixed encounter graph of a block. -/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory
open scoped ENNReal

/-- The block-good labels are fixed at the start of the block; the
row-good labels in the remainder may vary at each time. A pair meeting
a block-good label is charged by sparse degree. The other pairs belong
to a single Cartesian square of the block-exceptional labels. -/
theorem shortAvg_graph_charge {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S G : Finset ι) (K F : ι → ι → ℝ) {D C : ℝ}
    (hD : 0 ≤ D) (hC : 0 ≤ C)
    (hK : ∀ i j, 0 ≤ K i j) (hKs : ∀ i j, K i j = K j i)
    (hrow : ∀ i, ∑ j ∈ S.erase i, K i j ≤ D)
    (hfull : ∀ i ∈ S, ∑ j ∈ Finset.univ.erase i, K i j ≤ D)
    (hF0 : ∀ i j, 0 ≤ F i j) (hF : ∀ i j, i ≠ j → F i j ≤ C*K i j) :
    (∑ i, ∑ j ∈ Finset.univ.erase i, if i ∈ G ∧ j ∈ G then 0 else F i j) ≤
      2*C*D*(Gᶜ.card : ℝ) + ∑ i ∈ Sᶜ, ∑ j ∈ Sᶜ.erase i, F i j := by
  let K₁ (i j : ι) := if i ∈ S ∨ j ∈ S then K i j else 0
  let F₁ (i j : ι) := if i ∈ S ∨ j ∈ S then F i j else 0
  let F₂ (i j : ι) := if i ∈ S ∨ j ∈ S then 0 else F i j
  have hK₁ : ∀ i j, 0 ≤ K₁ i j := by
    intro i j
    by_cases h : i ∈ S ∨ j ∈ S <;> simp [K₁,h,hK]
  have hs₁ : ∀ i j, K₁ i j = K₁ j i := by
    intro i j
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [K₁,hi,hj,hKs i j]
  have hF₁ : ∀ i j, i ≠ j → F₁ i j ≤ C*K₁ i j := by
    intro i j hij
    by_cases h : i ∈ S ∨ j ∈ S <;> simp [F₁,K₁,h,hF i j hij]
  have hlight := shortAvg_graph_omitted G K₁ hD hC hK₁ hs₁
    (shortAvg_graph_block_incident S K D hrow hfull) F₁ hF₁
  have hinner (i : ι) (hi : i ∉ S) :
      ∑ j ∈ Finset.univ.erase i, F₂ i j = ∑ j ∈ Sᶜ.erase i, F i j := by
    simp only [F₂,hi,false_or]
    have hh : ((Finset.univ.erase i).filter (fun j => j ∉ S)) = Sᶜ.erase i := by
      ext j
      simp only [Finset.mem_filter,Finset.mem_erase,Finset.mem_univ,and_true,Finset.mem_compl]
    rw [← hh, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j ∈ S <;> simp [hj]
  have hheavy (i : ι) : (∑ j ∈ Finset.univ.erase i, F₂ i j) =
      if i ∉ S then ∑ j ∈ Sᶜ.erase i, F i j else 0 := by
    by_cases hi : i ∈ S
    · simp [F₂,hi]
    · simp [hi,hinner i hi]
  have hs₂ : (∑ i, ∑ j ∈ Finset.univ.erase i, F₂ i j) = ∑ i ∈ Sᶜ, ∑ j ∈ Sᶜ.erase i, F i j := by
    simp_rw [hheavy]
    rw [← Finset.sum_filter]
    have heq : (Finset.univ.filter fun i => i ∉ S) = Sᶜ := by
      ext i
      simp
    rw [heq]
  calc
    _ ≤ ∑ i, ∑ j ∈ Finset.univ.erase i, ((if i ∈ G ∧ j ∈ G then 0 else F₁ i j) + F₂ i j) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      by_cases hg : i ∈ G ∧ j ∈ G <;> by_cases hs : i ∈ S ∨ j ∈ S <;>
        simp [F₁,F₂,hg,hs,hF0]
    _ ≤ _ := by
      simp only [Finset.sum_add_distrib]
      rw [hs₂]
      exact add_le_add hlight le_rfl

/-- There are at most (card S)² directed heavy pairs in a block. As the
envelopes are measurable, each integrated estimate may be used separately. -/
theorem shortAvg_heavy_block_lintegral {ι : Type*} [DecidableEq ι]
    (S : Finset ι) {a b : ℝ} {B : ℝ≥0∞} (cost : ℝ → ℝ≥0∞)
    (major : ι × ι → ℝ → ℝ≥0∞)
    (hM : ∀ p ∈ S ×ˢ S, Measurable (major p))
    (hbound : ∀ p ∈ S ×ˢ S, (∫⁻ t in Set.Icc a b, major p t) ≤ B)
    (hdom : ∀ t ∈ Set.Icc a b, cost t ≤ ∑ p ∈ S ×ˢ S, major p t) :
    (∫⁻ t in Set.Icc a b, cost t) ≤ (S.card : ℝ≥0∞)^2 * B := by
  refine (shortAvg_lintegral_le_sum (S ×ˢ S) measurableSet_Icc major hM hdom).trans ?_
  calc
    _ ≤ ∑ _p ∈ S ×ˢ S, B := Finset.sum_le_sum hbound
    _ = _ := by rw [Finset.sum_const, Finset.card_product, nsmul_eq_mul, Nat.cast_mul, pow_two]


end CoulombCutoff

