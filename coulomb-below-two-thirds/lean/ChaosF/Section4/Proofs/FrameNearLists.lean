module
public import ChaosF.Section4.StepDefs

@[expose] public section
namespace ChaosF.Proofs
open Set Finset Classical

/-- The intersection of two admissible lists remains a union of
complete physical components. The missing-label allowances add,
and the component bounds may be minimized, not maximized. -/
theorem frame_list_inter {N : ℕ} {I : Step N} {Z : ℝ→Config N}
    {A B : Finset (Fin N)} {ΛA ΛB : ℝ} {mA mB : ℕ}
    (hA : I.IsList Z ΛA mA A) (hB : I.IsList Z ΛB mB B) :
    I.IsList Z (ΛA+ΛB) (min mA mB) (A∩B) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i hi j hj
    exact Finset.mem_inter.mpr ⟨hA.closed i (Finset.mem_inter.mp hi).1 hj,
      hB.closed i (Finset.mem_inter.mp hi).2 hj⟩
  · exact Disjoint.mono_left Finset.inter_subset_left hA.avoid
  · intro i hi
    exact le_min (hA.bounded i (Finset.mem_inter.mp hi).1) (hB.bounded i (Finset.mem_inter.mp hi).2)
  · intro i hi u hu
    exact hA.speed i (Finset.mem_inter.mp hi).1 u hu
  · rw [Finset.compl_inter]
    calc _ ≤ (Aᶜ.card:ℝ)+(Bᶜ.card:ℝ) := by exact_mod_cast Finset.card_union_le Aᶜ Bᶜ
      _ ≤ ΛA*I.P+ΛB*I.P := add_le_add hA.missing hB.missing
      _ = _ := by ring

/-- Increasing either parameter of a list preserves admissibility. -/
theorem frame_list_mono {N : ℕ} {I : Step N} {Z : ℝ→Config N}
    {S : Finset (Fin N)} {Λ Λ' : ℝ} {m m' : ℕ} (hP : 0≤I.P)
    (hΛ : Λ≤Λ') (hm : m≤m') (hS : I.IsList Z Λ m S) : I.IsList Z Λ' m' S :=
  ⟨hS.closed,hS.avoid,fun i hi=>(hS.bounded i hi).trans hm,hS.speed,
    hS.missing.trans (mul_le_mul_of_nonneg_right hΛ hP)⟩

/-- Four-way intersection, with an admissibility certificate for *each*
of the four original component-size caps. -/
theorem frame_list_four {N : ℕ} {I : Step N} {Z : ℝ→Config N}
    {S₁ S₂ S₃ S₄ : Finset (Fin N)} {Λ₁ Λ₂ Λ₃ Λ₄ Λ : ℝ}
    {m₁ m₂ m₃ m₄ : ℕ} (hP : 0≤I.P) (hΛ : (Λ₁+Λ₂)+(Λ₃+Λ₄)≤Λ)
    (h₁ : I.IsList Z Λ₁ m₁ S₁) (h₂ : I.IsList Z Λ₂ m₂ S₂)
    (h₃ : I.IsList Z Λ₃ m₃ S₃) (h₄ : I.IsList Z Λ₄ m₄ S₄) :
    ∃ S : Finset (Fin N), (S⊆S₁ ∧ I.IsList Z Λ m₁ S) ∧
      (S⊆S₂ ∧ I.IsList Z Λ m₂ S) ∧ (S⊆S₃ ∧ I.IsList Z Λ m₃ S) ∧ (S⊆S₄ ∧ I.IsList Z Λ m₄ S) := by
  let S := (S₁∩S₂)∩(S₃∩S₄)
  have hS := frame_list_inter (frame_list_inter h₁ h₂) (frame_list_inter h₃ h₄)
  have hleft : S⊆S₁∩S₂ := Finset.inter_subset_left
  have hright : S⊆S₃∩S₄ := Finset.inter_subset_right
  exact ⟨S,⟨hleft.trans Finset.inter_subset_left,frame_list_mono hP hΛ
    ((min_le_left _ _).trans (min_le_left _ _)) hS⟩,
    ⟨hleft.trans Finset.inter_subset_right,frame_list_mono hP hΛ
      ((min_le_left _ _).trans (min_le_right _ _)) hS⟩,
    ⟨hright.trans Finset.inter_subset_left,frame_list_mono hP hΛ
      ((min_le_right _ _).trans (min_le_left _ _)) hS⟩,
    ⟨hright.trans Finset.inter_subset_right,frame_list_mono hP hΛ
      ((min_le_right _ _).trans (min_le_right _ _)) hS⟩⟩

/-- One logarithmic allowance can be chosen before any of the four
sublists is constructed. -/
theorem frame_list_log_allowance {L C₁ C₂ C₃ C₄ : ℝ} (hL : 1≤L)
    (h₁ : 0≤C₁) (h₂ : 0≤C₂) (h₃ : 0≤C₃) (h₄ : 0≤C₄)
    (m₁ m₂ m₃ m₄ : ℕ) :
    (C₁*L^m₁+C₂*L^m₂)+(C₃*L^m₃+C₄*L^m₄)≤
      (C₁+C₂+C₃+C₄)*L^(m₁+m₂+m₃+m₄) := by
  have h₁' := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (show m₁≤m₁+m₂+m₃+m₄ by omega)) h₁
  have h₂' := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (show m₂≤m₁+m₂+m₃+m₄ by omega)) h₂
  have h₃' := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (show m₃≤m₁+m₂+m₃+m₄ by omega)) h₃
  have h₄' := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (show m₄≤m₁+m₂+m₃+m₄ by omega)) h₄
  linarith only [h₁',h₂',h₃',h₄']

end ChaosF.Proofs
