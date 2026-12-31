module

public import RieszChaos.ProofsB.Sign.G1ScaleLinks
public import RieszChaos.ProofsB.SignCore.SgwDefs

/-! # The undirected link weights on particle labels -/

@[expose] public section

open MeasureTheory Filter Set
open scoped BigOperators

namespace RieszChaos.ProofsB

open G

private theorem sge_predictionMAt_comm (row : ScalesRow) (N : ℕ) (l : ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (s u : ℝ) (z w : Phase) :
    predictionMAt row N l Φ s u z w = predictionMAt row N l Φ s u w z := by
  simp only [predictionMAt, independentRel, predictionM, predictionRadius, predictionRho,
    position, velocity, Prod.fst_sub, Prod.snd_sub, norm_sub_rev] <;> rfl

theorem sge_linkWeight_comm (row : ScalesRow) (N : ℕ) (Φ : ℝ → ℝ → Phase → Phase)
    (s : ℝ) (Z : Config N) (i k : Fin N) :
    linkWeight row N Φ s Z i k = linkWeight row N Φ s Z k i := by
  have h (l : ℝ) : predictionH row N l Φ s i k Z = predictionH row N l Φ s k i Z := by
    unfold predictionH
    congr 1
    exact intervalIntegral.integral_congr fun u _ => sge_predictionMAt_comm row N l Φ s u _ _
  simp only [linkWeight, linkH, linkHPrime, h]

/-- The three link weights, with the extra exponent margin for the external
derivatives. The underlying majorant is symmetric in the two marks. -/
noncomputable def sgeLabelWeight (κ' : ℝ) (row : ScalesRow) (N : ℕ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (Z : Config N) : Sym2 (Fin N) → ℝ :=
  Sym2.lift ⟨fun i k => if i = k then 0 else (N : ℝ) ^ κ' * linkWeight row N Φ s Z i k,
    by
      intro i k
      by_cases h : i = k
      · subst k
        rfl
      · simp only [ite_eq_right h, ite_eq_right (Ne.symm h), sge_linkWeight_comm row N Φ s Z i k]⟩

@[simp] theorem sge_labelWeight_apply (κ' : ℝ) (row : ScalesRow) (N : ℕ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (Z : Config N) (i k : Fin N) :
    sgeLabelWeight κ' row N Φ s Z s(i,k) =
      if i = k then 0 else (N : ℝ) ^ κ' * linkWeight row N Φ s Z i k := rfl

theorem sge_labelWeight_nonneg (κ' : ℝ) (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (Z : Config N) (e : Sym2 (Fin N)) :
    0 ≤ sgeLabelWeight κ' row N Φ s Z e := by
  induction e using Sym2.ind with
  | _ i k =>
      rw [sge_labelWeight_apply]
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (linkWeight_nonneg row hN Φ s Z i k)

theorem sge_labelWeight_terms (κ' : ℝ) (hκ' : 0 ≤ κ') (row : ScalesRow)
    {N : ℕ} (hN : 1 ≤ N) (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (Z : Config N)
    {i k : Fin N} (hik : i ≠ k) :
    let ω := sgeLabelWeight κ' row N Φ s Z s(i,k)
    linkH row N Φ s Z i k ≤ ω ∧
      linkHPrime row N Φ s Z i k / linkD row N ≤ ω ∧
      linkD row N * linkH row N Φ s Z i k ≤ ω := by
  simp only [sge_labelWeight_apply, ite_eq_right hik]
  have h1 := linkH_nonneg row hN Φ s Z i k
  have h2 := div_nonneg (linkHPrime_nonneg row hN Φ s Z i k) (linkD_pos row hN).le
  have h3 := mul_nonneg (linkD_pos row hN).le h1
  have hs : 1 ≤ (N : ℝ) ^ κ' := Real.one_le_rpow (by exact_mod_cast hN) hκ'
  have he := linkWeight_nonneg row hN Φ s Z i k
  have hle := le_mul_of_one_le_left he hs
  unfold linkWeight at hle ⊢
  exact ⟨by linarith, by linarith, by linarith⟩

#print axioms sge_predictionMAt_comm
#print axioms sge_linkWeight_comm
#print axioms sgeLabelWeight
#print axioms sge_labelWeight_apply
#print axioms sge_labelWeight_nonneg
#print axioms sge_labelWeight_terms

end RieszChaos.ProofsB
