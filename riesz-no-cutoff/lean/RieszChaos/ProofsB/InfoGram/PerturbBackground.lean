module

public import RieszChaos.ProofsB.InfoGram.BlockAveraging
public import RieszChaos.ProofsB.InfoData.PerturbInterface
public import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! # A single perturbation series and all its frozen backgrounds -/

@[expose] public section
namespace RieszChaos
open MeasureTheory Set

noncomputable def infoGram_perturb_block {ell : ℕ → ℕ}
    (h : ∀ k, Fin (ell k) → Phase → ℝ)
    (p : ∀ k, ParameterSpace (ell k)) (k : ℕ) (z : Phase) : ℝ :=
  ∑ i, p k i * h k i z

noncomputable def infoGram_perturb_background {ell : ℕ → ℕ}
    (h : ∀ k, Fin (ell k) → Phase → ℝ) (j : ℕ)
    (b : ∀ k : {k : ℕ // k ≠ j}, ParameterSpace (ell k.1)) (z : Phase) : ℝ :=
  ∑' k : {k : ℕ // k ≠ j}, ∑ i, b k i * h k.1 i z

/-- The amplitude times the pointwise sum of bump norms is the full
block cost; no factor for the number of coordinates occurs. -/
theorem infoGram_perturb_block_le {ell : ℕ → ℕ} (a B : ℕ → ℝ)
    (h : ∀ k, Fin (ell k) → Phase → ℝ) (p : ∀ k, ParameterSpace (ell k))
    (k : ℕ) (hp : p k ∈ parameterBox (a k) (ell k))
    (ha : 0 ≤ a k) (hB : ∀ z, ∑ i, |h k i z| ≤ B k) (z : Phase) :
    |infoGram_perturb_block h p k z| ≤ a k*B k := by
  unfold infoGram_perturb_block
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp only [abs_mul]
  calc
    _ ≤ ∑ i, a k*|h k i z| := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (hp i) (abs_nonneg _)
    _ = a k*(∑ i, |h k i z|) := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (hB z) ha

/-- Conditioning a single block gives exactly the normalised density
`w1PerturbDatum`, with the other infinite blocks frozen in its background. -/
theorem infoGram_perturb_datum_split {ell : ℕ → ℕ} (h : ∀ k, Fin (ell k) → Phase → ℝ)
    (j : ℕ) (L : ℝ) (b : ∀ k : {k : ℕ // k ≠ j}, ParameterSpace (ell k.1))
    (η : ParameterSpace (ell j))
    (hs : ∀ z : Phase, Summable (fun k => infoGram_perturb_block h (infoGram_patch_block j (b,η)) k z)) :
    let W := fun z : Phase => Real.exp (-japaneseBracket z+Real.sin (L*(velocity z) 0)+
      ∑' k, infoGram_perturb_block h (infoGram_patch_block j (b,η)) k z)
    (fun z => W z/∫ w,W w) =
      ProofsB.w1PerturbDatum L (infoGram_perturb_background h j b) (h j) η := by
  dsimp only
  have he (z : Phase) :
      (∑' k, infoGram_perturb_block h (infoGram_patch_block j (b,η)) k z) =
        infoGram_perturb_background h j b z+∑ i, η i*h j i z := by
    have H := (hs z).sum_add_tsum_subtype_compl ({j} : Finset ℕ)
    simp only [Finset.sum_singleton] at H
    rw [← H]
    have hself : infoGram_perturb_block h (infoGram_patch_block j (b,η)) j z =
        ∑ i, η i*h j i z := by
      simp [infoGram_perturb_block,infoGram_patch_block]
    have hrest : (∑' k : {k : ℕ // k ∉ ({j} : Finset ℕ)},
        infoGram_perturb_block h (infoGram_patch_block j (b,η)) k.1 z) =
        infoGram_perturb_background h j b z := by
      unfold infoGram_perturb_background
      let e : {k : ℕ // k ∉ ({j} : Finset ℕ)} ≃ {k : ℕ // k ≠ j} :=
        Equiv.subtypeEquivRight (fun _ => Finset.mem_singleton.not)
      rw [← e.tsum_eq]
      apply tsum_congr
      intro k
      have hk : k.1 ≠ j := by simpa using k.2
      simp [infoGram_perturb_block,infoGram_patch_block,hk,e]
      rfl
    rw [hself,hrest,add_comm]
  have hw : (fun z : Phase => Real.exp (-japaneseBracket z+Real.sin (L*(velocity z) 0)+
      ∑' k, infoGram_perturb_block h (infoGram_patch_block j (b,η)) k z)) =
      ProofsB.w1PerturbWeight L (infoGram_perturb_background h j b) (h j) η := by
    funext z
    rw [he z]
    unfold ProofsB.w1PerturbWeight
    congr 1
    ring
  exact congrArg (fun V : Phase → ℝ => fun z => V z / ∫ w, V w) hw

end RieszChaos
