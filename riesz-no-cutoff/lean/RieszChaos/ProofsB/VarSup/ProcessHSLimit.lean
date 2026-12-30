module

public import RieszChaos.Proofs.HSell

@[expose] public section

namespace RieszChaos.ProofsB

open Filter RieszChaos.Proofs
open scoped InnerProductSpace RealInnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private theorem varSup_hs_norm_sq_basis {ι : Type*} (b : HilbertBasis ι ℝ E)
    {A : E →L[ℝ] E} (hA : IsHilbertSchmidt A) :
    hsNorm A hA ^ 2 = ∑' i, ‖A (b i)‖ ^ 2 := by
  rw [hsNorm_sq]
  exact hsNormSqAlong_eq_of_basis (hsBasis A hA) b A (hsBasis_summable A hA)
    (hl_summable hA b)

theorem varSup_hs_op_bound (A : E →L[ℝ] E) (hA : IsHilbertSchmidt A) :
    ‖A‖ ≤ hsNorm A hA := by
  classical
  apply A.opNorm_le_bound (hsNorm_nonneg A hA)
  intro x
  by_cases hx : x = 0
  · simp [hx]
  have hp : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let u := ‖x‖⁻¹ • x
  have hu : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hp.le), inv_mul_cancel₀ hp.ne']
  have hortho : Orthonormal ℝ ((↑) : ({u} : Set E) → E) := by
    rw [orthonormal_iff_ite]
    intro i j
    obtain rfl : i = j := Subtype.ext
      ((Set.mem_singleton_iff.mp i.property).trans (Set.mem_singleton_iff.mp j.property).symm)
    rw [ite_eq_left rfl, real_inner_self_eq_norm_sq, Set.mem_singleton_iff.mp i.property, hu, one_pow]
  obtain ⟨w, b, hsub, hb⟩ := hortho.exists_hilbertBasis_extension
  let i : w := ⟨u, hsub (Set.mem_singleton u)⟩
  have hpt : ‖A u‖ ≤ hsNorm A hA := by
    apply le_of_sq_le_sq _ (hsNorm_nonneg A hA)
    rw [varSup_hs_norm_sq_basis b hA]
    have hbi : b i = u := congrFun hb i
    rw [← hbi]
    exact (hl_summable hA b).le_tsum i (fun j _ => sq_nonneg _)
  dsimp only [u] at hpt
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hp.le),
    ← div_eq_inv_mul] at hpt
  exact (div_le_iff₀ hp).mp hpt

/-- Convergence in Hilbert–Schmidt norm implies convergence in operator norm
and convergence of the squared Hilbert–Schmidt norms. -/
theorem varSup_hs_limit (A : E →L[ℝ] E) (B : ℕ → E →L[ℝ] E)
    (hA : IsHilbertSchmidt A) (hB : ∀ r, IsHilbertSchmidt (B r))
    (hd : ∀ r, IsHilbertSchmidt (B r - A))
    (hl : Tendsto (fun r => hsNorm _ (hd r)) atTop (𝓝 0)) :
    Tendsto B atTop (𝓝 A) ∧
      Tendsto (fun r => hsNorm _ (hB r) ^ 2) atTop (𝓝 (hsNorm _ hA ^ 2)) := by
  constructor
  · apply (tendsto_iff_norm_sub_tendsto_zero (f := B) (b := A)).mpr
    exact squeeze_zero (fun r => norm_nonneg (B r - A))
      (fun r => varSup_hs_op_bound _ (hd r)) hl
  · obtain ⟨ι, b, _⟩ := exists_hilbertBasis (𝕜 := ℝ) (E := E)
    have hn {C : E →L[ℝ] E} (hC : IsHilbertSchmidt C) : ‖hlJ b C‖ ^ 2 = hsNorm C hC ^ 2 :=
      (hl_norm_sq hC b).trans (varSup_hs_norm_sq_basis b hC).symm
    have hnorm {C : E →L[ℝ] E} (hC : IsHilbertSchmidt C) : ‖hlJ b C‖ = hsNorm C hC :=
      le_antisymm (le_of_sq_le_sq (hn hC).le (hsNorm_nonneg C hC))
        (le_of_sq_le_sq (hn hC).ge (norm_nonneg _))
    have hconv : Tendsto (fun r => hlJ b (B r)) atTop (𝓝 (hlJ b A)) := by
      apply (tendsto_iff_norm_sub_tendsto_zero (f := fun r => hlJ b (B r)) (b := hlJ b A)).mpr
      simpa only [← hl_sub (hB _) hA b, hnorm (hd _)] using hl
    simpa only [← hn (hB _), ← hn hA] using hconv.norm.pow 2

end RieszChaos.ProofsB
