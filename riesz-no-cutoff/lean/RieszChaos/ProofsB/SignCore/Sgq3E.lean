module

public import RieszChaos.ProofsB.SignCore.Sgq3D

/-! # Q3 (prefix `sgq3e_`): splitting of the cancellation sum and the density term. -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set

variable {ι κ P : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {U : P → Set (ι × κ → ℝ)} {W : P → Finset ι → (ι × κ → ℝ) → ℝ}
variable {β : P → ℝ} {A : P → (ι × κ → ℝ) → Matrix (ι × κ) (ι × κ) ℝ}
variable {l : P → (ι × κ → ℝ) → ℝ} {M : ℕ}

/-- Splitting of a double sum over the block `f` and the other blocks. -/
theorem sgq3e_split2 (f : ι) (T : ι × κ → ι × κ → ℝ) :
    ∑ i, ∑ j, T i j = ∑ i0, (∑ j0, T (f, i0) (f, j0)
        + ∑ k ∈ Finset.univ.erase f, ∑ c, T (f, i0) (k, c))
      + ∑ k ∈ Finset.univ.erase f, ∑ c, ∑ j, T (k, c) j := by
  rw [sgq3b_split f (fun i => ∑ j, T i j)]
  congr 1
  refine Finset.sum_congr rfl (fun i0 _ => ?_)
  rw [sgq3b_split f (T (f, i0))]

/-- Splitting of the triple sum: the all-block part and the rest. -/
theorem sgq3e_decomp (f : ι) (T : ι × κ → ι × κ → ι × κ → ℝ) :
    ∑ b, ∑ i, ∑ j, T b i j
      = ∑ a, ∑ i0, ∑ j0, T (f, a) (f, i0) (f, j0)
        + ∑ a, (∑ i0, ∑ k ∈ Finset.univ.erase f, ∑ c, T (f, a) (f, i0) (k, c)
            + ∑ k ∈ Finset.univ.erase f, ∑ c, ∑ j, T (f, a) (k, c) j)
        + ∑ k ∈ Finset.univ.erase f, ∑ c, ∑ i, ∑ j, T (k, c) i j := by
  rw [sgq3b_split f (fun b => ∑ i, ∑ j, T b i j)]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [sgq3e_split2 f (T (f, a))]
  simp only [Finset.sum_add_distrib]
  ring

/-- The density term `(A⁻¹)_{ce} ∂_c l` is good. -/
theorem sgq3e_dens (w : SgqWeight U W) (d : SgqData M U W β A l) {m : ℕ} (hm : m ≤ M)
    {f : ι} (e0 : κ) (c : ι × κ) :
    SgqGood β U W f m (fun p x => (A p x)⁻¹ c (f, e0) * sgqPd c (l p) x) := by
  have hB := sgq_inv w d m hm c (f, e0)
  have hD : SgqCl U W β m {c.1} (fun p => sgqPd c (l p)) := d.density m hm c
  have P := sgq_mul w (b₁ := fun _ => 1) (b₂ := β) (fun _ => zero_le_one)
    (fun p => (d.beta p).1) (E₁ := {c.1, f}) (E₂ := {c.1}) ⟨c.1, by simp⟩ hB hD
  by_cases hcf : c.1 = f
  · refine sgq3a_good_of_two w (f := f) (E := {c.1, f} ∪ {c.1}) (by simp [hcf])
      (fun p => mul_nonneg zero_le_one ((d.beta p).1)) (fun p => by simpa using (d.beta p).2) P
  · exact sgq3a_good_of_one w (f := f) (k := c.1) (by simp) (by simp) hcf
      (fun p => mul_nonneg zero_le_one ((d.beta p).1)) (fun p => by simpa using (d.beta p).2) P

end RieszChaos.ProofsB
