module

public import RieszChaos.ProofsB.SignCore.Sgq3E

/-! # Q3. The zero-order term of the adjoint (prefix `sgq3_`). -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set

variable {ι κ P : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {U : P → Set (ι × κ → ℝ)} {W : P → Finset ι → (ι × κ → ℝ) → ℝ}
variable {β : P → ℝ} {A : P → (ι × κ → ℝ) → Matrix (ι × κ) (ι × κ) ℝ}
variable {l : P → (ι × κ → ℝ) → ℝ} {M : ℕ}

/-- A summand of the cancellation sum: `(A⁻¹)_{ij} ∂_b A_{ji} (A⁻¹)_{be}`. -/
noncomputable def sgq3_tf (A : P → (ι × κ → ℝ) → Matrix (ι × κ) (ι × κ) ℝ)
    (e b i j : ι × κ) (p : P) (x : ι × κ → ℝ) : ℝ :=
  (A p x)⁻¹ i j * sgqPd b (fun y => A p y j i) x * (A p x)⁻¹ b e

/-- Q3. The zero-order term of the adjoint: the own block pays `β`, the rest is joined
to another block. -/
theorem sgq_coeff (w : SgqWeight U W) (d : SgqData M U W β A l) (m : ℕ) (hm : m + 1 ≤ M)
    (e : ι × κ) :
    ∃ (c₀ : P → (ι × κ → ℝ) → ℝ) (c₁ : ι → P → (ι × κ → ℝ) → ℝ),
      SgqCl U W β m {e.1} c₀ ∧ (∀ k, k ≠ e.1 → SgqCl U W (fun _ => 1) m {e.1, k} (c₁ k)) ∧
      ∀ p, ∀ x ∈ U p, (∑ c, sgqPd c (fun y => (A p y)⁻¹ c e) x)
          + ∑ c, (A p x)⁻¹ c e * sgqPd c (l p) x
        = c₀ p x + ∑ k ∈ Finset.univ.erase e.1, c₁ k p x := by
  obtain ⟨f, e0⟩ := e
  have hm' : m ≤ M := by omega
  have hm1 : m + 1 ≤ M := hm
  have hβ0 : ∀ p, 0 ≤ β p := fun p => (d.beta p).1
  have hβ1 : ∀ p, β p ≤ 1 := fun p => (d.beta p).2
  -- the density term
  have Ldens : SgqGood β U W f m (fun p x => ∑ c, (A p x)⁻¹ c (f, e0) * sgqPd c (l p) x) :=
    sgq3a_good_sum w (fun c _ => sgq3e_dens w d hm' e0 c)
  -- the triple sum, split by blocks
  have hff : SgqGood β U W f m (fun p x => ∑ a, ∑ i0, ∑ j0,
      sgq3_tf A (f, e0) (f, a) (f, i0) (f, j0) p x) :=
    sgq3a_good_sum w (fun a _ => sgq3d_ff w d hm1 e0 a)
  have hBC : ∀ a : κ, SgqGood β U W f m (fun p x =>
      (∑ i0, ∑ k ∈ Finset.univ.erase f, ∑ c, sgq3_tf A (f, e0) (f, a) (f, i0) (k, c) p x)
      + ∑ k ∈ Finset.univ.erase f, ∑ c, ∑ j, sgq3_tf A (f, e0) (f, a) (k, c) j p x) := by
    intro a
    refine sgq3a_good_add w ?_ ?_
    · refine sgq3a_good_sum w (fun i0 _ => sgq3a_good_sum w (fun k hk =>
        sgq3a_good_sum w (fun c _ => sgq3c_tgood w d hm1 e0 (f, a) (f, i0) (k, c) k
          (Or.inr (Or.inr rfl)) (Finset.ne_of_mem_erase hk))))
    · refine sgq3a_good_sum w (fun k hk => sgq3a_good_sum w (fun c _ =>
        sgq3a_good_sum w (fun j _ => sgq3c_tgood w d hm1 e0 (f, a) (k, c) j k
          (Or.inr (Or.inl rfl)) (Finset.ne_of_mem_erase hk))))
  have hG3 : SgqGood β U W f m (fun p x =>
      ∑ k ∈ Finset.univ.erase f, ∑ c, ∑ i, ∑ j, sgq3_tf A (f, e0) (k, c) i j p x) := by
    refine sgq3a_good_sum w (fun k hk => sgq3a_good_sum w (fun c _ =>
      sgq3a_good_sum w (fun i _ => sgq3a_good_sum w (fun j _ =>
        sgq3c_tgood w d hm1 e0 (k, c) i j k (Or.inl rfl) (Finset.ne_of_mem_erase hk)))))
  have hBCs : SgqGood β U W f m (fun p x => ∑ a, ((∑ i0, ∑ k ∈ Finset.univ.erase f, ∑ c,
      sgq3_tf A (f, e0) (f, a) (f, i0) (k, c) p x)
      + ∑ k ∈ Finset.univ.erase f, ∑ c, ∑ j, sgq3_tf A (f, e0) (f, a) (k, c) j p x)) :=
    sgq3a_good_sum w (g := fun a p x => (∑ i0, ∑ k ∈ Finset.univ.erase f, ∑ c,
      sgq3_tf A (f, e0) (f, a) (f, i0) (k, c) p x)
      + ∑ k ∈ Finset.univ.erase f, ∑ c, ∑ j, sgq3_tf A (f, e0) (f, a) (k, c) j p x)
      (fun a _ => hBC a)
  have hall := sgq3a_good_add w (sgq3a_good_add w hff hBCs) hG3
  have hfull : SgqGood β U W f m (fun p x => ∑ b, ∑ i, ∑ j, sgq3_tf A (f, e0) b i j p x) :=
    sgq3a_good_congr hall (fun p x _ => (sgq3e_decomp f (fun b i j => sgq3_tf A (f, e0) b i j p x)).symm)
  -- the derivative of the column, pointwise on `U`
  have hLpt : ∀ p, ∀ x ∈ U p, (∑ c, sgqPd c (fun y => (A p y)⁻¹ c (f, e0)) x)
      = -∑ b, ∑ i, ∑ j, sgq3_tf A (f, e0) b i j p x := by
    intro p x hx
    have hA_cont : ∀ a b, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => A p y a b) (U p) :=
      fun a b => (d.entry 0 (Nat.zero_le _) a b).1 p
    have hdet : ∀ y ∈ U p, (A p y).det ≠ 0 := fun y hy => isUnit_iff_ne_zero.1 (d.det p y hy)
    calc (∑ c, sgqPd c (fun y => (A p y)⁻¹ c (f, e0)) x)
        = ∑ c, -∑ a, ∑ b, (A p x)⁻¹ c a * sgqPd c (fun y => A p y a b) x * (A p x)⁻¹ b (f, e0) :=
          Finset.sum_congr rfl (fun c _ => sgq2_deriv (w.isOpen p) hA_cont hdet hx c c (f, e0))
      _ = ∑ c, -∑ a, ∑ b, (A p x)⁻¹ c a * sgqPd b (fun y => A p y a c) x * (A p x)⁻¹ b (f, e0) :=
          Finset.sum_congr rfl (fun c _ => by
            congr 1
            exact Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => by
              rw [d.symm p x hx a b c])))
      _ = -∑ c, ∑ a, ∑ b, (A p x)⁻¹ c a * sgqPd b (fun y => A p y a c) x * (A p x)⁻¹ b (f, e0) :=
          by rw [Finset.sum_neg_distrib]
      _ = -∑ c, ∑ b, ∑ a, (A p x)⁻¹ c a * sgqPd b (fun y => A p y a c) x * (A p x)⁻¹ b (f, e0) := by
          congr 1
          exact Finset.sum_congr rfl (fun c _ => Finset.sum_comm)
      _ = -∑ b, ∑ c, ∑ a, (A p x)⁻¹ c a * sgqPd b (fun y => A p y a c) x * (A p x)⁻¹ b (f, e0) := by
          congr 1
          exact Finset.sum_comm
      _ = -∑ b, ∑ i, ∑ j, sgq3_tf A (f, e0) b i j p x := rfl
  have hTot := sgq3a_good_add w (sgq3a_good_const w (-1) hfull) Ldens
  have hgoal : SgqGood β U W f m (fun p x => (∑ c, sgqPd c (fun y => (A p y)⁻¹ c (f, e0)) x)
      + ∑ c, (A p x)⁻¹ c (f, e0) * sgqPd c (l p) x) :=
    sgq3a_good_congr hTot (fun p x hx => by rw [hLpt p x hx]; ring)
  exact hgoal

end RieszChaos.ProofsB
