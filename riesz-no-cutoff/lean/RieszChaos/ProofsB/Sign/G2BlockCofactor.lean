module

public import RieszChaos.ProofsB.S6.Core
public import RieszChaos.ProofsB.S6.Piola
public import RieszChaos.ProofsB.S6.Integration
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# G2: block factorization, cofactor expansion and the regularised adjoint

TeX 1757–1801.  For the relative endpoint map of a block (a pair `i_e, j_e`
or triple), the differential `A₀` is block matrices on the `r` blocks.  On the
good event its diagonal blocks are `1 + o(1)` and the off-diagonal blocks are
small.  The integration by parts uses the vector field
`D_e = ∑_k (A₀⁻¹)_{k e} ∂_k`; in the cofactor expansion every off-diagonal
inverse entry contains a path joining its indices (completing the partial
permutation closes a cycle), and every non-constant determinant term contains
a cycle of off-diagonal entries.

This module provides the finite-dimensional algebra behind these statements:

* `blockEntry`, `blockDiag`, `blockInv`: blocks of a matrix indexed by
  `Fin n × Fin r` (coordinate × block);
* `blockPert A h = (blockDiag A)⁻¹ * A - 1` is block-off-diagonal;
* `A = blockDiag A * (1 + blockPert A h)` and the factorization of `A⁻¹`;
* the cofactor expansion of `(1 + P)⁻¹` via `Matrix.inv_def`;
* `BlockPath` support of off-diagonal adjugate entries (from
  `S6/Core.adjugate_one_add_ne_zero_imp_hasPath`);
* the cycle expansion of `det (1 + P)` and the acyclic corollary.
-/

@[expose] public section

open Matrix Finset BigOperators

namespace RieszChaos.ProofsB.G2

variable {r n : ℕ}

/-- Block `(a,b)` of a matrix indexed by `Fin n × Fin r`: coordinate first,
block second. -/
def blockEntry (A : Matrix (Fin n × Fin r) (Fin n × Fin r) ℝ)
    (a b : Fin r) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => A (i, a) (j, b)

/-- The block-diagonal part of `A`. -/
noncomputable def blockDiag (A : Matrix (Fin n × Fin r) (Fin n × Fin r) ℝ) :
    Matrix (Fin n × Fin r) (Fin n × Fin r) ℝ :=
  Matrix.blockDiagonal (fun a => blockEntry A a a)

@[simp] lemma blockEntry_zero (a b : Fin r) :
    blockEntry (0 : Matrix (Fin n × Fin r) (Fin n × Fin r) ℝ) a b = 0 := rfl

@[simp] lemma blockEntry_one (a b : Fin r) :
    blockEntry (1 : Matrix (Fin n × Fin r) (Fin n × Fin r) ℝ) a b =
      if a = b then 1 else 0 := by
  ext i j
  by_cases hab : a = b
  · subst hab
    simp [blockEntry, Matrix.one_apply]
  · simp [blockEntry, hab]

@[simp] lemma blockEntry_add (A B : Matrix (Fin n × Fin r) (Fin n × Fin r) ℝ)
    (a b : Fin r) :
    blockEntry (A + B) a b = blockEntry A a b + blockEntry B a b := rfl

@[simp] lemma blockEntry_sub (A B : Matrix (Fin n × Fin r) (Fin n × Fin r) ℝ)
    (a b : Fin r) :
    blockEntry (A - B) a b = blockEntry A a b - blockEntry B a b := rfl

lemma blockEntry_mul (A B : Matrix (Fin n × Fin r) (Fin n × Fin r) ℝ)
    (a b : Fin r) :
    blockEntry (A * B) a b = ∑ c : Fin r, blockEntry A a c * blockEntry B c b := by
  ext i j
  simp only [blockEntry, Matrix.mul_apply]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp [blockEntry, Matrix.sum_apply, Matrix.mul_apply]

@[simp] lemma blockEntry_blockDiag (A : Matrix (Fin n × Fin r) (Fin n × Fin r) ℝ)
    (a b : Fin r) :
    blockEntry (blockDiag A) a b = if a = b then blockEntry A a a else 0 := by
  ext i j
  by_cases hab : a = b
  · subst hab
    simp [blockDiag, blockEntry, Matrix.blockDiagonal_apply]
  · simp [blockDiag, blockEntry, Matrix.blockDiagonal_apply, hab]

lemma blockDiag_apply (A : Matrix (Fin n × Fin r) (Fin n × Fin r) ℝ)
    (i : Fin n) (a : Fin r) (j : Fin n) (b : Fin r) :
    blockDiag A (i, a) (j, b) = if a = b then blockEntry A a a i j else 0 := by
  simp [blockDiag, blockEntry, Matrix.blockDiagonal_apply]

/-- The block-diagonal matrix of the inverses of the diagonal blocks. -/
noncomputable def blockInv (A : Matrix (Fin n × Fin r) (Fin n × Fin r) ℝ)
    (_h : ∀ a : Fin r, (blockEntry A a a).det ≠ 0) :
    Matrix (Fin n × Fin r) (Fin n × Fin r) ℝ :=
  Matrix.blockDiagonal (fun a => (blockEntry A a a)⁻¹)

@[simp] lemma blockEntry_blockInv (A : Matrix (Fin n × Fin r) (Fin n × Fin r) ℝ)
    (h : ∀ a : Fin r, (blockEntry A a a).det ≠ 0) (a b : Fin r) :
    blockEntry (blockInv A h) a b =
      if a = b then (blockEntry A a a)⁻¹ else 0 := by
  ext i j
  by_cases hab : a = b
  · subst hab
    simp [blockInv, blockEntry, Matrix.blockDiagonal_apply]
  · simp [blockInv, blockEntry, Matrix.blockDiagonal_apply, hab]

lemma blockInv_mul_blockEntry_diag (A : Matrix (Fin n × Fin r) (Fin n × Fin r) ℝ)
    (h : ∀ a : Fin r, (blockEntry A a a).det ≠ 0) (a : Fin r) :
    (blockEntry A a a)⁻¹ * blockEntry A a a = 1 := by
  have hunit : IsUnit (blockEntry A a a).det :=
    isUnit_iff_ne_zero.mpr (h a)
  exact Matrix.nonsing_inv_mul _ hunit

lemma blockEntry_mul_blockInv_diag (A : Matrix (Fin n × Fin r) (Fin n × Fin r) ℝ)
    (h : ∀ a : Fin r, (blockEntry A a a).det ≠ 0) (a : Fin r) :
    blockEntry A a a * (blockEntry A a a)⁻¹ = 1 := by
  have hunit : IsUnit (blockEntry A a a).det :=
    isUnit_iff_ne_zero.mpr (h a)
  exact Matrix.mul_nonsing_inv _ hunit

lemma blockDiag_mul_blockInv (A : Matrix (Fin n × Fin r) (Fin n × Fin r) ℝ)
    (h : ∀ a : Fin r, (blockEntry A a a).det ≠ 0) :
    blockDiag A * blockInv A h = 1 := by
  rw [blockDiag, blockInv, ← Matrix.blockDiagonal_mul]
  have hfun : (fun a : Fin r => blockEntry A a a * (blockEntry A a a)⁻¹) = fun _ => 1 := by
    funext a
    exact blockEntry_mul_blockInv_diag A h a
  rw [hfun]
  have hone : (fun _ : Fin r => (1 : Matrix (Fin n) (Fin n) ℝ)) = 1 := rfl
  rw [hone, Matrix.blockDiagonal_one]

lemma blockInv_mul_blockDiag (A : Matrix (Fin n × Fin r) (Fin n × Fin r) ℝ)
    (h : ∀ a : Fin r, (blockEntry A a a).det ≠ 0) :
    blockInv A h * blockDiag A = 1 := by
  rw [blockDiag, blockInv, ← Matrix.blockDiagonal_mul]
  have hfun : (fun a : Fin r => (blockEntry A a a)⁻¹ * blockEntry A a a) = fun _ => 1 := by
    funext a
    exact blockInv_mul_blockEntry_diag A h a
  rw [hfun]
  have hone : (fun _ : Fin r => (1 : Matrix (Fin n) (Fin n) ℝ)) = 1 := rfl
  rw [hone, Matrix.blockDiagonal_one]

lemma blockDiag_det_ne_zero (A : Matrix (Fin n × Fin r) (Fin n × Fin r) ℝ)
    (h : ∀ a : Fin r, (blockEntry A a a).det ≠ 0) :
    (blockDiag A).det ≠ 0 := by
  rw [blockDiag, Matrix.det_blockDiagonal]
  exact Finset.prod_ne_zero_iff.mpr (fun a _ => h a)

lemma blockInv_eq_inv (A : Matrix (Fin n × Fin r) (Fin n × Fin r) ℝ)
    (h : ∀ a : Fin r, (blockEntry A a a).det ≠ 0) :
    (blockDiag A)⁻¹ = blockInv A h :=
  Matrix.inv_eq_right_inv (blockDiag_mul_blockInv A h)

/-- The off-diagonal perturbation `P = (blockDiag A)⁻¹ A - 1`. -/
noncomputable def blockPert (A : Matrix (Fin n × Fin r) (Fin n × Fin r) ℝ)
    (h : ∀ a : Fin r, (blockEntry A a a).det ≠ 0) :
    Matrix (Fin n × Fin r) (Fin n × Fin r) ℝ :=
  blockInv A h * A - 1

lemma blockPert_diag (A : Matrix (Fin n × Fin r) (Fin n × Fin r) ℝ)
    (h : ∀ a : Fin r, (blockEntry A a a).det ≠ 0) (a : Fin r) :
    blockEntry (blockPert A h) a a = 0 := by
  simp only [blockPert, blockEntry_sub, blockEntry_mul, blockEntry_one]
  simp only [ite_true]
  rw [Finset.sum_eq_single a]
  · rw [blockEntry_blockInv]
    simp only [ite_true]
    exact sub_eq_zero.mpr (blockInv_mul_blockEntry_diag A h a)
  · intro c _ hca
    rw [blockEntry_blockInv]
    have hac : a ≠ c := Ne.symm hca
    simp [hac]
  · intro ha
    exact (ha (Finset.mem_univ a)).elim

/-- A matrix is block-off-diagonal if all its diagonal blocks vanish. -/
def OffBlockDiag (P : Matrix (Fin n × Fin r) (Fin n × Fin r) ℝ) : Prop :=
  ∀ a : Fin r, blockEntry P a a = 0

lemma blockPert_offBlockDiag (A : Matrix (Fin n × Fin r) (Fin n × Fin r) ℝ)
    (h : ∀ a : Fin r, (blockEntry A a a).det ≠ 0) :
    OffBlockDiag (blockPert A h) :=
  blockPert_diag A h

/-- Factorization `A = blockDiag A * (1 + blockPert A h)`. -/
lemma factor_eq (A : Matrix (Fin n × Fin r) (Fin n × Fin r) ℝ)
    (h : ∀ a : Fin r, (blockEntry A a a).det ≠ 0) :
    A = blockDiag A * (1 + blockPert A h) := by
  have hB : blockDiag A * blockInv A h = 1 := blockDiag_mul_blockInv A h
  calc A = (blockDiag A * blockInv A h) * A := by rw [hB, Matrix.one_mul]
    _ = blockDiag A * (blockInv A h * A) := by rw [Matrix.mul_assoc]
    _ = blockDiag A * (1 + (blockInv A h * A - 1)) := by
          congr 1
          abel
    _ = blockDiag A * (1 + blockPert A h) := rfl

lemma one_add_pert_det_ne_zero (A : Matrix (Fin n × Fin r) (Fin n × Fin r) ℝ)
    (h : ∀ a : Fin r, (blockEntry A a a).det ≠ 0) (hA : A.det ≠ 0) :
    (1 + blockPert A h).det ≠ 0 := by
  have hfac := congrArg Matrix.det (factor_eq A h)
  rw [Matrix.det_mul] at hfac
  have hB := blockDiag_det_ne_zero A h
  intro h0
  apply hA
  rw [hfac, h0, mul_zero]

/-- Factorization of the inverse: `A⁻¹ = (1 + P)⁻¹ * blockInv A`. -/
lemma inv_eq_one_add_pert_inv_mul (A : Matrix (Fin n × Fin r) (Fin n × Fin r) ℝ)
    (h : ∀ a : Fin r, (blockEntry A a a).det ≠ 0) (hA : A.det ≠ 0) :
    A⁻¹ = (1 + blockPert A h)⁻¹ * blockInv A h := by
  have hP := one_add_pert_det_ne_zero A h hA
  have h1 : (1 + blockPert A h) * (1 + blockPert A h)⁻¹ = 1 := by
    have hunit : IsUnit (1 + blockPert A h).det := isUnit_iff_ne_zero.mpr hP
    exact Matrix.mul_nonsing_inv _ hunit
  have hB : blockDiag A * blockInv A h = 1 := blockDiag_mul_blockInv A h
  apply Matrix.inv_eq_right_inv
  calc A * ((1 + blockPert A h)⁻¹ * blockInv A h)
      = (blockDiag A * (1 + blockPert A h)) *
          ((1 + blockPert A h)⁻¹ * blockInv A h) := by
          exact congrArg (fun M => M * ((1 + blockPert A h)⁻¹ * blockInv A h))
            (factor_eq A h)
    _ = blockDiag A * ((1 + blockPert A h) * (1 + blockPert A h)⁻¹) * blockInv A h := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
    _ = blockDiag A * blockInv A h := by rw [h1, Matrix.mul_one]
    _ = 1 := hB

/-- Cofactor expansion of the inverse of `1 + P`. -/
lemma one_add_pert_inv_apply (A : Matrix (Fin n × Fin r) (Fin n × Fin r) ℝ)
    (h : ∀ a : Fin r, (blockEntry A a a).det ≠ 0)
    (i j : Fin n × Fin r) :
    (1 + blockPert A h)⁻¹ i j =
      (Ring.inverse (1 + blockPert A h).det) * (1 + blockPert A h).adjugate i j := by
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul]

/-! ## Block path support of the adjugate -/

/-- A directed path in the block graph of `P`: a nonempty chain of blocks
`a = b₀, …, b_l = b` with nonzero block entries `P (b_{t+1}) (b_t)`. -/
inductive BlockPath (P : Matrix (Fin n × Fin r) (Fin n × Fin r) ℝ) :
    Fin r → Fin r → Prop
  | of_block {a b : Fin r} {i j : Fin n}
      (h : blockEntry P b a j i ≠ 0) : BlockPath P a b
  | snoc {a b c : Fin r} (hpath : BlockPath P a b) {i j : Fin n}
      (h : blockEntry P c b j i ≠ 0) : BlockPath P a c

lemma blockPath_of_hasPath (P : Matrix (Fin n × Fin r) (Fin n × Fin r) ℝ)
    {x y : Fin n × Fin r} (h : RieszChaos.ProofsB.S6.HasPath P x y) :
    BlockPath P x.2 y.2 := by
  induction h with
  | of_edge h => exact BlockPath.of_block h
  | snoc _ h ih => exact BlockPath.snoc ih h

/-- If an adjugate entry between two distinct blocks is nonzero, then there
is a block path joining the two blocks. -/
theorem adjugate_blockPath (P : Matrix (Fin n × Fin r) (Fin n × Fin r) ℝ)
    {i j : Fin n × Fin r} (hblock : i.2 ≠ j.2)
    (h : (1 + P).adjugate i j ≠ 0) : BlockPath P j.2 i.2 := by
  have hij : i ≠ j := by
    intro heq
    exact hblock (by rw [heq])
  exact blockPath_of_hasPath P
    (RieszChaos.ProofsB.S6.adjugate_one_add_ne_zero_imp_hasPath hij h)


/-! ## Cofactor expansion of the inverse; off-diagonal block support -/

lemma blockEntry_inv_eq (A : Matrix (Fin n × Fin r) (Fin n × Fin r) ℝ)
    (h : ∀ a : Fin r, (blockEntry A a a).det ≠ 0) (hA : A.det ≠ 0)
    (a b : Fin r) :
    blockEntry A⁻¹ a b =
      ∑ c : Fin r, (blockEntry (1 + blockPert A h)⁻¹ a c) * (blockEntry (blockInv A h) c b) := by
  rw [inv_eq_one_add_pert_inv_mul A h hA, blockEntry_mul]

/-- If there is no block path from `b` to `a`, then the `(a,b)` block of
`(1 + blockPert A)⁻¹` vanishes (cofactor expansion and path support). -/
lemma one_add_pert_inv_block_eq_zero (A : Matrix (Fin n × Fin r) (Fin n × Fin r) ℝ)
    (h : ∀ a : Fin r, (blockEntry A a a).det ≠ 0) (_hA : A.det ≠ 0)
    {a b : Fin r} (hab : a ≠ b)
    (hno : ¬ BlockPath (blockPert A h) b a) :
    blockEntry (1 + blockPert A h)⁻¹ a b = 0 := by
  ext i j
  change (1 + blockPert A h)⁻¹ (i, a) (j, b) = 0
  rw [one_add_pert_inv_apply A h (i, a) (j, b)]
  have hadj : (1 + blockPert A h).adjugate (i, a) (j, b) = 0 := by
    by_contra hne
    exact hno (adjugate_blockPath (blockPert A h) hab hne)
  rw [hadj, mul_zero]

/-- Off-diagonal blocks of `A⁻¹` are supported on block paths of the
off-diagonal perturbation `P = (blockDiag A)⁻¹ A - 1`. -/
theorem inv_block_eq_zero_of_not_blockPath
    (A : Matrix (Fin n × Fin r) (Fin n × Fin r) ℝ)
    (h : ∀ a : Fin r, (blockEntry A a a).det ≠ 0) (hA : A.det ≠ 0)
    {a b : Fin r} (hab : a ≠ b)
    (hno : ¬ BlockPath (blockPert A h) b a) :
    blockEntry A⁻¹ a b = 0 := by
  ext i j
  rw [blockEntry_inv_eq A h hA a b]
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun c _ => ?_
  by_cases hcb : c = b
  · subst hcb
    have hzero := one_add_pert_inv_block_eq_zero A h hA hab hno
    rw [show blockEntry (1 + blockPert A h)⁻¹ a c = 0 from hzero]
    simp
  · have hc : blockEntry (blockInv A h) c b = 0 := by
      ext k l
      simp [blockEntry_blockInv, hcb]
    rw [hc]
    simp



end RieszChaos.ProofsB.G2
