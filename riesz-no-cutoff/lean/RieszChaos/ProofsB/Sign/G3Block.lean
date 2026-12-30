module

public import RieszChaos.ProofsB.S6.Core
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# G3: block factorization and cofactor/path expansion

This module formalises the algebraic part of `PLAN-SIGN` G3 (TeX 1750–1805):
the block decomposition of the Jacobian `A₀` at an isolated block
configuration, the factorization `A₀ = D (1 + P)` with `D` block diagonal
and `P` block off-diagonal, the cofactor expansion of the inverse (every
off-diagonal entry contains a block path) and the cycle expansion of
`det (1 + P)` (all nonconstant permutation terms contain block cycles).
-/

@[expose] public section

open Matrix Finset
open scoped BigOperators Matrix

namespace RieszChaos.ProofsB.S6

/-! ## Block matrices with index `Fin m × Fin r` -/

/-- The `(e,f)` block of a matrix indexed by coordinate and block,
with the coordinate first so that Mathlib's `blockDiagonal` applies. -/
def blockPart {m r : ℕ} (A : Matrix (Fin m × Fin r) (Fin m × Fin r) ℝ)
    (e f : Fin r) : Matrix (Fin m) (Fin m) ℝ :=
  fun a b => A (a, e) (b, f)

/-- A matrix has zero diagonal blocks. -/
def BlockZeroDiag {m r : ℕ} (P : Matrix (Fin m × Fin r) (Fin m × Fin r) ℝ) : Prop :=
  ∀ e : Fin r, blockPart P e e = 0

/-- A matrix has zero off-diagonal blocks. -/
def BlockDiagOff {m r : ℕ} (D : Matrix (Fin m × Fin r) (Fin m × Fin r) ℝ) : Prop :=
  ∀ e f : Fin r, e ≠ f → blockPart D e f = 0

lemma blockPart_zero {m r : ℕ} (e f : Fin r) :
    blockPart (0 : Matrix (Fin m × Fin r) (Fin m × Fin r) ℝ) e f = 0 := rfl

lemma blockPart_add {m r : ℕ} (A B : Matrix (Fin m × Fin r) (Fin m × Fin r) ℝ)
    (e f : Fin r) :
    blockPart (A + B) e f = blockPart A e f + blockPart B e f := rfl

lemma blockPart_mul {m r : ℕ} (A B : Matrix (Fin m × Fin r) (Fin m × Fin r) ℝ)
    (e f : Fin r) :
    blockPart (A * B) e f = ∑ g : Fin r, blockPart A e g * blockPart B g f := by
  ext a b
  simp only [blockPart, Matrix.mul_apply, Matrix.sum_apply]
  rw [Fintype.sum_prod_type, Finset.sum_comm]

lemma blockPart_one {m r : ℕ} (e f : Fin r) :
    blockPart (1 : Matrix (Fin m × Fin r) (Fin m × Fin r) ℝ) e f =
      if e = f then 1 else 0 := by
  ext a b
  by_cases h : e = f
  · subst h
    simp [blockPart, Matrix.one_apply]
  · simp [blockPart, Matrix.one_apply, h]

lemma blockPart_blockDiagonal {m r : ℕ} (M : Fin r → Matrix (Fin m) (Fin m) ℝ)
    (e f : Fin r) :
    blockPart (Matrix.blockDiagonal M) e f = if e = f then M e else 0 := by
  ext a b
  by_cases h : e = f
  · subst h
    simp [blockPart, Matrix.blockDiagonal_apply]
  · simp [blockPart, Matrix.blockDiagonal_apply, h]

lemma blockPart_eq_zero_iff {m r : ℕ} {A : Matrix (Fin m × Fin r) (Fin m × Fin r) ℝ}
    {e f : Fin r} :
    blockPart A e f = 0 ↔ ∀ a b : Fin m, A (a, e) (b, f) = 0 := by
  constructor
  · intro h a b
    exact congrFun (congrFun h a) b
  · intro h
    ext a b
    exact h a b

/-! ## Paths and cycles in the block graph -/

/-- There is a nonzero entry in block `(e,f)`. -/
def BlockEdge {m r : ℕ} (A : Matrix (Fin m × Fin r) (Fin m × Fin r) ℝ)
    (e f : Fin r) : Prop :=
  blockPart A e f ≠ 0

/-- A directed block path from `f` to `e` using nonzero blocks of `A`,
matching the orientation of `S6.HasPath`: an edge `BlockEdge A e f`
steps from `f` to `e`. -/
inductive BlockPath {m r : ℕ} (A : Matrix (Fin m × Fin r) (Fin m × Fin r) ℝ) :
    Fin r → Fin r → Prop where
  | of_edge {f e : Fin r} (h : BlockEdge A e f) : BlockPath A f e
  | snoc {a b c : Fin r} (hpath : BlockPath A a b) (h : BlockEdge A c b) :
      BlockPath A a c

/-- A closed directed block walk (a block cycle) in `A`. -/
def BlockCycle {m r : ℕ} (A : Matrix (Fin m × Fin r) (Fin m × Fin r) ℝ) : Prop :=
  ∃ (l : ℕ) (_ : 1 ≤ l) (v : Fin (l + 1) → Fin r),
    v 0 = v (Fin.last l) ∧
      ∀ t : Fin l, BlockEdge A (v t.succ) (v t.castSucc)

lemma blockEdge_of_entry_ne_zero {m r : ℕ}
    {P : Matrix (Fin m × Fin r) (Fin m × Fin r) ℝ} {x y : Fin m × Fin r}
    (h : P y x ≠ 0) : BlockEdge P y.2 x.2 := by
  intro hzero
  apply h
  have := congrFun (congrFun hzero y.1) x.1
  simpa [blockPart] using this

/-- Map a scalar `HasPath` through the block projection. -/
lemma blockPath_of_hasPath {m r : ℕ} {P : Matrix (Fin m × Fin r) (Fin m × Fin r) ℝ}
    {x y : Fin m × Fin r} (h : HasPath P x y) :
    BlockPath P x.2 y.2 := by
  induction h with
  | of_edge hedge =>
      exact BlockPath.of_edge (blockEdge_of_entry_ne_zero hedge)
  | snoc hpath hedge ih =>
      exact BlockPath.snoc ih (blockEdge_of_entry_ne_zero hedge)

/-! ## Factorization `A = D (1 + P)` -/

/-- The off-diagonal factor `P` with blocks
`P_{ef} = (A_{ee})⁻¹ A_{ef}` for `e ≠ f`, and `P_{ee} = 0`. -/
noncomputable def blockFactorP {m r : ℕ}
    (A : Matrix (Fin m × Fin r) (Fin m × Fin r) ℝ) :
    Matrix (Fin m × Fin r) (Fin m × Fin r) ℝ :=
  fun (a, e) (b, f) =>
    if e = f then 0 else ((blockPart A e e)⁻¹ * blockPart A e f) a b

lemma blockFactorP_zeroDiag {m r : ℕ}
    (A : Matrix (Fin m × Fin r) (Fin m × Fin r) ℝ) :
    BlockZeroDiag (blockFactorP A) := by
  intro e
  ext a b
  simp [blockPart, blockFactorP]

lemma blockPart_one_add_blockFactorP {m r : ℕ}
    (A : Matrix (Fin m × Fin r) (Fin m × Fin r) ℝ) (e f : Fin r) :
    blockPart (1 + blockFactorP A) e f =
      if e = f then (1 : Matrix (Fin m) (Fin m) ℝ)
      else (blockPart A e e)⁻¹ * blockPart A e f := by
  by_cases h : e = f
  · subst h
    ext a b
    simp [blockPart, blockFactorP, Matrix.one_apply]
  · ext a b
    simp [blockPart, blockFactorP, h]

/-- Block factorization of `A` when its diagonal blocks are invertible. -/
theorem blockFactor_eq {m r : ℕ}
    (A : Matrix (Fin m × Fin r) (Fin m × Fin r) ℝ)
    (hdiag : ∀ e, (blockPart A e e).det ≠ 0) :
    Matrix.blockDiagonal (fun e => blockPart A e e) * (1 + blockFactorP A) = A := by
  have hblock : ∀ e f : Fin r,
      blockPart (Matrix.blockDiagonal (fun e => blockPart A e e) *
        (1 + blockFactorP A)) e f = blockPart A e f := by
    intro e f
    rw [blockPart_mul]
    have hterm : ∀ g : Fin r,
        blockPart (Matrix.blockDiagonal (fun e => blockPart A e e)) e g *
          blockPart (1 + blockFactorP A) g f =
          if g = e then blockPart A e e * blockPart (1 + blockFactorP A) e f else 0 := by
      intro g
      rw [blockPart_blockDiagonal]
      by_cases h : g = e
      · subst h
        simp only [↓reduceIte]
      · have h' : ¬ e = g := fun hh => h hh.symm
        simp only [if_neg h', if_neg h, zero_mul]
    simp_rw [hterm]
    rw [Finset.sum_eq_single e]
    · rw [if_pos rfl]
      by_cases hef : e = f
      · subst hef
        rw [blockPart_one_add_blockFactorP A e e, if_pos rfl, mul_one]
      · rw [blockPart_one_add_blockFactorP A e f, if_neg hef]
        have hunit : IsUnit (blockPart A e e).det :=
          isUnit_iff_ne_zero.mpr (hdiag e)
        rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv (blockPart A e e) hunit,
          Matrix.one_mul]
    · intro g _ hge
      rw [if_neg hge]
    · intro h
      exact (h (Finset.mem_univ e)).elim
  ext x y
  rcases x with ⟨a, e⟩
  rcases y with ⟨b, f⟩
  exact congrFun (congrFun (hblock e f) a) b

/-! ## Inverse factorization and cofactor/path expansion -/

/-- Diagonal inverse blocks `D⁻¹`. -/
noncomputable def blockDiagInv {m r : ℕ}
    (A : Matrix (Fin m × Fin r) (Fin m × Fin r) ℝ) :
    Matrix (Fin m × Fin r) (Fin m × Fin r) ℝ :=
  Matrix.blockDiagonal (fun e => (blockPart A e e)⁻¹)

lemma blockDiag_mul_blockDiagInv {m r : ℕ}
    (A : Matrix (Fin m × Fin r) (Fin m × Fin r) ℝ)
    (hdiag : ∀ e, (blockPart A e e).det ≠ 0) :
    Matrix.blockDiagonal (fun e => blockPart A e e) * blockDiagInv A = 1 := by
  have hunit : ∀ e, IsUnit (blockPart A e e).det := fun e => isUnit_iff_ne_zero.mpr (hdiag e)
  have hmul : (fun e => blockPart A e e * (blockPart A e e)⁻¹) = fun _ => 1 := by
    funext e
    exact Matrix.mul_nonsing_inv (blockPart A e e) (hunit e)
  unfold blockDiagInv
  rw [← Matrix.blockDiagonal_mul, hmul]
  change Matrix.blockDiagonal (1 : Fin r → Matrix (Fin m) (Fin m) ℝ) = 1
  exact Matrix.blockDiagonal_one

lemma blockDiagInv_mul_blockDiag {m r : ℕ}
    (A : Matrix (Fin m × Fin r) (Fin m × Fin r) ℝ)
    (hdiag : ∀ e, (blockPart A e e).det ≠ 0) :
    blockDiagInv A * Matrix.blockDiagonal (fun e => blockPart A e e) = 1 := by
  have hunit : ∀ e, IsUnit (blockPart A e e).det := fun e => isUnit_iff_ne_zero.mpr (hdiag e)
  have hmul : (fun e => (blockPart A e e)⁻¹ * blockPart A e e) = fun _ => 1 := by
    funext e
    exact Matrix.nonsing_inv_mul (blockPart A e e) (hunit e)
  unfold blockDiagInv
  rw [← Matrix.blockDiagonal_mul, hmul]
  change Matrix.blockDiagonal (1 : Fin r → Matrix (Fin m) (Fin m) ℝ) = 1
  exact Matrix.blockDiagonal_one

/-- `A⁻¹ = (1 + P)⁻¹ D⁻¹` under invertibility of all diagonal blocks and of `A`. -/
theorem inv_eq_one_add_blockFactorP_inv_mul {m r : ℕ}
    (A : Matrix (Fin m × Fin r) (Fin m × Fin r) ℝ)
    (hdiag : ∀ e, (blockPart A e e).det ≠ 0)
    (hdet : A.det ≠ 0) :
    A⁻¹ = (1 + blockFactorP A)⁻¹ * blockDiagInv A := by
  have hfact := blockFactor_eq A hdiag
  have hdetD : (Matrix.blockDiagonal (fun e => blockPart A e e)).det ≠ 0 := by
    rw [Matrix.det_blockDiagonal]
    exact Finset.prod_ne_zero_iff.mpr (fun e _ => hdiag e)
  have hdetP : (1 + blockFactorP A).det ≠ 0 := by
    intro h0
    apply hdet
    rw [← hfact, Matrix.det_mul, h0, mul_zero]
  have hunitP : IsUnit (1 + blockFactorP A).det := isUnit_iff_ne_zero.mpr hdetP
  have htest : A * ((1 + blockFactorP A)⁻¹ * blockDiagInv A) = 1 := by
    conv_lhs => arg 1; rw [← hfact]
    rw [Matrix.mul_assoc (Matrix.blockDiagonal (fun e => blockPart A e e))
      (1 + blockFactorP A) ((1 + blockFactorP A)⁻¹ * blockDiagInv A)]
    rw [← Matrix.mul_assoc (1 + blockFactorP A) (1 + blockFactorP A)⁻¹ (blockDiagInv A)]
    rw [Matrix.mul_nonsing_inv (1 + blockFactorP A) hunitP, Matrix.one_mul]
    exact blockDiag_mul_blockDiagInv A hdiag
  exact Matrix.inv_eq_right_inv htest


lemma blockEdge_blockFactorP_ne {m r : ℕ}
    {A : Matrix (Fin m × Fin r) (Fin m × Fin r) ℝ} {e f : Fin r}
    (h : BlockEdge (blockFactorP A) e f) : e ≠ f := by
  intro hef
  subst hef
  exact h (blockFactorP_zeroDiag A e)

lemma blockEdge_blockFactorP_imp {m r : ℕ}
    {A : Matrix (Fin m × Fin r) (Fin m × Fin r) ℝ} {e f : Fin r} (hef : e ≠ f)
    (h : BlockEdge (blockFactorP A) e f) : BlockEdge A e f := by
  intro hA
  apply h
  ext a b
  simp [blockPart, blockFactorP, hef, hA]

lemma blockPath_blockFactorP_imp {m r : ℕ}
    {A : Matrix (Fin m × Fin r) (Fin m × Fin r) ℝ} {f e : Fin r}
    (h : BlockPath (blockFactorP A) f e) : BlockPath A f e := by
  induction h with
  | of_edge hEdge =>
      exact BlockPath.of_edge
        (blockEdge_blockFactorP_imp (blockEdge_blockFactorP_ne hEdge) hEdge)
  | snoc hpath hEdge ih =>
      exact BlockPath.snoc ih
        (blockEdge_blockFactorP_imp (blockEdge_blockFactorP_ne hEdge) hEdge)

/-- Entrywise form of `A⁻¹ = (1 + P)⁻¹ D⁻¹` on the `(e,f)` block. -/
lemma inv_entry_factor {m r : ℕ}
    (A : Matrix (Fin m × Fin r) (Fin m × Fin r) ℝ)
    (hdiag : ∀ e, (blockPart A e e).det ≠ 0) (hdet : A.det ≠ 0)
    (e f : Fin r) (a b : Fin m) :
    A⁻¹ (a, e) (b, f) =
      ∑ c : Fin m,
        ((1 + blockFactorP A).det)⁻¹ *
          (1 + blockFactorP A).adjugate (a, e) (c, f) *
            ((blockPart A f f)⁻¹) c b := by
  rw [inv_eq_one_add_blockFactorP_inv_mul A hdiag hdet]
  -- expand the product `(1+P)⁻¹ * blockDiagInv A`
  have hcomp : ∀ a b,
      ((1 + blockFactorP A)⁻¹ * blockDiagInv A) (a, e) (b, f) =
        ∑ c : Fin m,
          (1 + blockFactorP A)⁻¹ (a, e) (c, f) *
            ((blockPart A f f)⁻¹) c b := by
    intro a b
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single f]
    · rw [blockDiagInv, Matrix.blockDiagonal_apply_eq]
    · intro g _ hgf
      rw [blockDiagInv, Matrix.blockDiagonal_apply_ne _ x b hgf, mul_zero]
    · intro h
      exact (h (Finset.mem_univ f)).elim
  rw [hcomp a b]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]

/-- Every nonzero entry of an off-diagonal inverse block lies on a block path
in the factorization `A = D(1+P)` (cofactor expansion of `(1+P)⁻¹`). -/
theorem blockPath_of_inv_ne_zero {m r : ℕ}
    (A : Matrix (Fin m × Fin r) (Fin m × Fin r) ℝ)
    (hdiag : ∀ e, (blockPart A e e).det ≠ 0)
    {e f : Fin r} (hef : e ≠ f) {a b : Fin m}
    (h : A⁻¹ (a, e) (b, f) ≠ 0) : BlockPath A f e := by
  have hdet : A.det ≠ 0 := by
    intro h0
    apply h
    rw [Matrix.inv_def, h0]
    simp [Ring.inverse_eq_inv]
  rw [inv_entry_factor A hdiag hdet e f a b] at h
  have hex : ∃ c : Fin m,
      ((1 + blockFactorP A).det)⁻¹ *
        (1 + blockFactorP A).adjugate (a, e) (c, f) *
          ((blockPart A f f)⁻¹) c b ≠ 0 := by
    by_contra hnone
    push_neg at hnone
    apply h
    exact Finset.sum_eq_zero fun c _ => hnone c
  obtain ⟨c, hc⟩ := hex
  have hadj : (1 + blockFactorP A).adjugate (a, e) (c, f) ≠ 0 := by
    intro hzero
    apply hc
    simp [hzero]
  have hne : (a, e) ≠ (c, f) := by
    intro hEq
    exact hef (congrArg Prod.snd hEq)
  have hpath : HasPath (blockFactorP A) (c, f) (a, e) :=
    adjugate_one_add_ne_zero_imp_hasPath hne hadj
  exact blockPath_blockFactorP_imp (blockPath_of_hasPath hpath)

/-- If there is no block path from `f` to `e`, the `(e,f)` block of `A⁻¹`
vanishes. -/
theorem blockPart_inv_eq_zero_of_not_blockPath {m r : ℕ}
    (A : Matrix (Fin m × Fin r) (Fin m × Fin r) ℝ)
    (hdiag : ∀ e, (blockPart A e e).det ≠ 0)
    {e f : Fin r} (hef : e ≠ f) (hno : ¬ BlockPath A f e) :
    blockPart A⁻¹ e f = 0 := by
  ext a b
  by_contra h
  exact hno (blockPath_of_inv_ne_zero A hdiag hef h)


/-- Determinant factorization `det A = (∏ det A_{ee}) det (1 + P)`. -/
theorem det_eq_prod_diag_mul_det_one_add {m r : ℕ}
    (A : Matrix (Fin m × Fin r) (Fin m × Fin r) ℝ)
    (hdiag : ∀ e, (blockPart A e e).det ≠ 0) :
    A.det = (∏ e : Fin r, (blockPart A e e).det) * (1 + blockFactorP A).det := by
  conv_lhs => rw [← blockFactor_eq A hdiag]
  rw [Matrix.det_mul, Matrix.det_blockDiagonal]

/-- If block `e` is isolated in `P = blockFactorP A` (no incident off-diagonal
blocks), the diagonal block of `A⁻¹` at `e` is exactly the inverse of the
diagonal block of `A`. -/
theorem blockPart_inv_diag_eq_of_isolated {m r : ℕ}
    (A : Matrix (Fin m × Fin r) (Fin m × Fin r) ℝ)
    (hdiag : ∀ e, (blockPart A e e).det ≠ 0)
    (hdet : A.det ≠ 0) {e : Fin r}
    (hisol : ∀ f : Fin r, f ≠ e →
      blockPart (blockFactorP A) e f = 0 ∧ blockPart (blockFactorP A) f e = 0) :
    blockPart A⁻¹ e e = (blockPart A e e)⁻¹ := by
  have hdetP : (1 + blockFactorP A).det ≠ 0 := by
    intro h0
    apply hdet
    rw [← blockFactor_eq A hdiag, Matrix.det_mul, h0, mul_zero]
  have hunitP : IsUnit (1 + blockFactorP A).det := isUnit_iff_ne_zero.mpr hdetP
  have hQinv : (1 + blockFactorP A) * (1 + blockFactorP A)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (1 + blockFactorP A) hunitP
  have hdiagInv : blockPart (1 + blockFactorP A)⁻¹ e e = 1 := by
    have hblock := congrArg (blockPart · e e) hQinv
    rw [blockPart_mul] at hblock
    have hterm : ∀ g : Fin r,
        blockPart (1 + blockFactorP A) e g *
          blockPart (1 + blockFactorP A)⁻¹ g e =
          if g = e then blockPart (1 + blockFactorP A)⁻¹ e e else 0 := by
      intro g
      by_cases h : g = e
      · subst g
        simp only [↓reduceIte]
        have h1 : blockPart (1 + blockFactorP A) e e = 1 := by
          rw [blockPart_one_add_blockFactorP A e e]
          simp
        rw [h1, Matrix.one_mul]
      · have hrow : blockPart (1 + blockFactorP A) e g = 0 := by
          have hne : e ≠ g := fun hh => h hh.symm
          have hPblock : blockPart (blockFactorP A) e g =
              (blockPart A e e)⁻¹ * blockPart A e g := by
            ext a b
            simp [blockPart, blockFactorP, hne]
          rw [blockPart_one_add_blockFactorP A e g, if_neg hne, ← hPblock]
          exact (hisol g h).1
        rw [hrow, Matrix.zero_mul]
        simp [h]
    simp_rw [hterm] at hblock
    have hsum : (∑ g : Fin r,
        if g = e then blockPart (1 + blockFactorP A)⁻¹ e e else 0) =
        blockPart (1 + blockFactorP A)⁻¹ e e := by
      rw [Finset.sum_eq_single e]
      · simp
      · intro g _ hge
        simp [hge]
      · intro h
        exact (h (Finset.mem_univ e)).elim
    rw [hsum] at hblock
    simpa [blockPart_one] using hblock
  rw [inv_eq_one_add_blockFactorP_inv_mul A hdiag hdet, blockPart_mul]
  have hterm : ∀ g : Fin r,
      blockPart (1 + blockFactorP A)⁻¹ e g * blockPart (blockDiagInv A) g e =
        if g = e then blockPart (1 + blockFactorP A)⁻¹ e e * (blockPart A e e)⁻¹ else 0 := by
    intro g
    by_cases h : g = e
    · subst g
      simp only [↓reduceIte]
      have hdiagE : blockPart (blockDiagInv A) e e = (blockPart A e e)⁻¹ := by
        rw [blockDiagInv, blockPart_blockDiagonal]
        simp
      rw [hdiagE]
    · have hoff : blockPart (blockDiagInv A) g e = 0 := by
        rw [blockDiagInv, blockPart_blockDiagonal]
        simp [h]
      rw [hoff, mul_zero]
      simp [h]
  simp_rw [hterm]
  have hsum : (∑ g : Fin r,
      if g = e then
        blockPart (1 + blockFactorP A)⁻¹ e e * (blockPart A e e)⁻¹ else 0) =
      blockPart (1 + blockFactorP A)⁻¹ e e * (blockPart A e e)⁻¹ := by
    rw [Finset.sum_eq_single e]
    · simp
    · intro g _ hge
      simp [hge]
    · intro h
      exact (h (Finset.mem_univ e)).elim
  rw [hsum, hdiagInv, Matrix.one_mul]


end RieszChaos.ProofsB.S6
