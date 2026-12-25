module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Forest/cofactor identities for the S6 integration argument

This file contains the finite-dimensional matrix identities used in the
forest/Jacobian part of `lem:sign` (TeX 1726–1819):

* the permutation expansion of `det (1 + P)` when `P` has zero diagonal,
  showing that every nonconstant determinant term is a cycle product;
* the support property of entries of `adjugate (1 + P)`: an off-diagonal
  entry is nonzero only if there is a directed path of nonzero entries of
  `P` joining its two indices;
* the cofactor formula for the derivative of a determinant along a
  differentiable matrix-valued curve.
-/

@[expose] public section

open Equiv Finset Matrix

namespace RieszChaos.ProofsB.S6

/-! ## Forest support of the cofactor matrix -/

/-- `P` has zero diagonal entries. -/
def StrictOffDiag {ι : Type*} (P : Matrix ι ι ℝ) : Prop :=
  ∀ i, P i i = 0

/-- Directed paths in the weighted graph of `P`: `HasPath P a b` means that
there is a finite chain `a = v₀, v₁, ..., v_l = b` (`l ≥ 1`) with every edge
weight `P v_{t+1} v_t` nonzero. -/
inductive HasPath {ι : Type*} (P : Matrix ι ι ℝ) : ι → ι → Prop where
  | of_edge {a b : ι} (h : P b a ≠ 0) : HasPath P a b
  | snoc {a b c : ι} (hpath : HasPath P a b) (h : P c b ≠ 0) : HasPath P a c

/-- If every nonidentity permutation has a zero off-diagonal edge on one of
its moved points, then `det (1 + P) = 1`. -/
def NoNonzeroCycle {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℝ) : Prop :=
  ∀ σ : Equiv.Perm ι, σ ≠ 1 → ∃ i, σ i ≠ i ∧ P (σ i) i = 0

/-- Permutation expansion of `det (1 + P)` when `P` is strictly off-diagonal. -/
theorem det_one_add_eq_sum_perm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP : StrictOffDiag P) :
    (1 + P).det =
      ∑ σ : Equiv.Perm ι,
        ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∏ i, if σ i = i then (1 : ℝ) else P (σ i) i := by
  classical
  rw [Matrix.det_apply']
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : σ i = i
  · simp [Matrix.add_apply, h, hP i]
  · simp [Matrix.add_apply, h]

/-- Split off the identity permutation from the cycle expansion. -/
theorem det_one_add_eq_one_add_sum_ne_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP : StrictOffDiag P) :
    (1 + P).det =
      1 + ∑ σ ∈ (Finset.univ.erase (1 : Equiv.Perm ι)),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∏ i, if σ i = i then (1 : ℝ) else P (σ i) i := by
  classical
  rw [det_one_add_eq_sum_perm hP]
  rw [← Finset.add_sum_erase (Finset.univ : Finset (Equiv.Perm ι))
    (fun σ => ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      ∏ i, if σ i = i then (1 : ℝ) else P (σ i) i)
    (Finset.mem_univ (1 : Equiv.Perm ι))]
  congr 1
  simp

/-- Acyclic corollary: all nonconstant cycle terms vanish. -/
theorem det_one_add_eq_one_of_noNonzeroCycle {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP : StrictOffDiag P) (hacyc : NoNonzeroCycle P) :
    (1 + P).det = 1 := by
  classical
  rw [det_one_add_eq_sum_perm hP]
  rw [Finset.sum_eq_single (1 : Equiv.Perm ι)]
  · simp
  · intro σ _ hσ
    obtain ⟨i, hi, hzero⟩ := hacyc σ hσ
    have hprod : (∏ r : ι, if σ r = r then (1 : ℝ) else P (σ r) r) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [hi, hzero]
    simp [hprod]
  · intro h
    exact (h (Finset.mem_univ _)).elim

/-- Off-diagonal entries of the adjugate of `1 + P` are supported on directed
paths of nonzero entries of `P`. -/
theorem adjugate_one_add_ne_zero_imp_hasPath {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} {i j : ι} (hij : i ≠ j)
    (h : (1 + P).adjugate i j ≠ 0) : HasPath P j i := by
  classical
  -- Expand the determinant of the matrix with row `j` replaced by `e_i`.
  let M : Matrix ι ι ℝ := (1 + P).updateRow j (Pi.single i 1)
  have hMdet : M.det ≠ 0 := by
    simpa [M, Matrix.adjugate_apply] using h
  rw [Matrix.det_apply'] at hMdet
  have hex : ∃ σ : Equiv.Perm ι,
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ r, M (σ r) r ≠ 0 := by
    by_contra hnone
    have hzero : ∀ σ : Equiv.Perm ι,
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ r, M (σ r) r = 0 := by
      intro σ
      by_contra hne
      exact hnone ⟨σ, hne⟩
    apply hMdet
    exact Finset.sum_eq_zero fun σ _ => hzero σ
  obtain ⟨σ, hterm⟩ := hex
  have hprod : ∏ r, M (σ r) r ≠ 0 := right_ne_zero_of_mul hterm
  have hfac : ∀ r, M (σ r) r ≠ 0 :=
    fun r => (Finset.prod_ne_zero_iff.mp hprod) r (Finset.mem_univ r)
  -- The unique preimage of the replaced row `j` must be column `i`.
  have hσi : σ i = j := by
    have hfactor : M j (σ.symm j) ≠ 0 := by
      have := hfac (σ.symm j)
      simpa using this
    have hpre : σ.symm j = i := by
      by_contra hne
      have hrow : M j (σ.symm j) = 0 := by
        simp [M, Matrix.updateRow_self, Pi.single_eq_of_ne hne]
      exact hfactor hrow
    have h := congrArg σ hpre
    simpa using h.symm
  -- Every moved column not equal to `i` supplies a nonzero edge of `P`.
  have hedge : ∀ r, r ≠ i → σ r ≠ r → P (σ r) r ≠ 0 := by
    intro r hri hfix
    have hσrj : σ r ≠ j := by
      intro hrj
      apply hri
      apply σ.injective
      rw [hrj, hσi]
    have hfactor := hfac r
    simpa [M, Matrix.updateRow_ne hσrj, Matrix.add_apply, Matrix.one_apply,
      hfix] using hfactor
  -- Follow the orbit of `j` under `σ` until it first reaches `i`.
  have hsame : σ.SameCycle j i := by
    apply Equiv.Perm.SameCycle.symm
    refine ⟨1, ?_⟩
    simpa using hσi
  obtain ⟨m, hm_lt, hm_eq⟩ := hsame.exists_pow_eq' (α := ι)
  have hmpos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · simp at hm_eq
      exact (hij hm_eq.symm).elim
    · exact hm0
  have hexL : ∃ l : ℕ, 0 < l ∧ (σ ^ l) j = i := ⟨m, hmpos, hm_eq⟩
  let l : ℕ := Nat.find hexL
  have hlpos : 0 < l := (Nat.find_spec hexL).1
  have hlapply : (σ ^ l) j = i := (Nat.find_spec hexL).2
  have hlt : ∀ t < l, (σ ^ t) j ≠ i := by
    intro t ht hti
    have htpos : 0 < t := by
      rcases Nat.eq_zero_or_pos t with rfl | ht0
      · simp at hti
        exact (hij hti.symm).elim
      · exact ht0
    have hle : l ≤ t := Nat.find_min' hexL ⟨htpos, hti⟩
    exact (not_lt_of_ge hle) ht
  -- Auxiliary induction: after `t ≥ 1` steps we have a path from `j`.
  have haux : ∀ t, 1 ≤ t → t ≤ l → HasPath P j ((σ ^ t) j) := by
    intro t ht1 htle
    induction t with
    | zero => omega
    | succ t ih =>
        by_cases ht0 : t = 0
        · subst t
          have h1 : (σ ^ 1) j = σ j := by simp
          rw [h1]
          apply HasPath.of_edge
          have hnotfixj : σ j ≠ j := by
            intro hfix
            have hfix_iter : ∀ n, (σ ^ n) j = j := by
              intro n
              induction n with
              | zero => simp
              | succ n ihn =>
                  rw [pow_succ', Equiv.Perm.mul_apply, ihn, hfix]
            have : (σ ^ l) j = j := hfix_iter l
            rw [hlapply] at this
            exact hij this
          exact hedge j (Ne.symm hij) hnotfixj
        · have htpos : 1 ≤ t := Nat.succ_le_iff.mpr (Nat.pos_of_ne_zero ht0)
          have hprev := ih htpos (by omega)
          have htm : t < l := by omega
          have hnoti : (σ ^ t) j ≠ i := hlt t htm
          have hnotfix : σ ((σ ^ t) j) ≠ (σ ^ t) j := by
            intro hfix
            have hstab : ∀ n, (σ ^ n) ((σ ^ t) j) = (σ ^ t) j := by
              intro n
              induction n with
              | zero => simp
              | succ n ihn =>
                  rw [pow_succ', Equiv.Perm.mul_apply, ihn, hfix]
            have hcalc : (σ ^ l) j = (σ ^ (l - t)) ((σ ^ t) j) := by
              calc (σ ^ l) j = (σ ^ ((l - t) + t)) j := by
                    rw [Nat.sub_add_cancel (Nat.le_of_lt htm)]
                _ = (σ ^ (l - t) * σ ^ t) j := by rw [pow_add]
                _ = (σ ^ (l - t)) ((σ ^ t) j) := by rw [Equiv.Perm.mul_apply]
            have hsamepow : (σ ^ l) j = (σ ^ t) j :=
              hcalc.trans (hstab (l - t))
            rw [hlapply] at hsamepow
            exact hnoti hsamepow.symm
          have hsucc : (σ ^ (t + 1)) j = σ ((σ ^ t) j) := by
            rw [pow_succ', Equiv.Perm.mul_apply]
          rw [hsucc]
          exact HasPath.snoc hprev (hedge ((σ ^ t) j) hnoti hnotfix)
  have hpath := haux l hlpos le_rfl
  rwa [hlapply] at hpath

/-! ## Derivative of a determinant along a matrix curve -/

private lemma hasDerivAt_finset_prod {ι : Type*} [DecidableEq ι]
    {s : Finset ι} {f : ι → ℝ → ℝ} {f' : ι → ℝ} {t : ℝ}
    (h : ∀ i ∈ s, HasDerivAt (f i) (f' i) t) :
    HasDerivAt (fun x => ∏ i ∈ s, f i x)
      (∑ i ∈ s, f' i * ∏ j ∈ s.erase i, f j t) t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa using hasDerivAt_const (x := t) (1 : ℝ)
  | insert a s ha ih =>
      have hfa : HasDerivAt (f a) (f' a) t := h a (Finset.mem_insert_self a s)
      have hfs : ∀ i ∈ s, HasDerivAt (f i) (f' i) t :=
        fun i hi => h i (Finset.mem_insert_of_mem hi)
      have hprod := ih hfs
      have hfun : (fun x => ∏ i ∈ insert a s, f i x) =
          fun x => f a x * ∏ i ∈ s, f i x := by
        funext x
        rw [Finset.prod_insert ha]
      rw [hfun]
      have hder := hfa.mul hprod
      have herase : ∀ i ∈ s, (insert a s).erase i = insert a (s.erase i) := by
        intro i hi
        exact Finset.erase_insert_of_ne (by
          intro h
          apply ha
          rw [h]
          exact hi)
      have htarget : (∑ i ∈ insert a s, f' i * ∏ j ∈ (insert a s).erase i, f j t)
          = f' a * ∏ j ∈ s, f j t +
            ∑ i ∈ s, f' i * (f a t * ∏ j ∈ s.erase i, f j t) := by
        rw [Finset.sum_insert ha, Finset.erase_insert ha]
        congr 1
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [herase i hi, Finset.prod_insert (by
          intro h
          exact ha (Finset.mem_of_mem_erase h))]
      have hder' : f' a * ∏ j ∈ s, f j t +
            ∑ i ∈ s, f' i * (f a t * ∏ j ∈ s.erase i, f j t)
          = f' a * ∏ j ∈ s, f j t +
            f a t * ∑ i ∈ s, f' i * ∏ j ∈ s.erase i, f j t := by
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      rw [htarget, hder']
      exact hder

private lemma adjugate_eq_sum_perm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (j i : ι) :
    A.adjugate j i =
      ∑ σ : Equiv.Perm ι,
        if σ j = i then ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∏ r ∈ (Finset.univ.erase j), A (σ r) r else 0 := by
  classical
  let C : Matrix ι ι ℝ := A.updateRow i (Pi.single j 1)
  have hC : A.adjugate j i = C.det := by
    simp [C, Matrix.adjugate_apply]
  rw [hC, Matrix.det_apply']
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases hσ : σ j = i
  · simp only [hσ, ↓reduceIte]
    congr 1
    have hremove : ∀ r ∈ Finset.univ.erase j, C (σ r) r = A (σ r) r := by
      intro r hr
      have hrj : r ≠ j := (Finset.mem_erase.mp hr).1
      have hσri : σ r ≠ i := by
        intro h
        apply hrj
        apply σ.injective
        rw [h, hσ]
      simp [C, Matrix.updateRow_ne hσri]
    have hCj : C (σ j) j = 1 := by
      simp [C, hσ]
    have hprodEq : (∏ r, C (σ r) r) =
        ∏ r ∈ Finset.univ.erase j, A (σ r) r := by
      rw [← Finset.mul_prod_erase (Finset.univ : Finset ι)
        (fun r => C (σ r) r) (Finset.mem_univ j)]
      rw [hCj, one_mul]
      exact Finset.prod_congr rfl hremove
    exact hprodEq
  · simp only [hσ, ↓reduceIte]
    have hc0 : σ (σ.symm i) = i := Equiv.apply_symm_apply σ i
    have hne : σ.symm i ≠ j := by
      intro h
      have hval := congrArg σ h
      rw [Equiv.apply_symm_apply] at hval
      exact hσ hval.symm
    have hfactor : C (σ (σ.symm i)) (σ.symm i) = 0 := by
      have hrow : C i (σ.symm i) =
          ((Pi.single j (1 : ℝ) : ι → ℝ) (σ.symm i)) := by
        simp [C, Matrix.updateRow_self]
      rw [hc0, hrow]
      simp [hne]
    have hprod0 : (∏ r, C (σ r) r) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ (σ.symm i)) hfactor
    rw [hprod0, mul_zero]

/-- Cofactor formula for the derivative of a determinant along a
differentiable matrix-valued curve `M t`. -/
theorem hasDerivAt_det_entries {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ℝ → Matrix ι ι ℝ} {M' : Matrix ι ι ℝ} {t₀ : ℝ}
    (hM : ∀ i j, HasDerivAt (fun t => M t i j) (M' i j) t₀) :
    HasDerivAt (fun t => (M t).det) (∑ j, ∑ i, (M t₀).adjugate j i * M' i j) t₀ := by
  classical
  have hprod : ∀ σ : Equiv.Perm ι,
      HasDerivAt (fun t => ∏ i, M t (σ i) i)
        (∑ j, M' (σ j) j * ∏ i ∈ Finset.univ.erase j, M t₀ (σ i) i) t₀ := by
    intro σ
    simpa using hasDerivAt_finset_prod (s := Finset.univ)
      (f := fun i t => M t (σ i) i) (f' := fun i => M' (σ i) i)
      (fun i _ => hM (σ i) i)
  have hsum : HasDerivAt
      (fun t => ∑ σ : Equiv.Perm ι,
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, M t (σ i) i)
      (∑ σ : Equiv.Perm ι,
        ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∑ j, M' (σ j) j * ∏ i ∈ Finset.univ.erase j, M t₀ (σ i) i) t₀ := by
    simpa using HasDerivAt.fun_sum (u := Finset.univ)
      (A := fun σ t => ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, M t (σ i) i)
      (A' := fun σ => ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∑ j, M' (σ j) j * ∏ i ∈ Finset.univ.erase j, M t₀ (σ i) i)
      (fun σ _ => (hprod σ).const_mul ((Equiv.Perm.sign σ : ℤ) : ℝ))
  have hfun : (fun t => (M t).det) = fun t => ∑ σ : Equiv.Perm ι,
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, M t (σ i) i := by
    funext t
    rw [Matrix.det_apply']
  rw [hfun]
  refine hsum.congr_deriv ?_
  calc (∑ σ : Equiv.Perm ι,
        ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∑ j, M' (σ j) j * ∏ i ∈ Finset.univ.erase j, M t₀ (σ i) i)
      = ∑ σ : Equiv.Perm ι, ∑ j : ι,
          ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            (M' (σ j) j * ∏ i ∈ Finset.univ.erase j, M t₀ (σ i) i) := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [Finset.mul_sum]
      _ = ∑ j : ι, ∑ σ : Equiv.Perm ι,
          ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            (M' (σ j) j * ∏ i ∈ Finset.univ.erase j, M t₀ (σ i) i) := by
          rw [Finset.sum_comm]
      _ = ∑ j : ι, ∑ i : ι,
          (∑ σ : Equiv.Perm ι,
            if σ j = i then ((Equiv.Perm.sign σ : ℤ) : ℝ) *
              ∏ r ∈ Finset.univ.erase j, M t₀ (σ r) r else 0) * M' i j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have hsplit : ∀ σ : Equiv.Perm ι,
              ((Equiv.Perm.sign σ : ℤ) : ℝ) *
                (M' (σ j) j * ∏ i ∈ Finset.univ.erase j, M t₀ (σ i) i)
              = ∑ i : ι, if σ j = i then
                  (((Equiv.Perm.sign σ : ℤ) : ℝ) *
                    ∏ r ∈ Finset.univ.erase j, M t₀ (σ r) r) * M' i j else 0 := by
            intro σ
            rw [Finset.sum_eq_single (σ j)]
            · simp only [↓reduceIte]
              ring
            · intro i _ hne
              have hne' : σ j ≠ i := fun h => hne h.symm
              simp [hne']
            · intro h
              exact (h (Finset.mem_univ _)).elim
          calc ∑ σ : Equiv.Perm ι,
                ((Equiv.Perm.sign σ : ℤ) : ℝ) *
                  (M' (σ j) j * ∏ i ∈ Finset.univ.erase j, M t₀ (σ i) i)
              = ∑ σ : Equiv.Perm ι, ∑ i : ι,
                  if σ j = i then
                    (((Equiv.Perm.sign σ : ℤ) : ℝ) *
                      ∏ r ∈ Finset.univ.erase j, M t₀ (σ r) r) * M' i j else 0 := by
                  refine Finset.sum_congr rfl fun σ _ => hsplit σ
            _ = ∑ i : ι, ∑ σ : Equiv.Perm ι,
                  if σ j = i then
                    (((Equiv.Perm.sign σ : ℤ) : ℝ) *
                      ∏ r ∈ Finset.univ.erase j, M t₀ (σ r) r) * M' i j else 0 := by
                  rw [Finset.sum_comm]
            _ = ∑ i : ι,
                  (∑ σ : Equiv.Perm ι,
                    if σ j = i then ((Equiv.Perm.sign σ : ℤ) : ℝ) *
                      ∏ r ∈ Finset.univ.erase j, M t₀ (σ r) r else 0) * M' i j := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl fun σ _ => ?_
                  split_ifs <;> ring
      _ = ∑ j : ι, ∑ i : ι, (M t₀).adjugate j i * M' i j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [adjugate_eq_sum_perm]

end RieszChaos.ProofsB.S6
