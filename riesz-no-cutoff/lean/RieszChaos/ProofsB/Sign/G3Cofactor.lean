module

public import RieszChaos.ProofsB.Sign.G3Block
public import RieszChaos.ProofsB.S6.Piola
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Algebra.BigOperators.Field

/-!
# G3: cycle expansion, cofactor derivative and isolated-block structure

This module completes the algebraic part of `PLAN-SIGN` G3 (TeX 1750–1805)
for a block matrix `A = D (1 + P)` with `D` block diagonal and `P` block
strictly off-diagonal:

* `det_one_add_eq_one_of_noBlockCycle` / `blockCycle_of_det_ne_one`: every
  nonconstant term in the permutation expansion of `det (1 + P)` contains a
  cycle of off-diagonal blocks; in particular an acyclic block graph has
  `det (1 + P) = 1`;
* `hasDerivAt_logdet_one_add_blockZeroDiag` and
  `logdet_deriv_term_attaches_path`: the cofactor derivative of
  `log |det (1 + P)|` decomposes into terms each carrying an off-diagonal
  inverse entry (hence a block path in `P`) and a derivative edge `P'`;
* `hasDerivAt_logdet_factor_blockZeroDiag`: logarithmic derivative of
  `det (D (1 + P))` splits into the diagonal-block part `tr (D⁻¹ D')` and
  the cofactor/cycle part `tr ((1 + P)⁻¹ P')`;
* `hasDerivAt_inv_entry_one_add_blockZeroDiag` and
  `inv_deriv_term_attaches_path`: the inverse derivative is a sum of
  products of two inverse entries and one derivative entry, each nonzero
  term carrying the corresponding paths and connecting edge;
* `logdet_factor_D_term_same_block`: a nonzero term of the diagonal part
  `tr (D⁻¹ D')` stays within a single block.
-/

@[expose] public section

open Matrix Finset Filter
open scoped Topology BigOperators Matrix

namespace RieszChaos.ProofsB.S6

lemma strictOffDiag_of_blockZeroDiag {m r : ℕ}
    {P : Matrix (Fin m × Fin r) (Fin m × Fin r) ℝ} (hP : BlockZeroDiag P) :
    StrictOffDiag P := by
  intro x
  rcases x with ⟨a, e⟩
  have h := congrFun (congrFun (hP e) a) a
  simpa [blockPart] using h

/-- A nonzero nonidentity permutation term of `det (1 + P)` contains a
cycle of nonzero off-diagonal blocks of `P`. -/
lemma blockCycle_of_perm_term_ne_zero {m r : ℕ}
    {P : Matrix (Fin m × Fin r) (Fin m × Fin r) ℝ} (hP : BlockZeroDiag P)
    {σ : Equiv.Perm (Fin m × Fin r)} (hσ : σ ≠ 1)
    (hterm : (∏ i : Fin m × Fin r,
        if σ i = i then (1 : ℝ) else P (σ i) i) ≠ 0) :
    BlockCycle P := by
  classical
  have hfac : ∀ i : Fin m × Fin r,
      (if σ i = i then (1 : ℝ) else P (σ i) i) ≠ 0 :=
    fun i => (Finset.prod_ne_zero_iff.mp hterm) i (Finset.mem_univ i)
  have hmove : ∃ i, σ i ≠ i := by
    by_contra h
    push_neg at h
    exact hσ (Equiv.ext h)
  obtain ⟨i0, hi0⟩ := hmove
  let p : ℕ → Prop := fun l => 0 < l ∧ (σ ^ l) i0 = i0
  have hex : ∃ l, p l := by
    refine ⟨orderOf σ, orderOf_pos σ, ?_⟩
    rw [pow_orderOf_eq_one]
    rfl
  let l := Nat.find hex
  have hl : p l := Nat.find_spec hex
  have hl_pos : 0 < l := hl.1
  have hl_eq : (σ ^ l) i0 = i0 := hl.2
  have hl_min : ∀ t, 0 < t → t < l → (σ ^ t) i0 ≠ i0 := by
    intro t ht0 htl hEq
    have : l ≤ t := Nat.find_min' hex ⟨ht0, hEq⟩
    omega
  let v : Fin (l + 1) → Fin r := fun t => ((σ ^ (t : ℕ)) i0).2
  refine ⟨l, hl_pos, v, ?_, ?_⟩
  · simp [v, hl_eq]
  · intro t
    have ht : (t : ℕ) < l := t.isLt
    have hnotfix : σ ((σ ^ (t : ℕ)) i0) ≠ (σ ^ (t : ℕ)) i0 := by
      intro hfix
      have hstab : ∀ n : ℕ, (σ ^ n) ((σ ^ (t : ℕ)) i0) = (σ ^ (t : ℕ)) i0 := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
            rw [pow_succ', Equiv.Perm.mul_apply, ih, hfix]
      have hcalc : (σ ^ l) i0 = (σ ^ (l - (t : ℕ))) ((σ ^ (t : ℕ)) i0) := by
        calc (σ ^ l) i0 = (σ ^ ((l - (t : ℕ)) + (t : ℕ))) i0 := by
              rw [Nat.sub_add_cancel (Nat.le_of_lt ht)]
          _ = (σ ^ (l - (t : ℕ)) * σ ^ (t : ℕ)) i0 := by rw [pow_add]
          _ = (σ ^ (l - (t : ℕ))) ((σ ^ (t : ℕ)) i0) := by
              rw [Equiv.Perm.mul_apply]
      have hsame : (σ ^ l) i0 = (σ ^ (t : ℕ)) i0 :=
        hcalc.trans (hstab (l - (t : ℕ)))
      rw [hl_eq] at hsame
      rcases Nat.eq_zero_or_pos (t : ℕ) with ht0 | htpos
      · have : σ i0 = i0 := by simpa [ht0] using hfix
        exact hi0 this
      · exact hl_min (t : ℕ) htpos ht hsame.symm
    have hfacj := hfac ((σ ^ (t : ℕ)) i0)
    have hPval : P (σ ((σ ^ (t : ℕ)) i0)) ((σ ^ (t : ℕ)) i0) ≠ 0 := by
      simpa [hnotfix] using hfacj
    have hsucc : (σ ^ ((t.succ : Fin (l + 1)) : ℕ)) i0 = σ ((σ ^ (t : ℕ)) i0) := by
      rw [show ((t.succ : Fin (l + 1)) : ℕ) = (t : ℕ) + 1 by simp]
      rw [pow_succ', Equiv.Perm.mul_apply]
    have hx : ((σ ^ (t : ℕ)) i0).2 = v t.castSucc := by
      simp [v]
    have hy : (σ ((σ ^ (t : ℕ)) i0)).2 = v t.succ := by
      rw [← hsucc]
    have hEdge := blockEdge_of_entry_ne_zero (P := P) hPval
    simpa [hy, hx] using hEdge

/-- If `det (1 + P) ≠ 1`, then the block graph of `P` has a cycle. -/
theorem blockCycle_of_det_ne_one {m r : ℕ}
    {P : Matrix (Fin m × Fin r) (Fin m × Fin r) ℝ} (hP : BlockZeroDiag P)
    (hdet : (1 + P).det ≠ 1) : BlockCycle P := by
  classical
  have hoff := strictOffDiag_of_blockZeroDiag hP
  have hsum_ne : (∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin m × Fin r)),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        (∏ i, if σ i = i then (1 : ℝ) else P (σ i) i)) ≠ 0 := by
    intro h0
    apply hdet
    rw [det_one_add_eq_one_add_sum_ne_one hoff, h0, add_zero]
  have hex : ∃ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin m × Fin r)),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        (∏ i, if σ i = i then (1 : ℝ) else P (σ i) i) ≠ 0 := by
    by_contra hnone
    push_neg at hnone
    exact hsum_ne (Finset.sum_eq_zero hnone)
  obtain ⟨σ, hσmem, hσterm⟩ := hex
  have hσne : σ ≠ 1 := (Finset.mem_erase.mp hσmem).1
  have hprod : (∏ i, if σ i = i then (1 : ℝ) else P (σ i) i) ≠ 0 :=
    right_ne_zero_of_mul hσterm
  exact blockCycle_of_perm_term_ne_zero hP hσne hprod

/-- Acyclic block graph: `det (1 + P) = 1`. -/
theorem det_one_add_eq_one_of_noBlockCycle {m r : ℕ}
    {P : Matrix (Fin m × Fin r) (Fin m × Fin r) ℝ} (hP : BlockZeroDiag P)
    (hno : ¬ BlockCycle P) : (1 + P).det = 1 := by
  by_contra h
  exact hno (blockCycle_of_det_ne_one hP h)

private lemma hasDerivAt_log_abs {u : ℝ → ℝ} {u' t₀ : ℝ}
    (hu : HasDerivAt u u' t₀) (h0 : u t₀ ≠ 0) :
    HasDerivAt (fun t => Real.log |u t|) (u' / u t₀) t₀ := by
  simpa [Real.log_abs] using hu.log h0

/-- If an inverse entry of `1 + P` is nonzero, then either its two indices
lie in the same block, or there is a block path in `P` joining them. -/
lemma inv_one_add_entry_or_blockPath {m r : ℕ}
    {P : Matrix (Fin m × Fin r) (Fin m × Fin r) ℝ} {x y : Fin m × Fin r}
    (h : (1 + P)⁻¹ x y ≠ 0) :
    x.2 = y.2 ∨ BlockPath P y.2 x.2 := by
  by_cases hxy : x.2 = y.2
  · exact Or.inl hxy
  · right
    have hadj : (1 + P).adjugate x y ≠ 0 := by
      intro h0
      apply h
      simp [Matrix.inv_def, Matrix.smul_apply, h0]
    have hxyeq : x ≠ y := by
      intro hEq
      exact hxy (congrArg Prod.snd hEq)
    have hpath : HasPath P y x :=
      adjugate_one_add_ne_zero_imp_hasPath hxyeq hadj
    exact blockPath_of_hasPath hpath

/-- Derivative of `det (1 + P)` for a block strictly off-diagonal family
`P` with block strictly off-diagonal derivative `P'`. -/
theorem hasDerivAt_det_one_add_blockZeroDiag {m r : ℕ}
    {P : ℝ → Matrix (Fin m × Fin r) (Fin m × Fin r) ℝ}
    {P' : Matrix (Fin m × Fin r) (Fin m × Fin r) ℝ} {t₀ : ℝ}
    (hder : ∀ i j, HasDerivAt (fun t => P t i j) (P' i j) t₀) :
    HasDerivAt (fun t => (1 + P t).det)
      (∑ j : Fin m × Fin r, ∑ i : Fin m × Fin r,
        (1 + P t₀).adjugate j i * P' i j) t₀ := by
  have hM : ∀ i j : Fin m × Fin r,
      HasDerivAt (fun t => (1 + P t) i j) (P' i j) t₀ := by
    intro i j
    have h1 : HasDerivAt (fun t => (1 : Matrix (Fin m × Fin r) (Fin m × Fin r) ℝ) i j
        + P t i j) (0 + P' i j) t₀ :=
      (hasDerivAt_const (x := t₀) ((1 : Matrix (Fin m × Fin r) (Fin m × Fin r) ℝ) i j)).add
        (hder i j)
    simpa [Matrix.add_apply] using h1
  exact hasDerivAt_det_entries hM

/-- Every nonzero term of the cofactor derivative of `det (1 + P)` attaches
a derivative edge `P'` to a block path in `P`. -/
theorem det_deriv_term_attaches_path {m r : ℕ}
    {P P' : Matrix (Fin m × Fin r) (Fin m × Fin r) ℝ}
    (hP : BlockZeroDiag P) (hP' : BlockZeroDiag P')
    {i j : Fin m × Fin r}
    (hterm : (1 + P).adjugate j i * P' i j ≠ 0) :
    i.2 ≠ j.2 ∧ BlockPath P i.2 j.2 ∧ BlockEdge P' i.2 j.2 := by
  have hP'ij : P' i j ≠ 0 := right_ne_zero_of_mul hterm
  have hadj : (1 + P).adjugate j i ≠ 0 := left_ne_zero_of_mul hterm
  have hEdge : BlockEdge P' i.2 j.2 :=
    blockEdge_of_entry_ne_zero (P := P') hP'ij
  have hne_block : i.2 ≠ j.2 := by
    intro hEq
    apply hEdge
    rw [← hEq]
    exact hP' i.2
  have hne : i ≠ j := by
    intro hEq
    exact hne_block (congrArg Prod.snd hEq)
  have hpath : BlockPath P i.2 j.2 := by
    have hp : HasPath P i j := by
      -- `adjugate j i ≠ 0` with `i ≠ j`, S6 orientation: `HasPath P i j`
      have hij' : j ≠ i := Ne.symm hne
      exact adjugate_one_add_ne_zero_imp_hasPath hij' hadj
    exact blockPath_of_hasPath hp
  exact ⟨hne_block, hpath, hEdge⟩

/-- Derivative of `log |det (1 + P)|` in block factorization form. -/
theorem hasDerivAt_logdet_one_add_blockZeroDiag {m r : ℕ}
    {P : ℝ → Matrix (Fin m × Fin r) (Fin m × Fin r) ℝ}
    {P' : Matrix (Fin m × Fin r) (Fin m × Fin r) ℝ} {t₀ : ℝ}
    (hder : ∀ i j, HasDerivAt (fun t => P t i j) (P' i j) t₀)
    (hdet : (1 + P t₀).det ≠ 0) :
    HasDerivAt (fun t => Real.log |(1 + P t).det|)
      (∑ j : Fin m × Fin r, ∑ i : Fin m × Fin r,
        (1 + P t₀)⁻¹ j i * P' i j) t₀ := by
  have hdet_der := hasDerivAt_det_one_add_blockZeroDiag hder
  have hlog := hasDerivAt_log_abs hdet_der hdet
  have hval : (∑ j : Fin m × Fin r, ∑ i : Fin m × Fin r,
        (1 + P t₀).adjugate j i * P' i j) / (1 + P t₀).det =
      ∑ j : Fin m × Fin r, ∑ i : Fin m × Fin r,
        (1 + P t₀)⁻¹ j i * P' i j := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hinv : (1 + P t₀)⁻¹ j i =
        (1 + P t₀).adjugate j i / (1 + P t₀).det := by
      rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]
      field_simp [hdet]
    rw [hinv]
    ring
  rwa [hval] at hlog

/-- Every nonzero term in the logarithmic derivative of `det (1 + P)`
contains an off-diagonal inverse entry (a block path in `P`) and an
off-diagonal derivative entry `P'`. -/
theorem logdet_deriv_term_attaches_path {m r : ℕ}
    {P P' : Matrix (Fin m × Fin r) (Fin m × Fin r) ℝ}
    (hP' : BlockZeroDiag P') {j i : Fin m × Fin r}
    (hterm : (1 + P)⁻¹ j i * P' i j ≠ 0) :
    i.2 ≠ j.2 ∧ BlockPath P i.2 j.2 ∧ BlockEdge P' i.2 j.2 := by
  have hP'ij : P' i j ≠ 0 := right_ne_zero_of_mul hterm
  have hinv : (1 + P)⁻¹ j i ≠ 0 := left_ne_zero_of_mul hterm
  have hEdge : BlockEdge P' i.2 j.2 :=
    blockEdge_of_entry_ne_zero (P := P') hP'ij
  have hne_block : i.2 ≠ j.2 := by
    intro hEq
    apply hEdge
    rw [← hEq]
    exact hP' i.2
  have hpath : BlockPath P i.2 j.2 := by
    rcases inv_one_add_entry_or_blockPath hinv with hsame | hp
    · exact (hne_block hsame.symm).elim
    · exact hp
  exact ⟨hne_block, hpath, hEdge⟩

/-- Cofactor formula for the derivative of an inverse entry of `1 + P`. -/
theorem hasDerivAt_inv_entry_one_add_blockZeroDiag {m r : ℕ}
    {P : ℝ → Matrix (Fin m × Fin r) (Fin m × Fin r) ℝ}
    {P' : Matrix (Fin m × Fin r) (Fin m × Fin r) ℝ} {t₀ : ℝ}
    (hder : ∀ i j, HasDerivAt (fun t => P t i j) (P' i j) t₀)
    (hdet : (1 + P t₀).det ≠ 0) (k e : Fin m × Fin r) :
    HasDerivAt (fun t => (1 + P t)⁻¹ k e)
      (-∑ a : Fin m × Fin r, ∑ b : Fin m × Fin r,
        (1 + P t₀)⁻¹ k a * P' a b * (1 + P t₀)⁻¹ b e) t₀ := by
  have hM : ∀ i j : Fin m × Fin r,
      HasDerivAt (fun t => (1 + P t) i j) (P' i j) t₀ := by
    intro i j
    have h1 : HasDerivAt (fun t => (1 : Matrix (Fin m × Fin r) (Fin m × Fin r) ℝ) i j
        + P t i j) (0 + P' i j) t₀ :=
      (hasDerivAt_const (x := t₀) ((1 : Matrix (Fin m × Fin r) (Fin m × Fin r) ℝ) i j)).add
        (hder i j)
    simpa [Matrix.add_apply] using h1
  exact hasDerivAt_inv_entry hM hdet k e

/-- Every nonzero term of the inverse derivative carries the two inverse
paths and the derivative edge. -/
theorem inv_deriv_term_attaches_path {m r : ℕ}
    {P P' : Matrix (Fin m × Fin r) (Fin m × Fin r) ℝ}
    (hP' : BlockZeroDiag P') {k e a b : Fin m × Fin r}
    (hterm : (1 + P)⁻¹ k a * P' a b * (1 + P)⁻¹ b e ≠ 0) :
    BlockEdge P' a.2 b.2 ∧
      (k.2 = a.2 ∨ BlockPath P a.2 k.2) ∧
      (b.2 = e.2 ∨ BlockPath P e.2 b.2) := by
  have h12 : (1 + P)⁻¹ k a * P' a b ≠ 0 := left_ne_zero_of_mul hterm
  have h23 : (1 + P)⁻¹ b e ≠ 0 := right_ne_zero_of_mul hterm
  have hleft : (1 + P)⁻¹ k a ≠ 0 := left_ne_zero_of_mul h12
  have hP'ab : P' a b ≠ 0 := right_ne_zero_of_mul h12
  exact ⟨blockEdge_of_entry_ne_zero (P := P') hP'ab,
    inv_one_add_entry_or_blockPath hleft,
    inv_one_add_entry_or_blockPath h23⟩

/-! ## Block diagonal inverses -/

lemma blockFactorP_eq_zero_of_blockDiagOff {m r : ℕ}
    {M : Matrix (Fin m × Fin r) (Fin m × Fin r) ℝ} (hM : BlockDiagOff M) :
    blockFactorP M = 0 := by
  ext ⟨a, e⟩ ⟨b, f⟩
  by_cases h : e = f
  · subst h
    simp [blockFactorP]
  · have hzero : blockPart M e f = 0 := hM e f h
    simp [blockFactorP, h, hzero]

/-- The inverse of a block diagonal matrix is block diagonal. -/
theorem blockDiagOff_inv {m r : ℕ}
    {M : Matrix (Fin m × Fin r) (Fin m × Fin r) ℝ}
    (hM : BlockDiagOff M) (hdiag : ∀ e, (blockPart M e e).det ≠ 0) :
    BlockDiagOff M⁻¹ := by
  have hP := blockFactorP_eq_zero_of_blockDiagOff hM
  have hdetM : M.det ≠ 0 := by
    rw [det_eq_prod_diag_mul_det_one_add M hdiag, hP]
    simpa using (Finset.prod_ne_zero_iff.mpr (fun e _ => hdiag e) :
      (∏ e : Fin r, (blockPart M e e).det) ≠ 0)
  have hinv := inv_eq_one_add_blockFactorP_inv_mul M hdiag hdetM
  rw [hP] at hinv
  have hone : (1 + (0 : Matrix (Fin m × Fin r) (Fin m × Fin r) ℝ))⁻¹ = 1 := by simp
  rw [hone, Matrix.one_mul] at hinv
  intro e f hef
  rw [hinv]
  have hb : blockPart (blockDiagInv M) e f =
      if e = f then (blockPart M e e)⁻¹ else 0 := by
    rw [blockDiagInv, blockPart_blockDiagonal]
  rw [hb, if_neg hef]

lemma blockPart_inv_eq_zero_of_blockDiagOff {m r : ℕ}
    {M : Matrix (Fin m × Fin r) (Fin m × Fin r) ℝ}
    (hM : BlockDiagOff M) (hdiag : ∀ e, (blockPart M e e).det ≠ 0)
    {e f : Fin r} (hef : e ≠ f) : blockPart M⁻¹ e f = 0 :=
  blockDiagOff_inv hM hdiag e f hef

lemma inv_entry_eq_zero_of_block_ne_of_blockDiagOff {m r : ℕ}
    {M : Matrix (Fin m × Fin r) (Fin m × Fin r) ℝ}
    (hM : BlockDiagOff M) (hdiag : ∀ e, (blockPart M e e).det ≠ 0)
    {x y : Fin m × Fin r} (hxy : x.2 ≠ y.2) : M⁻¹ x y = 0 := by
  have hzero := blockPart_inv_eq_zero_of_blockDiagOff hM hdiag hxy
  exact blockPart_eq_zero_iff.mp hzero x.1 y.1



/-- Logarithmic derivative of `det (D (1 + P))` split into the diagonal
block part `tr(D⁻¹ D')` and the cofactor/cycle part of `1 + P`. -/
theorem hasDerivAt_logdet_factor_blockZeroDiag {m r : ℕ}
    {D P : ℝ → Matrix (Fin m × Fin r) (Fin m × Fin r) ℝ}
    {D' P' : Matrix (Fin m × Fin r) (Fin m × Fin r) ℝ} {t0 : ℝ}
    (hDder : ∀ i j, HasDerivAt (fun t => D t i j) (D' i j) t0)
    (hPder : ∀ i j, HasDerivAt (fun t => P t i j) (P' i j) t0)
    (hD0 : BlockDiagOff (D t0))
    (hDdiag : ∀ e, (blockPart (D t0) e e).det ≠ 0)
    (hP'0 : BlockZeroDiag P')
    (hdetP : (1 + P t0).det ≠ 0) :
    HasDerivAt (fun t => Real.log |(D t * (1 + P t)).det|)
      ((∑ j : Fin m × Fin r, ∑ i : Fin m × Fin r, (D t0)⁻¹ j i * D' i j)
        + ∑ j : Fin m × Fin r, ∑ i : Fin m × Fin r,
            (1 + P t0)⁻¹ j i * P' i j) t0 := by
  have hPzero := blockFactorP_eq_zero_of_blockDiagOff hD0
  have hdetD0 : (D t0).det ≠ 0 := by
    rw [det_eq_prod_diag_mul_det_one_add (D t0) hDdiag, hPzero]
    simp only [add_zero, Matrix.det_one, mul_one]
    exact Finset.prod_ne_zero_iff.mpr (fun e _ => hDdiag e)
  have hDdet := hasDerivAt_det_entries hDder
  have hDlog := hasDerivAt_log_abs hDdet hdetD0
  have hPlog := hasDerivAt_logdet_one_add_blockZeroDiag hPder hdetP
  have hDval : (∑ j : Fin m × Fin r, ∑ i : Fin m × Fin r,
        (D t0).adjugate j i * D' i j) / (D t0).det =
      ∑ j : Fin m × Fin r, ∑ i : Fin m × Fin r, (D t0)⁻¹ j i * D' i j := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hinv : (D t0)⁻¹ j i = (D t0).adjugate j i / (D t0).det := by
      rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]
      field_simp [hdetD0]
    rw [hinv]
    ring
  have hPdet := hasDerivAt_det_one_add_blockZeroDiag hPder
  have hsum := hDlog.add hPlog
  rw [hDval] at hsum
  have hev : (fun t => Real.log |(D t).det| + Real.log |(1 + P t).det|)
      =ᶠ[𝓝 t0] fun t => Real.log |(D t * (1 + P t)).det| := by
    have hevD : ∀ᶠ t in 𝓝 t0, (D t).det ≠ 0 :=
      hDdet.continuousAt.eventually_ne hdetD0
    have hevP : ∀ᶠ t in 𝓝 t0, (1 + P t).det ≠ 0 :=
      hPdet.continuousAt.eventually_ne hdetP
    filter_upwards [hevD, hevP] with t htD htP
    rw [Matrix.det_mul, abs_mul]
    exact (Real.log_mul (abs_ne_zero.mpr htD) (abs_ne_zero.mpr htP)).symm
  exact hsum.congr_of_eventuallyEq hev.symm

/-- In the diagonal part `tr(D⁻¹ D')` of the split logarithmic derivative,
a nonzero term stays within a single block (no connecting edge). -/
theorem logdet_factor_D_term_same_block {m r : ℕ}
    {D D' : Matrix (Fin m × Fin r) (Fin m × Fin r) ℝ}
    (hD0 : BlockDiagOff D) (hDdiag : ∀ e, (blockPart D e e).det ≠ 0)
    {j i : Fin m × Fin r}
    (hterm : D⁻¹ j i * D' i j ≠ 0) : j.2 = i.2 := by
  have hinv : D⁻¹ j i ≠ 0 := left_ne_zero_of_mul hterm
  by_contra hne
  exact hinv (inv_entry_eq_zero_of_block_ne_of_blockDiagOff hD0 hDdiag hne)

end RieszChaos.ProofsB.S6
