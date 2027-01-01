module

public import VPFPChaos.Tracking.Interface.S2
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Tactic

/-!
# Determinant quadratic estimate for S2 phase-volume preservation

This file proves the finite-dimensional determinant estimate needed for Liouville's formula
in block S2: for a `C¹` endomorphism `E` of `Phase` with sufficiently small operator norm,
`det (1 + E) - 1 - trace E` is bounded by a constant times `‖E‖²`.  The proof uses the
Leibniz expansion of the determinant and an entrywise estimate; it performs no ODE analysis.
-/

@[expose] public section

noncomputable section

open CoulombCutoff
open scoped BigOperators
namespace VPFPChaos.Tracking.S2

/-- Elementary inequality `n + 1 ≤ 2 ^ n` used in the determinant remainder constants. -/
lemma trkS2_nat_succ_le_two_pow (n : ℕ) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      calc n + 1 + 1 ≤ 2 ^ n + 2 ^ n := by omega
        _ = 2 ^ (n + 1) := by ring

/-- If `|x i| ≤ δ ≤ 1` on a finite set `s`, then `∏ (1 + x i) - 1 - ∑ x i` is bounded
by `(2^{|s|} - 1 - |s|) δ²`. -/
lemma trkS2_prod_one_add_remainder_bound {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (x : ι → ℝ) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hx : ∀ i ∈ s, |x i| ≤ δ) :
    |(∏ i ∈ s, (1 + x i)) - 1 - ∑ i ∈ s, x i|
      ≤ ((2 : ℝ) ^ s.card - 1 - s.card) * δ ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have hx_s : ∀ i ∈ s, |x i| ≤ δ := fun i hi => hx i (Finset.mem_insert_of_mem hi)
      have hxa : |x a| ≤ δ := hx a (Finset.mem_insert_self a s)
      set P := ∏ i ∈ s, (1 + x i)
      set S := ∑ i ∈ s, x i
      set R := P - 1 - S
      have hR_bound := ih hx_s
      have hP : P = 1 + S + R := by ring
      have hprod : ∏ i ∈ insert a s, (1 + x i) = (1 + x a) * P := by
        rw [Finset.prod_insert ha]
      have hsum : ∑ i ∈ insert a s, x i = S + x a := by
        rw [Finset.sum_insert ha]
        ring
      have hR' : (1 + x a) * P - 1 - (S + x a) = R * (1 + x a) + x a * S := by
        rw [hP]; ring
      have hC_nn : 0 ≤ (2 : ℝ) ^ s.card - 1 - s.card := by
        have hnat := trkS2_nat_succ_le_two_pow s.card
        have hcast : (s.card : ℝ) + 1 ≤ (2 : ℝ) ^ s.card := by exact_mod_cast hnat
        linarith
      have hR_abs : |R| ≤ ((2 : ℝ) ^ s.card - 1 - s.card) * δ ^ 2 := by
        simpa [R, P, S] using hR_bound
      have h1xa : |1 + x a| ≤ 2 := by
        calc |1 + x a| = |x a + 1| := by rw [add_comm]
          _ ≤ |x a| + |1| := abs_add_le _ _
          _ = |x a| + 1 := by simp
          _ ≤ δ + 1 := by linarith
          _ ≤ 2 := by linarith
      have hS_abs : |S| ≤ (s.card : ℝ) * δ := by
        calc |S| = |∑ i ∈ s, x i| := rfl
          _ ≤ ∑ i ∈ s, |x i| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i ∈ s, δ := Finset.sum_le_sum hx_s
          _ = (s.card : ℝ) * δ := by simp
      have hterm1 : |R * (1 + x a)| ≤ ((2 : ℝ) ^ s.card - 1 - s.card) * δ ^ 2 * 2 := by
        rw [abs_mul]
        have hδ2_nn : 0 ≤ δ ^ 2 := sq_nonneg δ
        calc |R| * |1 + x a|
            ≤ (((2 : ℝ) ^ s.card - 1 - s.card) * δ ^ 2) * 2 := by
              exact mul_le_mul hR_abs h1xa (abs_nonneg _) (mul_nonneg hC_nn hδ2_nn)
          _ = ((2 : ℝ) ^ s.card - 1 - s.card) * δ ^ 2 * 2 := by ring
      have hterm2 : |x a * S| ≤ (s.card : ℝ) * δ ^ 2 := by
        rw [abs_mul]
        calc |x a| * |S| ≤ δ * ((s.card : ℝ) * δ) :=
              mul_le_mul hxa hS_abs (abs_nonneg _) hδ0
          _ = (s.card : ℝ) * δ ^ 2 := by ring
      have htotal : |R * (1 + x a) + x a * S|
          ≤ ((2 : ℝ) ^ s.card - 1 - s.card) * δ ^ 2 * 2 + (s.card : ℝ) * δ ^ 2 :=
        (abs_add_le _ _).trans (add_le_add hterm1 hterm2)
      have hgoal : ((2 : ℝ) ^ s.card - 1 - s.card) * δ ^ 2 * 2 + (s.card : ℝ) * δ ^ 2
          = ((2 : ℝ) ^ (insert a s).card - 1 - (insert a s).card) * δ ^ 2 := by
        rw [Finset.card_insert_of_notMem ha]
        push_cast
        ring
      rw [hprod, hsum, hR']
      exact htotal.trans_eq hgoal

/-- A permutation different from the identity has at least two distinct non-fixed points. -/
lemma trkS2_perm_nofix_two {ι : Type*} [Fintype ι] [DecidableEq ι]
    {σ : Equiv.Perm ι} (hσ : σ ≠ 1) :
    ∃ a b : ι, a ≠ b ∧ σ a ≠ a ∧ σ b ≠ b := by
  by_contra h
  have hno : ∀ a b : ι, a ≠ b → σ a ≠ a → ¬ (σ b ≠ b) := by
    intro a b hab ha hb
    exact h ⟨a, b, hab, ha, hb⟩
  apply hσ
  ext x
  by_contra hx
  have hne : σ x ≠ x := hx
  set y := σ x with hy
  have hxy : x ≠ y := by
    intro heq
    apply hne
    exact heq.symm
  have hyfix : σ y = y := by
    by_contra hyne
    exact hno x y hxy hne hyne
  have hinj : σ x = σ y := by rw [hy, hyfix]
  have hxy_eq : x = y := σ.injective hinj
  exact hxy hxy_eq

/-- For a non-identity permutation `σ`, the product over `i` of the entries
`(if σ i = i then 1 else 0) + A (σ i) i` is quadratic in the entry bound `δ`. -/
lemma trkS2_perm_prod_entry_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hA : ∀ i j, |A i j| ≤ δ) {σ : Equiv.Perm ι} (hσ : σ ≠ 1) :
    |∏ i, ((if σ i = i then (1 : ℝ) else 0) + A (σ i) i)|
      ≤ (2 : ℝ) ^ Fintype.card ι * δ ^ 2 := by
  classical
  obtain ⟨a, b, hab, hσa, hσb⟩ := trkS2_perm_nofix_two hσ
  let f : ι → ℝ := fun i => (if σ i = i then (1 : ℝ) else 0) + A (σ i) i
  have hfa : |f a| ≤ δ := by
    have : f a = A (σ a) a := by simp [f, hσa]
    rw [this]; exact hA _ _
  have hfb : |f b| ≤ δ := by
    have : f b = A (σ b) b := by simp [f, hσb]
    rw [this]; exact hA _ _
  have hf2 : ∀ i, |f i| ≤ 2 := by
    intro i
    have hit : |if σ i = i then (1 : ℝ) else 0| ≤ 1 := by
      split_ifs <;> norm_num
    calc |f i| = |(if σ i = i then (1 : ℝ) else 0) + A (σ i) i| := rfl
      _ ≤ |if σ i = i then (1 : ℝ) else 0| + |A (σ i) i| := abs_add_le _ _
      _ ≤ 1 + δ := add_le_add hit (hA _ _)
      _ ≤ 2 := by linarith
  set rest := (Finset.univ.erase a).erase b
  have hsplit : ∏ i, |f i| = |f a| * |f b| * ∏ i ∈ rest, |f i| := by
    rw [← Finset.mul_prod_erase Finset.univ (fun i => |f i|) (Finset.mem_univ a)]
    have hb_mem : b ∈ Finset.univ.erase a := by
      simp [hab.symm]
    rw [← Finset.mul_prod_erase (Finset.univ.erase a) (fun i => |f i|) hb_mem]
    simp [rest, mul_assoc]
  have hrest_bound : ∏ i ∈ rest, |f i| ≤ (2 : ℝ) ^ Fintype.card ι := by
    have h1 : ∏ i ∈ rest, |f i| ≤ ∏ i ∈ rest, (2 : ℝ) := by
      exact Finset.prod_le_prod₀ (fun i _ => abs_nonneg (f i)) (fun i _ => hf2 i)
    have h2 : ∏ i ∈ rest, (2 : ℝ) = (2 : ℝ) ^ rest.card := by
      exact Finset.prod_const (2 : ℝ)
    rw [h2] at h1
    exact h1.trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by
      calc rest.card ≤ (Finset.univ : Finset ι).card := Finset.card_le_univ rest
        _ = Fintype.card ι := Finset.card_univ))
  have hf_abs : ∏ i, |f i| ≤ (2 : ℝ) ^ Fintype.card ι * δ ^ 2 := by
    rw [hsplit]
    have hδ2 : 0 ≤ δ ^ 2 := sq_nonneg δ
    calc |f a| * |f b| * ∏ i ∈ rest, |f i|
        ≤ δ * δ * (2 : ℝ) ^ Fintype.card ι := by
          gcongr
    _ = (2 : ℝ) ^ Fintype.card ι * δ ^ 2 := by ring
  simpa [f, Finset.abs_prod] using hf_abs

/-- Entrywise quadratic determinant bound: if `|A i j| ≤ δ ≤ 1`, then
`|det (1 + A) - 1 - tr A| ≤ C δ²` with a constant depending only on the index type. -/
lemma trkS2_det_one_add_entry_bound {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : Matrix ι ι ℝ) (δ : ℝ), 0 ≤ δ → δ ≤ 1 →
      (∀ i j, |A i j| ≤ δ) → |(1 + A).det - 1 - A.trace| ≤ C * δ ^ 2 := by
  classical
  refine ⟨(2 : ℝ) ^ Fintype.card ι * (1 + Fintype.card (Equiv.Perm ι)), by positivity, ?_⟩
  intro A δ hδ0 hδ1 hA
  let P : Equiv.Perm ι → ℝ := fun σ =>
    ∏ i, ((if σ i = i then (1 : ℝ) else 0) + A (σ i) i)
  have hP_id : P 1 = ∏ i, (1 + A i i) := by
    simp [P]
  have hdet : (1 + A).det = ∑ σ, (Equiv.Perm.sign σ : ℝ) * P σ := by
    rw [Matrix.det_apply']
    refine Finset.sum_congr rfl fun σ _ => ?_
    congr 1
  have hsum_split : (∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℝ) * P σ) =
      P 1 + ∑ σ ∈ (Finset.univ.erase (1 : Equiv.Perm ι)),
        (Equiv.Perm.sign σ : ℝ) * P σ := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Equiv.Perm ι))]
    simp [Equiv.Perm.sign_one, P]
  have htrace : A.trace = ∑ i, A i i := by
    simp [Matrix.trace, Matrix.diag]
  have hrem : |∑ σ ∈ (Finset.univ.erase (1 : Equiv.Perm ι)),
        (Equiv.Perm.sign σ : ℝ) * P σ|
      ≤ (2 : ℝ) ^ Fintype.card ι * (Fintype.card (Equiv.Perm ι) : ℝ) * δ ^ 2 := by
    have h1 : |∑ σ ∈ (Finset.univ.erase (1 : Equiv.Perm ι)),
        (Equiv.Perm.sign σ : ℝ) * P σ|
        ≤ ∑ σ ∈ (Finset.univ.erase (1 : Equiv.Perm ι)),
          |(Equiv.Perm.sign σ : ℝ) * P σ| := Finset.abs_sum_le_sum_abs _ _
    refine h1.trans ?_
    have h2 : ∑ σ ∈ (Finset.univ.erase (1 : Equiv.Perm ι)),
          |(Equiv.Perm.sign σ : ℝ) * P σ|
        ≤ ∑ σ ∈ (Finset.univ.erase (1 : Equiv.Perm ι)),
          ((2 : ℝ) ^ Fintype.card ι * δ ^ 2) := by
      refine Finset.sum_le_sum fun σ hσ => ?_
      rw [abs_mul]
      have hsign : |(Equiv.Perm.sign σ : ℝ)| = 1 := by
        -- sign coerces from ℤˣ to ℤ to ℝ
        have h := abs_unit_intCast (α := ℝ) (Equiv.Perm.sign σ)
        -- h : |↑(↑(sign σ))| = 1
        exact h
      rw [hsign, one_mul]
      have hσne : σ ≠ 1 := by
        intro h; exact (Finset.mem_erase.mp hσ).1 h
      exact trkS2_perm_prod_entry_bound A δ hδ0 hδ1 hA hσne
    refine h2.trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Finset.univ.erase (1 : Equiv.Perm ι)).card : ℝ) ≤
        (Fintype.card (Equiv.Perm ι) : ℝ) := by
      exact_mod_cast Finset.card_le_univ _
    have hbase_nn : 0 ≤ (2 : ℝ) ^ Fintype.card ι * δ ^ 2 :=
      mul_nonneg (pow_nonneg (by norm_num) _) (sq_nonneg δ)
    nlinarith
  have hid : |∏ i, (1 + A i i) - 1 - ∑ i, A i i|
      ≤ ((2 : ℝ) ^ Fintype.card ι - 1 - Fintype.card ι) * δ ^ 2 := by
    have h := trkS2_prod_one_add_remainder_bound (Finset.univ) (fun i => A i i) δ hδ0 hδ1
      (fun i _ => hA i i)
    simpa using h
  have hC_nonneg : 0 ≤ (2 : ℝ) ^ Fintype.card ι - 1 - Fintype.card ι := by
    have hnat := trkS2_nat_succ_le_two_pow (Fintype.card ι)
    have hcast : (Fintype.card ι : ℝ) + 1 ≤ (2 : ℝ) ^ Fintype.card ι := by exact_mod_cast hnat
    linarith
  have hdetdiff : (1 + A).det - 1 - A.trace =
      (P 1 - 1 - A.trace) + ∑ σ ∈ (Finset.univ.erase (1 : Equiv.Perm ι)),
        (Equiv.Perm.sign σ : ℝ) * P σ := by
    rw [hdet, hsum_split]
    ring
  rw [hdetdiff]
  calc |(P 1 - 1 - A.trace) + ∑ σ ∈ (Finset.univ.erase (1 : Equiv.Perm ι)),
        (Equiv.Perm.sign σ : ℝ) * P σ|
      ≤ |P 1 - 1 - A.trace| + |∑ σ ∈ (Finset.univ.erase (1 : Equiv.Perm ι)),
        (Equiv.Perm.sign σ : ℝ) * P σ| := abs_add_le _ _
    _ ≤ ((2 : ℝ) ^ Fintype.card ι - 1 - Fintype.card ι) * δ ^ 2 +
        (2 : ℝ) ^ Fintype.card ι * (Fintype.card (Equiv.Perm ι) : ℝ) * δ ^ 2 :=
        add_le_add (by rw [hP_id, htrace]; exact hid) hrem
    _ ≤ ((2 : ℝ) ^ Fintype.card ι * (1 + Fintype.card (Equiv.Perm ι))) * δ ^ 2 := by
        have hδ2 : 0 ≤ δ ^ 2 := sq_nonneg δ
        have h1 : (2 : ℝ) ^ Fintype.card ι - 1 - Fintype.card ι ≤
            (2 : ℝ) ^ Fintype.card ι := by linarith [show (1:ℝ) + Fintype.card ι ≥ 0 by positivity]
        nlinarith [hδ2, hC_nonneg]


/-- On continuous linear endomorphisms of `Phase`, `det (1 + E) = 1 + tr E + O(‖E‖²)`
for `‖E‖` small, with a uniform constant. -/
lemma trkS2_det_one_add_small_bound :
    ∃ δ0 C : ℝ, 0 < δ0 ∧ 0 ≤ C ∧ ∀ E : Phase →L[ℝ] Phase, ‖E‖ ≤ δ0 →
      |LinearMap.det ((1 + E : Phase →L[ℝ] Phase) : Phase →ₗ[ℝ] Phase) - 1
        - LinearMap.trace ℝ Phase (E : Phase →ₗ[ℝ] Phase)| ≤ C * ‖E‖ ^ 2 := by
  classical
  let b := Module.finBasis ℝ Phase
  -- coordinate bound
  let ci : Fin (Module.finrank ℝ Phase) → (Phase →L[ℝ] ℝ) :=
    fun i => LinearMap.toContinuousLinearMap (b.coord i)
  let Cc : ℝ := ∑ i, ‖ci i‖
  have hCc_nn : 0 ≤ Cc := Finset.sum_nonneg (fun i _ => norm_nonneg _)
  have hcoord : ∀ (i : Fin (Module.finrank ℝ Phase)) (x : Phase),
      |b.coord i x| ≤ Cc * ‖x‖ := by
    intro i x
    have h1 : |b.coord i x| ≤ ‖ci i‖ * ‖x‖ := by
      have := (ci i).le_opNorm x
      simpa [ci, Real.norm_eq_abs] using this
    have h2 : ‖ci i‖ ≤ Cc := Finset.single_le_sum
      (f := fun j => ‖ci j‖) (fun j _ => norm_nonneg _) (Finset.mem_univ i)
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg x))
  -- basis bound
  let Cb : ℝ := ∑ j, ‖b j‖
  have hCb_nn : 0 ≤ Cb := Finset.sum_nonneg (fun j _ => norm_nonneg _)
  have hbasis : ∀ j : Fin (Module.finrank ℝ Phase), ‖b j‖ ≤ Cb := by
    intro j
    exact Finset.single_le_sum (f := fun j => ‖b j‖) (fun j _ => norm_nonneg _)
      (Finset.mem_univ j)
  let Ce : ℝ := Cc * Cb
  have hCe_nn : 0 ≤ Ce := mul_nonneg hCc_nn hCb_nn
  let δ0 : ℝ := 1 / (Ce + 1)
  have hδ0_pos : 0 < δ0 := by positivity
  -- matrix entry bound and determinant bound
  let A : (Phase →L[ℝ] Phase) → Matrix (Fin (Module.finrank ℝ Phase))
      (Fin (Module.finrank ℝ Phase)) ℝ :=
    fun E => LinearMap.toMatrix b b (E : Phase →ₗ[ℝ] Phase)
  have hA_apply : ∀ (E : Phase →L[ℝ] Phase) (i j : Fin (Module.finrank ℝ Phase)),
      A E i j = b.coord i (E (b j)) := by
    intro E i j
    simp [A, LinearMap.toMatrix_apply, Module.Basis.coord_apply]
  have hA_bound : ∀ E : Phase →L[ℝ] Phase, ‖E‖ ≤ δ0 →
      ∀ i j, |A E i j| ≤ Ce * ‖E‖ := by
    intro E hE i j
    rw [hA_apply]
    have h1 := hcoord i (E (b j))
    have h2 : ‖E (b j)‖ ≤ ‖E‖ * ‖b j‖ := (E).le_opNorm (b j)
    have h3 : ‖E‖ * ‖b j‖ ≤ ‖E‖ * Cb := mul_le_mul_of_nonneg_left (hbasis j) (norm_nonneg _)
    calc |b.coord i (E (b j))| ≤ Cc * ‖E (b j)‖ := h1
      _ ≤ Cc * (‖E‖ * ‖b j‖) := mul_le_mul_of_nonneg_left h2 hCc_nn
      _ ≤ Cc * (‖E‖ * Cb) := mul_le_mul_of_nonneg_left h3 hCc_nn
      _ = Ce * ‖E‖ := by simp [Ce]; ring
  have hδ1 : ∀ E : Phase →L[ℝ] Phase, ‖E‖ ≤ δ0 → Ce * ‖E‖ ≤ 1 := by
    intro E hE
    have hmul : Ce * ‖E‖ ≤ Ce * δ0 := mul_le_mul_of_nonneg_left hE hCe_nn
    have hδle : Ce * δ0 ≤ 1 := by
      have hpos : 0 < Ce + 1 := by positivity
      calc Ce * δ0 = Ce / (Ce + 1) := by
            rw [show δ0 = 1 / (Ce + 1) from rfl, div_eq_mul_inv, div_eq_mul_inv, one_mul]
        _ ≤ 1 := by
            rw [div_le_one hpos]
            linarith
    exact hmul.trans hδle
  obtain ⟨Cdet, hCdet_nn, hCdet⟩ :=
    trkS2_det_one_add_entry_bound (ι := Fin (Module.finrank ℝ Phase))
  refine ⟨δ0, Cdet * Ce ^ 2, hδ0_pos, mul_nonneg hCdet_nn (sq_nonneg Ce), ?_⟩
  intro E hE
  have hδ_nn : 0 ≤ Ce * ‖E‖ := mul_nonneg hCe_nn (norm_nonneg _)
  have hδ_le1 : Ce * ‖E‖ ≤ 1 := hδ1 E hE
  have hAbound := hA_bound E hE
  have hdet := hCdet (A E) (Ce * ‖E‖) hδ_nn hδ_le1 (fun i j => hAbound i j)
  -- identify determinant and trace
  have hmat_one : (1 : Matrix (Fin (Module.finrank ℝ Phase))
        (Fin (Module.finrank ℝ Phase)) ℝ) + A E =
      LinearMap.toMatrix b b ((1 + E : Phase →L[ℝ] Phase) : Phase →ₗ[ℝ] Phase) := by
    have hsum : ((1 + E : Phase →L[ℝ] Phase) : Phase →ₗ[ℝ] Phase) =
        ((1 : Phase →L[ℝ] Phase) : Phase →ₗ[ℝ] Phase) + (E : Phase →ₗ[ℝ] Phase) := rfl
    have hAeq : A E = LinearMap.toMatrix b b (E : Phase →ₗ[ℝ] Phase) := rfl
    rw [hAeq, hsum, map_add]
    congr 1
    ext i j
    rw [LinearMap.toMatrix_apply]
    have hb : ((1 : Phase →L[ℝ] Phase) : Phase →ₗ[ℝ] Phase) (b j) = b j := rfl
    rw [hb, Module.Basis.repr_self, Finsupp.single_apply]
    rfl
  have hdet_eq : (1 + A E).det =
      LinearMap.det ((1 + E : Phase →L[ℝ] Phase) : Phase →ₗ[ℝ] Phase) := by
    rw [hmat_one, LinearMap.det_toMatrix]
  have htrace_eq : (A E).trace =
      LinearMap.trace ℝ Phase (E : Phase →ₗ[ℝ] Phase) := by
    simpa [A] using (LinearMap.trace_eq_matrix_trace ℝ b (E : Phase →ₗ[ℝ] Phase)).symm
  have hmain := hdet
  rw [hdet_eq, htrace_eq] at hmain
  have hδ2 : (Ce * ‖E‖) ^ 2 = Ce ^ 2 * ‖E‖ ^ 2 := by ring
  rw [hδ2] at hmain
  calc |LinearMap.det ((1 + E : Phase →L[ℝ] Phase) : Phase →ₗ[ℝ] Phase) - 1
        - LinearMap.trace ℝ Phase (E : Phase →ₗ[ℝ] Phase)|
      ≤ Cdet * (Ce ^ 2 * ‖E‖ ^ 2) := hmain
    _ = (Cdet * Ce ^ 2) * ‖E‖ ^ 2 := by ring

end VPFPChaos.Tracking.S2
