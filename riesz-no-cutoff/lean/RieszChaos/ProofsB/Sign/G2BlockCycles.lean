module

public import RieszChaos.ProofsB.Sign.G2BlockCofactor

@[expose] public section

open Matrix Finset BigOperators

namespace RieszChaos.ProofsB.G2

variable {r n : ℕ}

/-! ## Cycle expansion of `det (1 + P)` -/

/-- **Cycle expansion (permutation term version).**  If the non-identity
permutation term of the determinant expansion of `1 + P` is nonzero, then
the block graph of `P` contains a block cycle. -/
lemma exists_blockPath_of_prod_ne_zero
    (P : Matrix (Fin n × Fin r) (Fin n × Fin r) ℝ)
    {σ : Equiv.Perm (Fin n × Fin r)} (hσ : σ ≠ 1)
    (hprod : ∏ x, (1 + P) (σ x) x ≠ 0) : ∃ a : Fin r, BlockPath P a a := by
  have hf : ∀ x, (1 + P) (σ x) x ≠ 0 :=
    fun x => (Finset.prod_ne_zero_iff.mp hprod) x (Finset.mem_univ x)
  have hxex : ∃ x, σ x ≠ x := by
    by_contra h
    push Not at h
    exact hσ (Equiv.ext h)
  obtain ⟨x0, hx0⟩ := hxex
  have hedge : ∀ x, σ x ≠ x → P (σ x) x ≠ 0 := by
    intro x hx
    have h := hf x
    rwa [Matrix.add_apply, Matrix.one_apply, ite_eq_right hx, zero_add] at h
  obtain ⟨i, hi0, -, hipow⟩ :=
    (Equiv.Perm.SameCycle.refl σ x0).exists_pow_eq''
  let p : ℕ → Prop := fun k => 0 < k ∧ (σ ^ k) x0 = x0
  have hex : ∃ k, p k := ⟨i, hi0, hipow⟩
  let m := Nat.find hex
  have hm : p m := Nat.find_spec hex
  have hmpos : 0 < m := hm.1
  have hmpow : (σ ^ m) x0 = x0 := hm.2
  have hmin : ∀ t, 0 < t → t < m → (σ ^ t) x0 ≠ x0 := by
    intro t ht0 htm hteq
    have hle : m ≤ t := Nat.find_min' hex ⟨ht0, hteq⟩
    omega
  have hmne1 : m ≠ 1 := by
    intro hm1
    have h : (σ ^ 1) x0 = x0 := by simpa [hm1] using hmpow
    exact hx0 (by simpa using h)
  have hm2 : 2 ≤ m := by omega
  have hnonfix : ∀ t < m, σ ((σ ^ t) x0) ≠ (σ ^ t) x0 := by
    intro t ht
    by_cases ht0 : t = 0
    · subst ht0
      simpa using hx0
    · intro hfix
      have htpos : 0 < t := Nat.pos_of_ne_zero ht0
      have hfixall : ∀ k, (σ ^ k) ((σ ^ t) x0) = (σ ^ t) x0 := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
            rw [pow_succ', Equiv.Perm.mul_apply, ih, hfix]
      have h1 : (σ ^ (m - t)) ((σ ^ t) x0) = (σ ^ m) x0 := by
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (le_of_lt ht)]
      have h2 : (σ ^ (m - t)) ((σ ^ t) x0) = (σ ^ t) x0 := hfixall (m - t)
      have htx : (σ ^ t) x0 = x0 := by
        rw [h2] at h1
        rw [h1, hmpow]
      exact hmin t htpos ht htx
  let b : ℕ → Fin r := fun t => ((σ ^ t) x0).2
  have hpath : ∀ t, 1 ≤ t → t ≤ m → BlockPath P (b 0) (b t) := by
    intro t ht1 htm
    induction t with
    | zero => omega
    | succ t ih =>
        by_cases ht0 : t = 0
        · subst ht0
          have hedge0 := hedge x0 hx0
          have hb0 : b 0 = x0.2 := by simp [b]
          have hb1 : b 1 = (σ x0).2 := by simp [b]
          rw [hb0, hb1]
          exact BlockPath.of_block (i := x0.1) (j := (σ x0).1) hedge0
        · have htpos : 1 ≤ t := Nat.succ_le_of_lt (Nat.pos_of_ne_zero ht0)
          have hprev := ih htpos (by omega)
          have htlt : t < m := by omega
          have hnf := hnonfix t htlt
          have he := hedge ((σ ^ t) x0) hnf
          have hpow : (σ ^ (t + 1)) x0 = σ ((σ ^ t) x0) := by
            rw [pow_succ', Equiv.Perm.mul_apply]
          have hb : b (t + 1) = (σ ((σ ^ t) x0)).2 := by simp [b, hpow]
          rw [hb]
          exact BlockPath.snoc hprev (i := ((σ ^ t) x0).1)
            (j := (σ ((σ ^ t) x0)).1) he
  have hcyc := hpath m (by omega) le_rfl
  have hbm : b m = b 0 := by simp [b, hmpow]
  rw [hbm] at hcyc
  exact ⟨b 0, hcyc⟩

/-- If every block cycle is absent, each non-identity permutation term in the
determinant expansion of `1 + P` vanishes. -/
lemma prod_one_add_eq_zero_of_perm_ne_one
    (P : Matrix (Fin n × Fin r) (Fin n × Fin r) ℝ)
    (hno : ∀ a : Fin r, ¬ BlockPath P a a)
    {σ : Equiv.Perm (Fin n × Fin r)} (hσ : σ ≠ 1) :
    ∏ x, (1 + P) (σ x) x = 0 := by
  by_contra hprod
  obtain ⟨a, ha⟩ := exists_blockPath_of_prod_ne_zero P hσ hprod
  exact hno a ha

/-- Cycle expansion of the determinant: if the block graph of `P` has no
cycles, then `det (1 + P) = 1`.  (Every non-constant permutation term
contains a cycle of off-diagonal block entries.) -/
theorem det_one_add_eq_one_of_noBlockCycle
    (P : Matrix (Fin n × Fin r) (Fin n × Fin r) ℝ) (hP : OffBlockDiag P)
    (hno : ∀ a : Fin r, ¬ BlockPath P a a) : (1 + P).det = 1 := by
  rw [Matrix.det_apply']
  have hdiag : ∀ x : Fin n × Fin r, (1 + P) x x = 1 := by
    intro x
    rw [Matrix.add_apply, Matrix.one_apply_eq]
    have hx : P x x = 0 := by
      have h := congrFun (congrFun (hP x.2) x.1) x.1
      simpa [blockEntry] using h
    rw [hx, add_zero]
  have h1term : ((Equiv.Perm.sign (1 : Equiv.Perm (Fin n × Fin r)) : ℤ) : ℝ) *
      ∏ x, (1 + P) ((1 : Equiv.Perm (Fin n × Fin r)) x) x = 1 := by
    simp [hdiag]
  rw [← Finset.add_sum_erase (Finset.univ : Finset (Equiv.Perm (Fin n × Fin r)))
    (fun σ => ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ x, (1 + P) (σ x) x)
    (Finset.mem_univ (1 : Equiv.Perm (Fin n × Fin r)))]
  have hzero : ∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin n × Fin r)),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ x, (1 + P) (σ x) x = 0 := by
    refine Finset.sum_eq_zero fun σ hσ => ?_
    have hne : σ ≠ 1 := (Finset.mem_erase.mp hσ).1
    rw [prod_one_add_eq_zero_of_perm_ne_one P hno hne, mul_zero]
  rw [hzero, add_zero, h1term]


/-- Explicit cofactor expansion of a block entry of `A⁻¹`:
`A = B (1 + P)` with `B = blockDiag A` and `P = blockPert A h`, so
`A⁻¹ = (1 + P)⁻¹ B⁻¹`.  Each summand contains the adjugate entry
`(1 + P).adjugate (i,a) (k,b)`, which is supported on block paths from `b`
to `a` when `a ≠ b`. -/
lemma blockEntry_inv_apply_eq (A : Matrix (Fin n × Fin r) (Fin n × Fin r) ℝ)
    (h : ∀ a : Fin r, (blockEntry A a a).det ≠ 0) (hA : A.det ≠ 0)
    (a b : Fin r) (i j : Fin n) :
    blockEntry A⁻¹ a b i j =
      ∑ c : Fin r, ∑ k : Fin n,
        blockEntry (1 + blockPert A h)⁻¹ a c i k *
          blockEntry (blockInv A h) c b k j := by
  rw [blockEntry_inv_eq A h hA a b]
  simp only [Matrix.sum_apply, Matrix.mul_apply]

theorem inv_apply_cofactor_block
    (A : Matrix (Fin n × Fin r) (Fin n × Fin r) ℝ)
    (h : ∀ a : Fin r, (blockEntry A a a).det ≠ 0) (hA : A.det ≠ 0)
    (i : Fin n) (a b : Fin r) (j : Fin n) :
    A⁻¹ (i, a) (j, b) =
      ∑ k : Fin n,
        (Ring.inverse (1 + blockPert A h).det) *
          (1 + blockPert A h).adjugate (i, a) (k, b) *
            (blockEntry A b b)⁻¹ k j := by
  change blockEntry A⁻¹ a b i j = _
  rw [blockEntry_inv_apply_eq A h hA a b i j, Finset.sum_eq_single b]
  · refine Finset.sum_congr rfl fun k _ => ?_
    have hM : blockEntry (1 + blockPert A h)⁻¹ a b i k =
        (1 + blockPert A h)⁻¹ (i, a) (k, b) := rfl
    rw [hM, one_add_pert_inv_apply A h (i, a) (k, b)]
    have hdiag : blockEntry (blockInv A h) b b k j =
        (blockEntry A b b)⁻¹ k j := by
      simp [blockEntry_blockInv]
    rw [hdiag]
  · intro c _ hcb
    have hc : blockEntry (blockInv A h) c b = 0 := by
      ext p q
      simp [blockEntry_blockInv, hcb]
    simp [hc]
  · intro hb
    exact (hb (Finset.mem_univ b)).elim


end RieszChaos.ProofsB.G2
