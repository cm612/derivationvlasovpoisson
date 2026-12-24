module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Order.Monotone

/-! # Part F, Section 3: partition of an interval by a continuous nondecreasing function (helper of `SparseCell`)

For a continuous nondecreasing `G` on `[a,b]` with `G a = 0`, the levels `k n` are attained at a monotone family of points,
which cut `[a,b]` into `M ≤ 1 + G(b)/n` pieces on each of which `G` increases by at most (exactly, except the last) `n`. -/

@[expose] public section

namespace ChaosF.Proofs

open Set Filter Topology

/-- The first point of `[a,b]` where `G` reaches `y`. -/
noncomputable def pTau (G : ℝ → ℝ) (a b y : ℝ) : ℝ := sInf {x | x ∈ Icc a b ∧ y ≤ G x}

lemma pTau_mem {G : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hG : ContinuousOn G (Icc a b)) (ha : G a = 0) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ G b) :
    pTau G a b y ∈ Icc a b ∧ G (pTau G a b y) = y := by
  set S := {x | x ∈ Icc a b ∧ y ≤ G x} with hS
  have hSclosed : IsClosed S := by
    have : S = Icc a b ∩ G ⁻¹' Ici y := by ext x; simp [hS]
    rw [this]
    exact hG.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hne : S.Nonempty := ⟨b, ⟨⟨hab, le_rfl⟩, hy1⟩⟩
  have hbdd : BddBelow S := ⟨a, fun x hx => hx.1.1⟩
  have hmem : pTau G a b y ∈ S := hSclosed.csInf_mem hne hbdd
  have hτ : pTau G a b y ∈ Icc a b := hmem.1
  have hge : y ≤ G (pTau G a b y) := hmem.2
  have hle : G (pTau G a b y) ≤ y := by
    rcases eq_or_lt_of_le hτ.1 with h | h
    · rw [← h, ha]; exact hy0
    · have hU : IsClosed (Icc a b ∩ G ⁻¹' Iic y) :=
        hG.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
      have hsub : Ico a (pTau G a b y) ⊆ Icc a b ∩ G ⁻¹' Iic y := by
        intro x hx
        have hxI : x ∈ Icc a b := ⟨hx.1, le_trans hx.2.le hτ.2⟩
        refine ⟨hxI, ?_⟩
        have hnot : x ∉ S := by
          intro hxS
          have := csInf_le hbdd hxS
          exact absurd hx.2 (not_lt.2 this)
        simp only [hS, Set.mem_ofPred_eq, not_and, not_le] at hnot
        exact le_of_lt (hnot hxI)
      have hcl := closure_minimal hsub hU
      have hmemcl : pTau G a b y ∈ closure (Ico a (pTau G a b y)) := by
        rw [closure_Ico h.ne]; exact right_mem_Icc.2 hτ.1
      exact (hcl hmemcl).2
  exact ⟨hτ, le_antisymm hle hge⟩

lemma pTau_mono {G : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) {y y' : ℝ} (hyy : y ≤ y') (hy' : y' ≤ G b) :
    pTau G a b y ≤ pTau G a b y' := by
  have hne : {x | x ∈ Icc a b ∧ y' ≤ G x}.Nonempty := ⟨b, ⟨⟨hab, le_rfl⟩, hy'⟩⟩
  have hbdd : BddBelow {x | x ∈ Icc a b ∧ y ≤ G x} := ⟨a, fun x hx => hx.1.1⟩
  apply csInf_le_csInf hbdd hne
  intro x hx
  exact ⟨hx.1, hyy.trans hx.2⟩

/-- The partition: `a = σ 0 < σ 1 < ⋯ < σ M = b`, the increments of `G` are at most `n`, `(M-1) n ≤ G b ≤ M n`. -/
lemma part_seq {G : ℝ → ℝ} {a b n : ℝ} (hab : a < b) (hn : 0 < n) (hG : ContinuousOn G (Icc a b))
    (hmono : MonotoneOn G (Icc a b)) (ha : G a = 0) :
    ∃ (M : ℕ) (σ : ℕ → ℝ), 1 ≤ M ∧ σ 0 = a ∧ σ M = b ∧ (∀ k ≤ M, σ k ∈ Icc a b) ∧
      (∀ k < M, σ k < b) ∧ (∀ k < M, σ k < σ (k + 1)) ∧
      (∀ k < M, G (σ (k + 1)) - G (σ k) ≤ n) ∧ ((M : ℝ) - 1) * n ≤ G b ∧ G b ≤ (M : ℝ) * n ∧
      (M : ℝ) * n ≤ G b + n := by
  have hTnn : 0 ≤ G b := by
    have := hmono (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hab.le
    linarith
  set T := G b with hT
  set x := T / n with hx
  have hx0 : 0 ≤ x := div_nonneg hTnn hn.le
  have hTx : T = x * n := by rw [hx]; field_simp
  set c := ⌈x⌉₊ with hc
  have hcx : x ≤ c := Nat.le_ceil x
  have hcx2 : (c : ℝ) < x + 1 := Nat.ceil_lt_add_one hx0
  set M := max 1 c with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  -- the key numerical facts
  have hF2 : ((M : ℝ) - 1) * n ≤ T ∧ (M : ℝ) * n ≤ T + n := by
    rcases Nat.eq_zero_or_pos c with h0 | hpos
    · have hMe : M = 1 := by rw [hM, h0]; simp
      rw [hMe]
      constructor
      · simp; exact hTnn
      · simp; linarith
    · have hMe : M = c := by rw [hM]; exact max_eq_right hpos
      rw [hMe]
      constructor
      · have : ((c : ℝ) - 1) < x := by linarith
        nlinarith
      · nlinarith
  have hF3 : ∀ k : ℕ, 1 ≤ k → k < M → (k : ℝ) * n < T := by
    intro k hk1 hkM
    have hc2 : 2 ≤ c := by
      by_contra hh
      have : M = 1 := by rw [hM]; simp; omega
      omega
    have hMe : M = c := by rw [hM]; exact max_eq_right (by omega)
    have hkc : k + 1 ≤ c := by omega
    have hkc' : (k : ℝ) + 1 ≤ c := by exact_mod_cast hkc
    have : (k : ℝ) < x := by linarith
    rw [hTx]
    exact mul_lt_mul_of_pos_right this hn
  have hF4 : T ≤ (M : ℝ) * n := by
    have : x ≤ M := hcx.trans (by exact_mod_cast le_max_right _ _)
    rw [hTx]; exact mul_le_mul_of_nonneg_right this hn.le
  have hF5 : M = 1 → T ≤ n := by
    intro h1
    have : x ≤ 1 := by
      have : (c : ℝ) ≤ 1 := by
        have : c ≤ 1 := by rw [hM] at h1; omega
        exact_mod_cast this
      linarith
    rw [hTx]; nlinarith
  set σ : ℕ → ℝ := fun k => if k = 0 then a else if k < M then pTau G a b ((k : ℝ) * n) else b with hσ
  have hσ0 : σ 0 = a := by simp [hσ]
  have hσM : σ M = b := by
    simp only [hσ]
    rw [if_neg (by omega), if_neg (lt_irrefl M)]
  have hσpos : ∀ k : ℕ, 1 ≤ k → k < M → σ k ∈ Icc a b ∧ G (σ k) = (k : ℝ) * n := by
    intro k hk1 hkM
    have hk0 : k ≠ 0 := by omega
    have hy0 : 0 ≤ (k : ℝ) * n := by positivity
    have hy1 : (k : ℝ) * n ≤ T := (hF3 k hk1 hkM).le
    have := pTau_mem hab.le hG ha hy0 (by simpa [hT] using hy1)
    simp only [hσ, if_neg hk0, if_pos hkM]
    exact this
  have hmemσ : ∀ k ≤ M, σ k ∈ Icc a b := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · rw [h0, hσ0]; exact ⟨le_rfl, hab.le⟩
    rcases lt_or_eq_of_le hk with hlt | heq
    · exact (hσpos k hpos hlt).1
    · rw [heq, hσM]; exact ⟨hab.le, le_rfl⟩
  have hGσ0 : G (σ 0) = 0 := by rw [hσ0, ha]
  -- strict monotonicity of the points, from the values of `G`
  have key : ∀ k < M, G (σ k) < G (σ (k + 1)) → σ k < σ (k + 1) := by
    intro k hkM hgt
    by_contra hcon
    push Not at hcon
    have := hmono (hmemσ (k + 1) (by omega)) (hmemσ k (by omega)) hcon
    linarith
  have hlt : ∀ k < M, σ k < σ (k + 1) := by
    intro k hkM
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · subst h0
      rcases Nat.lt_or_ge 1 M with hM2 | hM2
      · apply key 0 hkM
        rw [hGσ0]
        have h1 : G (σ 1) = (1 : ℝ) * n := by
          have := (hσpos 1 le_rfl hM2).2
          simpa using this
        show 0 < G (σ 1)
        rw [h1]; linarith
      · have hM1' : M = 1 := by omega
        have h1 : (0 : ℕ) + 1 = M := by omega
        rw [h1, hσM, hσ0]; exact hab
    · have hk1 : 1 ≤ k := hpos
      apply key k hkM
      rcases lt_or_eq_of_le (show k + 1 ≤ M by omega) with h1 | h1
      · rw [(hσpos k hk1 hkM).2, (hσpos (k + 1) (by omega) h1).2]
        have : (k : ℝ) < ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
        exact mul_lt_mul_of_pos_right this hn
      · rw [(hσpos k hk1 hkM).2, h1, hσM]
        exact hF3 k hk1 hkM
  -- the increments of `G` are at most `n`
  have hinc : ∀ k < M, G (σ (k + 1)) - G (σ k) ≤ n := by
    intro k hkM
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · subst h0
      rw [hGσ0]
      rcases Nat.lt_or_ge 1 M with hM2 | hM2
      · have h1 : G (σ 1) = (1 : ℝ) * n := by
          have := (hσpos 1 le_rfl hM2).2
          simpa using this
        show G (σ 1) - 0 ≤ n
        rw [h1]; linarith
      · have hM1' : M = 1 := by omega
        have h1 : (0 : ℕ) + 1 = M := by omega
        rw [h1, hσM]
        have := hF5 hM1'
        linarith
    · have hk1 : 1 ≤ k := hpos
      rcases lt_or_eq_of_le (show k + 1 ≤ M by omega) with h1 | h1
      · rw [(hσpos k hk1 hkM).2, (hσpos (k + 1) (by omega) h1).2]
        push_cast; linarith
      · rw [(hσpos k hk1 hkM).2, h1, hσM]
        have h5 : G b ≤ (M : ℝ) * n := hF4
        have hM' : (M : ℝ) = (k : ℝ) + 1 := by rw [← h1]; push_cast; ring
        have h6 : ((k : ℝ) + 1) * n = (k : ℝ) * n + n := by ring
        rw [hM', h6] at h5
        push_cast
        linarith
  have hσlt : ∀ k < M, σ k < b := by
    intro k hkM
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · rw [h0, hσ0]; exact hab
    · have hk1 : 1 ≤ k := hpos
      rcases lt_or_eq_of_le (hmemσ k hkM.le).2 with h | h
      · exact h
      · exfalso
        have h2 := (hσpos k hk1 hkM).2
        rw [h] at h2
        have h3 : (k : ℝ) * n < G b := hF3 k hk1 hkM
        linarith
  exact ⟨M, σ, hM1, hσ0, hσM, hmemσ, hσlt, hlt, hinc, hF2.1, hF4, hF2.2⟩

end ChaosF.Proofs
