module

public import ChaosF.Section3.Proofs.GtAllExp
public import ChaosF.Section3.Proofs.GtSpeed
public import ChaosF.Section3.GroupsDefs

/-! # Counting the labels of a general test (`GtAllCount`)

The batch sizes `gt_b` of the abstract omission lemma `vc_abstract_counts`, and the count of the
labels hitting a test `g`, through a dominating test `g'` of the grid, whose mass is controlled by
`gt_mq g'` (`gt_mq_dom`). -/

@[expose] public section

open MeasureTheory Set Finset Classical
open scoped ENNReal

namespace ChaosF.Proofs

open ChaosF S3

/-- A general test is admissible for the mass bound `gg_mass`. -/
def GtOk (N : ℕ) (g : GTest) : Prop :=
  0 ≤ g.s ∧ 0 ≤ g.l ∧ g.s + g.l ≤ 3 * sc eH N ∧ 0 < g.B ∧ g.B ≤ g.U

/-- The batch size of a one-mark index of mass `q`. -/
noncomputable def gt_b (N : ℕ) (Cb q : ℝ) : ℕ :=
  ⌈Real.exp 2 * ((N : ℝ) * q)⌉₊ + ⌈Cb * Real.log N⌉₊

lemma gt_b_lt (N : ℕ) (hN : 2 ≤ N) (Cb q : ℝ) (hCb : 0 ≤ Cb) (hq : 0 ≤ q) :
    (gt_b N Cb q : ℝ) < Real.exp 2 * ((N : ℝ) * q) + Cb * Real.log N + 2 := by
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hlog : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have h1 : 0 ≤ Real.exp 2 * ((N : ℝ) * q) := by positivity
  have h2 : 0 ≤ Cb * Real.log N := mul_nonneg hCb hlog
  have a1 := Nat.ceil_lt_add_one h1
  have a2 := Nat.ceil_lt_add_one h2
  unfold gt_b
  push_cast
  linarith

lemma gt_b_pos (N : ℕ) (hN : 2 ≤ N) (Cb q : ℝ) (hCb : 0 < Cb) : 1 ≤ gt_b N Cb q := by
  unfold gt_b
  have hlog : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have : 0 < ⌈Cb * Real.log N⌉₊ := Nat.ceil_pos.2 (mul_pos hCb hlog)
  omega

lemma gt_b_ge (N : ℕ) (Cb q : ℝ) (hq : 0 ≤ q) :
    Real.exp 2 * ((N : ℝ) * q) ≤ (gt_b N Cb q : ℝ) := by
  unfold gt_b
  have h1 : 0 ≤ Real.exp 2 * ((N : ℝ) * q) := by positivity
  have := Nat.le_ceil (Real.exp 2 * ((N : ℝ) * q))
  push_cast
  have h0 : (0 : ℝ) ≤ ⌈Cb * Real.log N⌉₊ := Nat.cast_nonneg _
  linarith

/-- The count of the labels of `g` (outside `O₀`) hitting `g` at multiplier `16`, through a dominating
test `σ` of the family `Γ`. -/
lemma gt_count_le {N : ℕ} (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (Z : Config N) (O₀ : Finset (Fin N))
    (Γ : Finset GTest) (Cb C₁ : ℝ) (hC₁ : 0 ≤ C₁) (g : GTest) (K : ℝ)
    (hcnt : ∀ σ ∈ Γ, GtOk N σ →
      ((Finset.univ.filter fun j => j ∉ O₀ ∧ Z j ∈ gS φ t₀ σ 17).card : ℝ) <
        Real.exp 2 * ((N : ℝ) * (C₁ * gt_mq σ)) + Cb * Real.log N + 2)
    (hN : (N : ℝ) * gt_mq g ≤ K)
    (hdom : ∃ σ ∈ Γ, GtOk N σ ∧ gS φ t₀ g 16 ⊆ gS φ t₀ σ 17 ∧ gt_mq σ ≤ 128 * gt_mq g) :
    ((Finset.univ.filter fun j => j ∉ O₀ ∧ Z j ∈ gS φ t₀ g 16).card : ℝ) ≤
      Real.exp 2 * (128 * (C₁ * K)) + Cb * Real.log N + 2 := by
  obtain ⟨σ, hσ, hok, hsub, hmq⟩ := hdom
  have hc : (Finset.univ.filter fun j => j ∉ O₀ ∧ Z j ∈ gS φ t₀ g 16).card ≤
      (Finset.univ.filter fun j => j ∉ O₀ ∧ Z j ∈ gS φ t₀ σ 17).card := by
    apply Finset.card_le_card
    intro j hj
    rw [Finset.mem_filter] at hj ⊢
    exact ⟨hj.1, hj.2.1, hsub hj.2.2⟩
  have hc' : ((Finset.univ.filter fun j => j ∉ O₀ ∧ Z j ∈ gS φ t₀ g 16).card : ℝ) ≤
      ((Finset.univ.filter fun j => j ∉ O₀ ∧ Z j ∈ gS φ t₀ σ 17).card : ℝ) := by exact_mod_cast hc
  have h1 := hcnt σ hσ hok
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h2 : (N : ℝ) * (C₁ * gt_mq σ) ≤ 128 * (C₁ * K) := by
    have hgs : (N : ℝ) * gt_mq σ ≤ (N : ℝ) * (128 * gt_mq g) := mul_le_mul_of_nonneg_left hmq hN0
    have e1 : (N : ℝ) * (C₁ * gt_mq σ) = C₁ * ((N : ℝ) * gt_mq σ) := by ring
    have e2 : (N : ℝ) * (128 * gt_mq g) = 128 * ((N : ℝ) * gt_mq g) := by ring
    rw [e1]
    have h4 : C₁ * ((N : ℝ) * gt_mq σ) ≤ C₁ * (128 * K) := by
      apply mul_le_mul_of_nonneg_left _ hC₁
      linarith
    linarith
  have h3 : Real.exp 2 * ((N : ℝ) * (C₁ * gt_mq σ)) ≤ Real.exp 2 * (128 * (C₁ * K)) := by
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    linarith
  linarith

end ChaosF.Proofs
