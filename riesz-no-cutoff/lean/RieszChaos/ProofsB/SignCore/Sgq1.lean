module

public import RieszChaos.ProofsB.SignCore.SgqBasic

/-! # Q1: products of attached functions (helper `sgq1_lvl0`: the order-zero part) -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set

variable {ι κ P : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {U : P → Set (ι × κ → ℝ)} {W : P → Finset ι → (ι × κ → ℝ) → ℝ}

/-- The order-zero part of a product. -/
theorem sgq1_lvl0 (w : SgqWeight U W) {b₁ b₂ : P → ℝ} (h₁b : ∀ p, 0 ≤ b₁ p)
    (h₂b : ∀ p, 0 ≤ b₂ p) {E₁ E₂ : Finset ι} (hE : (E₁ ∩ E₂).Nonempty)
    {g₁ g₂ : P → (ι × κ → ℝ) → ℝ}
    (h₁ : (∀ p, ContDiffOn ℝ (⊤ : ℕ∞) (g₁ p) (U p)) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ p, ∀ x ∈ U p, |g₁ p x| ≤ C * b₁ p * W p E₁ x)
    (h₂ : (∀ p, ContDiffOn ℝ (⊤ : ℕ∞) (g₂ p) (U p)) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ p, ∀ x ∈ U p, |g₂ p x| ≤ C * b₂ p * W p E₂ x) :
    (∀ p, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g₁ p x * g₂ p x) (U p)) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ p, ∀ x ∈ U p,
        |g₁ p x * g₂ p x| ≤ C * (b₁ p * b₂ p) * W p (E₁ ∪ E₂) x := by
  obtain ⟨hs₁, C₁, hC₁, hb₁⟩ := h₁
  obtain ⟨hs₂, C₂, hC₂, hb₂⟩ := h₂
  obtain ⟨Cw, hCw, hw⟩ := w.mul
  refine ⟨fun p => (hs₁ p).mul (hs₂ p), C₁ * C₂ * Cw,
    mul_nonneg (mul_nonneg hC₁ hC₂) hCw, fun p x hx => ?_⟩
  rw [abs_mul]
  have hW := hw p x hx E₁ E₂ hE
  have hprod : |g₁ p x| * |g₂ p x| ≤ (C₁ * b₁ p * W p E₁ x) * (C₂ * b₂ p * W p E₂ x) :=
    mul_le_mul (hb₁ p x hx) (hb₂ p x hx) (abs_nonneg _)
      (mul_nonneg (mul_nonneg hC₁ (h₁b p)) (w.nonneg p E₁ x))
  calc |g₁ p x| * |g₂ p x| ≤ (C₁ * b₁ p * W p E₁ x) * (C₂ * b₂ p * W p E₂ x) := hprod
    _ = C₁ * C₂ * (b₁ p * b₂ p) * (W p E₁ x * W p E₂ x) := by ring
    _ ≤ C₁ * C₂ * (b₁ p * b₂ p) * (Cw * W p (E₁ ∪ E₂) x) :=
        mul_le_mul_of_nonneg_left hW
          (mul_nonneg (mul_nonneg hC₁ hC₂) (mul_nonneg (h₁b p) (h₂b p)))
    _ = C₁ * C₂ * Cw * (b₁ p * b₂ p) * W p (E₁ ∪ E₂) x := by ring

/-- Q1. Products of attached functions. -/
theorem sgq_mul (w : SgqWeight U W) {b₁ b₂ : P → ℝ} (h₁ : ∀ p, 0 ≤ b₁ p) (h₂ : ∀ p, 0 ≤ b₂ p)
    {m : ℕ} {E₁ E₂ : Finset ι} (hE : (E₁ ∩ E₂).Nonempty) {g₁ g₂ : P → (ι × κ → ℝ) → ℝ}
    (hg₁ : SgqCl U W b₁ m E₁ g₁) (hg₂ : SgqCl U W b₂ m E₂ g₂) :
    SgqCl U W (fun p => b₁ p * b₂ p) m (E₁ ∪ E₂) (fun p x => g₁ p x * g₂ p x) := by
  induction m generalizing E₁ E₂ g₁ g₂ with
  | zero => exact sgq1_lvl0 w h₁ h₂ hE hg₁ hg₂
  | succ m ih =>
    have M₁ := sgq0_mono_m hg₁
    have M₂ := sgq0_mono_m hg₂
    obtain ⟨L₁, D₁⟩ := hg₁
    obtain ⟨L₂, D₂⟩ := hg₂
    refine ⟨sgq1_lvl0 w h₁ h₂ hE L₁ L₂, fun c => ?_⟩
    have hE' : (insert c.1 E₁ ∩ E₂).Nonempty := by
      obtain ⟨x, hx⟩ := hE
      exact ⟨x, Finset.mem_inter.2 ⟨Finset.mem_insert_of_mem (Finset.mem_inter.1 hx).1,
        (Finset.mem_inter.1 hx).2⟩⟩
    have hE'' : (E₁ ∩ insert c.1 E₂).Nonempty := by
      obtain ⟨x, hx⟩ := hE
      exact ⟨x, Finset.mem_inter.2 ⟨(Finset.mem_inter.1 hx).1,
        Finset.mem_insert_of_mem (Finset.mem_inter.1 hx).2⟩⟩
    have T1 := ih (E₁ := insert c.1 E₁) (E₂ := E₂) (g₁ := fun p => sgqPd c (g₁ p))
      (g₂ := g₂) hE' (D₁ c) M₂
    have T2 := ih (E₁ := E₁) (E₂ := insert c.1 E₂) (g₁ := g₁)
      (g₂ := fun p => sgqPd c (g₂ p)) hE'' M₁ (D₂ c)
    rw [Finset.insert_union] at T1
    rw [Finset.union_insert] at T2
    have hsum := sgq0_add w.isOpen T1 T2
    refine sgq0_congr w.isOpen (fun p x hx => ?_) hsum
    exact (sgq0_pd_mul c (sgq0_diff (w.isOpen p) (L₁.1 p) hx)
      (sgq0_diff (w.isOpen p) (L₂.1 p) hx)).symm

end RieszChaos.ProofsB
