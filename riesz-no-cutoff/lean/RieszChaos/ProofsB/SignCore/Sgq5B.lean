module

public import RieszChaos.ProofsB.SignCore.Sgq5A
public import RieszChaos.ProofsB.SignCore.Sgq2

/-! # SGQ Q5, part B: conversion to weight one, products, sums, inverse and density classes. -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set

variable {ι κ P : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {U : P → Set (ι × κ → ℝ)} {W : P → Finset ι → (ι × κ → ℝ) → ℝ} {β : P → ℝ}
  {A : P → (ι × κ → ℝ) → Matrix (ι × κ) (ι × κ) ℝ} {l : P → (ι × κ → ℝ) → ℝ}

/-- Level-zero bound: the weight of a nonempty block set is bounded on `U`. -/
theorem sgq5_bd (w : SgqWeight U W) {b : P → ℝ} (hb : ∀ p, 0 ≤ b p ∧ b p ≤ 1)
    {E : Finset ι} (hE : E.Nonempty) {g : P → (ι × κ → ℝ) → ℝ} {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ p, ∀ x ∈ U p, |g p x| ≤ C * b p * W p E x) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ p, ∀ x ∈ U p, |g p x| ≤ C' * 1 * 1 := by
  obtain ⟨Cm, hCm0, hCm⟩ := w.mono
  obtain ⟨e, he⟩ := hE
  refine ⟨C * Cm, mul_nonneg hC0 hCm0, fun p x hx => ?_⟩
  have hW : W p E x ≤ Cm := by
    have h1 := hCm p x hx {e} E ⟨e, Finset.mem_singleton_self e⟩
      (Finset.singleton_subset_iff.2 he)
    rw [w.one p e x hx, mul_one] at h1
    exact h1
  have hW0 : 0 ≤ W p E x := w.nonneg p E x
  have h2 : C * b p * W p E x ≤ C * 1 * Cm :=
    mul_le_mul (mul_le_mul_of_nonneg_left (hb p).2 hC0) hW hW0 (by rw [mul_one]; exact hC0)
  calc |g p x| ≤ C * b p * W p E x := hC p x hx
    _ ≤ C * 1 * Cm := h2
    _ = C * Cm * 1 * 1 := by ring

/-- Conversion of a weighted class to the weight-one class. -/
theorem sgq5_conv (w : SgqWeight U W) {b : P → ℝ} (hb : ∀ p, 0 ≤ b p ∧ b p ≤ 1) :
    ∀ (m : ℕ) (E : Finset ι) (g : P → (ι × κ → ℝ) → ℝ), E.Nonempty →
      SgqCl U W b m E g → sgq5Cr U m E g
  | 0, E, g, hE, h => by
    obtain ⟨hs, C, hC0, hC⟩ := h
    exact ⟨hs, sgq5_bd w hb hE hC0 hC⟩
  | m + 1, E, g, hE, h => by
    obtain ⟨⟨hs, C, hC0, hC⟩, hd⟩ := h
    exact ⟨⟨hs, sgq5_bd w hb hE hC0 hC⟩, fun c =>
      sgq5_conv w hb m (insert c.1 E) _ (Finset.insert_nonempty _ _) (hd c)⟩

theorem sgq5_zero (hU : ∀ p, IsOpen (U p)) :
    ∀ (m : ℕ) (E : Finset ι), sgq5Cr U m E (fun _ _ => (0 : ℝ))
  | 0, _ => ⟨fun _ => contDiffOn_const, 0, le_rfl, fun _ _ _ => by simp⟩
  | m + 1, E => ⟨⟨fun _ => contDiffOn_const, 0, le_rfl, fun _ _ _ => by simp⟩, fun c =>
      sgq5_congr U hU m _ _ _ (fun p y _ => (sgq5_pd_zero c y).symm)
        (sgq5_zero hU m (insert c.1 E))⟩

/-- Products of weight-one classes. -/
theorem sgq5_mul (hU : ∀ p, IsOpen (U p)) :
    ∀ (m : ℕ) (E : Finset ι) (g₁ g₂ : P → (ι × κ → ℝ) → ℝ), sgq5Cr U m E g₁ →
      sgq5Cr U m E g₂ → sgq5Cr U m E (fun p x => g₁ p x * g₂ p x)
  | 0, E, g₁, g₂, h₁, h₂ => by
    obtain ⟨s₁, C₁, hC₁, hb₁⟩ := h₁
    obtain ⟨s₂, C₂, hC₂, hb₂⟩ := h₂
    refine ⟨fun p => (s₁ p).mul (s₂ p), C₁ * C₂, mul_nonneg hC₁ hC₂, fun p x hx => ?_⟩
    have a1 := hb₁ p x hx
    have a2 := hb₂ p x hx
    simp only [mul_one] at a1 a2 ⊢
    rw [abs_mul]
    exact mul_le_mul a1 a2 (abs_nonneg _) hC₁
  | m + 1, E, g₁, g₂, h₁, h₂ => by
    obtain ⟨⟨s₁, C₁, hC₁, hb₁⟩, d₁⟩ := h₁
    obtain ⟨⟨s₂, C₂, hC₂, hb₂⟩, d₂⟩ := h₂
    refine ⟨⟨fun p => (s₁ p).mul (s₂ p), C₁ * C₂, mul_nonneg hC₁ hC₂, fun p x hx => ?_⟩,
      fun c => ?_⟩
    · have a1 := hb₁ p x hx
      have a2 := hb₂ p x hx
      simp only [mul_one] at a1 a2 ⊢
      rw [abs_mul]
      exact mul_le_mul a1 a2 (abs_nonneg _) hC₁
    · have hm₁ : sgq5Cr U m (insert c.1 E) (fun p => sgqPd c (g₁ p)) := d₁ c
      have hg₂ : sgq5Cr U m (insert c.1 E) g₂ :=
        sgq5_indep U m E _ _ (sgq5_mono U m E g₂ ⟨⟨s₂, C₂, hC₂, hb₂⟩, d₂⟩)
      have hg₁ : sgq5Cr U m (insert c.1 E) g₁ :=
        sgq5_indep U m E _ _ (sgq5_mono U m E g₁ ⟨⟨s₁, C₁, hC₁, hb₁⟩, d₁⟩)
      have hd₂ : sgq5Cr U m (insert c.1 E) (fun p => sgqPd c (g₂ p)) := d₂ c
      have P1 : sgq5Cr U m (insert c.1 E) (fun p x => sgqPd c (g₁ p) x * g₂ p x) :=
        sgq5_mul hU m _ _ _ hm₁ hg₂
      have P2 : sgq5Cr U m (insert c.1 E) (fun p x => g₁ p x * sgqPd c (g₂ p) x) :=
        sgq5_mul hU m _ _ _ hg₁ hd₂
      exact sgq5_congr U hU m _ _ _ (fun p y hy => (sgq5_pd_mul (hU p) (s₁ p) (s₂ p) hy c).symm)
        (sgq5_sum U hU m _ _ _ P1 P2)

/-- Finite sums of weight-one classes. -/
theorem sgq5_fsum (hU : ∀ p, IsOpen (U p)) {β' : Type*} [DecidableEq β'] (m : ℕ) (E : Finset ι)
    (f : β' → P → (ι × κ → ℝ) → ℝ) (s : Finset β') :
    (∀ b ∈ s, sgq5Cr U m E (f b)) → sgq5Cr U m E (fun p x => ∑ b ∈ s, f b p x) := by
  induction s using Finset.induction_on with
  | empty =>
    intro _
    have : (fun p x => ∑ b ∈ (∅ : Finset β'), f b p x) = fun _ _ => (0 : ℝ) := by
      funext p x; simp
    rw [this]; exact sgq5_zero hU m E
  | @insert a s ha ih =>
    intro h
    have : (fun p x => ∑ b ∈ insert a s, f b p x) = fun p x => f a p x + ∑ b ∈ s, f b p x := by
      funext p x; rw [Finset.sum_insert ha]
    rw [this]
    exact sgq5_sum U hU m E _ _ (h a (Finset.mem_insert_self a s))
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

/-- The entries of the inverse, as weight-one classes on the whole index set. -/
theorem sgq5_inv {M : ℕ} (w : SgqWeight U W) (d : SgqData M U W β A l) (m : ℕ) (hm : m ≤ M)
    (i j : ι × κ) : sgq5Cr U m Finset.univ (fun p x => (A p x)⁻¹ i j) :=
  sgq5_indep U m {i.1, j.1} _ _
    (sgq5_conv w (fun _ => ⟨zero_le_one, le_rfl⟩) m {i.1, j.1} _ (Finset.insert_nonempty _ _)
      (sgq_inv w d m hm i j))

/-- The derivatives of the endpoint's logarithm, as weight-one classes. -/
theorem sgq5_dens {M : ℕ} (w : SgqWeight U W) (d : SgqData M U W β A l) (m : ℕ) (hm : m ≤ M)
    (c : ι × κ) : sgq5Cr U m Finset.univ (fun p => sgqPd c (l p)) :=
  sgq5_indep U m {c.1} _ _
    (sgq5_conv w d.beta m {c.1} _ (Finset.singleton_nonempty _) (d.density m hm c))

end RieszChaos.ProofsB
