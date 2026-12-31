module

public import RieszChaos.ProofsB.SignCore.SgqDefs
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Add

/-! # SGQ Q5, part A: calculus of the weight-one classes `SgqCl` (no weights). -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set

variable {ι κ P : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The weight-one class (all weights equal to one, so the block sets play no role). -/
abbrev sgq5Cr (U : P → Set (ι × κ → ℝ)) :=
  SgqCl U (fun _ _ _ => (1 : ℝ)) (fun _ => (1 : ℝ))

theorem sgq5_pd_congr {S : Set (ι × κ → ℝ)} (hS : IsOpen S) {g g' : (ι × κ → ℝ) → ℝ}
    {x : ι × κ → ℝ} (hx : x ∈ S) (h : ∀ y ∈ S, g y = g' y) (c : ι × κ) :
    sgqPd c g x = sgqPd c g' x := by
  unfold sgqPd
  have hev : g =ᶠ[nhds x] g' := by
    filter_upwards [hS.mem_nhds hx] with y hy using h y hy
  rw [hev.fderiv_eq]

theorem sgq5_diff {S : Set (ι × κ → ℝ)} (hS : IsOpen S) {g : (ι × κ → ℝ) → ℝ}
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g S) {x : ι × κ → ℝ} (hx : x ∈ S) :
    DifferentiableAt ℝ g x :=
  (hg.differentiableOn (by simp)).differentiableAt (hS.mem_nhds hx)

theorem sgq5_pd_add {S : Set (ι × κ → ℝ)} (hS : IsOpen S) {g₁ g₂ : (ι × κ → ℝ) → ℝ}
    (h₁ : ContDiffOn ℝ (⊤ : ℕ∞) g₁ S) (h₂ : ContDiffOn ℝ (⊤ : ℕ∞) g₂ S)
    {x : ι × κ → ℝ} (hx : x ∈ S) (c : ι × κ) :
    sgqPd c (fun y => g₁ y + g₂ y) x = sgqPd c g₁ x + sgqPd c g₂ x := by
  unfold sgqPd
  rw [show (fun y => g₁ y + g₂ y) = g₁ + g₂ from rfl, fderiv_add (sgq5_diff hS h₁ hx)
    (sgq5_diff hS h₂ hx)]
  rfl

theorem sgq5_pd_mul {S : Set (ι × κ → ℝ)} (hS : IsOpen S) {g₁ g₂ : (ι × κ → ℝ) → ℝ}
    (h₁ : ContDiffOn ℝ (⊤ : ℕ∞) g₁ S) (h₂ : ContDiffOn ℝ (⊤ : ℕ∞) g₂ S)
    {x : ι × κ → ℝ} (hx : x ∈ S) (c : ι × κ) :
    sgqPd c (fun y => g₁ y * g₂ y) x = sgqPd c g₁ x * g₂ x + g₁ x * sgqPd c g₂ x := by
  unfold sgqPd
  rw [show (fun y => g₁ y * g₂ y) = g₁ * g₂ from rfl, fderiv_mul (sgq5_diff hS h₁ hx)
    (sgq5_diff hS h₂ hx)]
  simp [smul_eq_mul]
  ring

theorem sgq5_pd_smul {S : Set (ι × κ → ℝ)} (hS : IsOpen S) {g : (ι × κ → ℝ) → ℝ}
    (h : ContDiffOn ℝ (⊤ : ℕ∞) g S) (k : ℝ) {x : ι × κ → ℝ} (hx : x ∈ S) (c : ι × κ) :
    sgqPd c (fun y => k * g y) x = k * sgqPd c g x := by
  unfold sgqPd
  rw [fderiv_const_mul (sgq5_diff hS h hx)]
  rfl

theorem sgq5_pd_zero (c : ι × κ) (x : ι × κ → ℝ) : sgqPd c (fun _ => (0 : ℝ)) x = 0 := by
  unfold sgqPd; simp

/-- Monotonicity in the number of derivatives. -/
theorem sgq5_mono (U : P → Set (ι × κ → ℝ)) : ∀ (m : ℕ) (E : Finset ι)
    (g : P → (ι × κ → ℝ) → ℝ), sgq5Cr U (m + 1) E g → sgq5Cr U m E g
  | 0, _, _, h => h.1
  | m + 1, E, g, h => ⟨h.1, fun c => sgq5_mono U m _ _ (h.2 c)⟩

/-- Replacing the block set does not matter for the weight-one class. -/
theorem sgq5_indep (U : P → Set (ι × κ → ℝ)) : ∀ (m : ℕ) (E E' : Finset ι)
    (g : P → (ι × κ → ℝ) → ℝ), sgq5Cr U m E g → sgq5Cr U m E' g
  | 0, _, _, _, h => h
  | m + 1, E, E', g, h => ⟨h.1, fun c => sgq5_indep U m _ _ _ (h.2 c)⟩

/-- Congruence on open sets. -/
theorem sgq5_congr (U : P → Set (ι × κ → ℝ)) (hU : ∀ p, IsOpen (U p)) :
    ∀ (m : ℕ) (E : Finset ι) (g g' : P → (ι × κ → ℝ) → ℝ),
      (∀ p, ∀ y ∈ U p, g p y = g' p y) → sgq5Cr U m E g → sgq5Cr U m E g'
  | 0, _, g, g', hgg, h => by
    obtain ⟨C, hC0, hC⟩ := h.2
    refine ⟨fun p => (h.1 p).congr fun y hy => (hgg p y hy).symm, ⟨C, hC0, fun p y hy => ?_⟩⟩
    rw [← hgg p y hy]; exact hC p y hy
  | m + 1, E, g, g', hgg, h => by
    obtain ⟨C, hC0, hC⟩ := h.1.2
    refine ⟨⟨fun p => (h.1.1 p).congr fun y hy => (hgg p y hy).symm,
      ⟨C, hC0, fun p y hy => ?_⟩⟩, fun c => sgq5_congr U hU m _ _ _ (fun p y hy => ?_) (h.2 c)⟩
    · rw [← hgg p y hy]; exact hC p y hy
    · exact sgq5_pd_congr (hU p) hy (fun z hz => hgg p z hz) c

/-- Finite sums of weight-one classes. -/
theorem sgq5_sum (U : P → Set (ι × κ → ℝ)) (hU : ∀ p, IsOpen (U p)) :
    ∀ (m : ℕ) (E : Finset ι) (g₁ g₂ : P → (ι × κ → ℝ) → ℝ), sgq5Cr U m E g₁ →
      sgq5Cr U m E g₂ → sgq5Cr U m E (fun p y => g₁ p y + g₂ p y)
  | 0, _, g₁, g₂, h₁, h₂ => by
    obtain ⟨C₁, hC₁, hC₁b⟩ := h₁.2
    obtain ⟨C₂, hC₂, hC₂b⟩ := h₂.2
    refine ⟨fun p => (h₁.1 p).add (h₂.1 p), ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun p y hy => ?_⟩⟩
    have := abs_add_le (g₁ p y) (g₂ p y)
    have a1 := hC₁b p y hy
    have a2 := hC₂b p y hy
    simp only [mul_one] at a1 a2 ⊢
    linarith
  | m + 1, E, g₁, g₂, h₁, h₂ => by
    obtain ⟨C₁, hC₁, hC₁b⟩ := h₁.1.2
    obtain ⟨C₂, hC₂, hC₂b⟩ := h₂.1.2
    refine ⟨⟨fun p => (h₁.1.1 p).add (h₂.1.1 p), ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun p y hy => ?_⟩⟩,
      fun c => ?_⟩
    · have := abs_add_le (g₁ p y) (g₂ p y)
      have a1 := hC₁b p y hy
      have a2 := hC₂b p y hy
      simp only [mul_one] at a1 a2 ⊢
      linarith
    · refine sgq5_congr U hU m _ _ _ (fun p y hy => ?_)
        (sgq5_sum U hU m _ _ _ (h₁.2 c) (h₂.2 c))
      exact (sgq5_pd_add (hU p) (h₁.1.1 p) (h₂.1.1 p) hy c).symm

/-- Scalar multiples of weight-one classes. -/
theorem sgq5_scal (U : P → Set (ι × κ → ℝ)) (hU : ∀ p, IsOpen (U p)) (k : ℝ) :
    ∀ (m : ℕ) (E : Finset ι) (g : P → (ι × κ → ℝ) → ℝ), sgq5Cr U m E g →
      sgq5Cr U m E (fun p y => k * g p y)
  | 0, _, g, h => by
    obtain ⟨C, hC0, hC⟩ := h.2
    refine ⟨fun p => (h.1 p).const_smul k |>.congr ?_, ⟨|k| * C, mul_nonneg (abs_nonneg _) hC0,
      fun p y hy => ?_⟩⟩
    · intro y _; rfl
    · have := hC p y hy
      simp only [mul_one] at this ⊢
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left this (abs_nonneg _)
  | m + 1, E, g, h => by
    obtain ⟨C, hC0, hC⟩ := h.1.2
    refine ⟨⟨fun p => (h.1.1 p).const_smul k |>.congr ?_, ⟨|k| * C, mul_nonneg (abs_nonneg _) hC0,
      fun p y hy => ?_⟩⟩, fun c => ?_⟩
    · intro y _; rfl
    · have := hC p y hy
      simp only [mul_one] at this ⊢
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left this (abs_nonneg _)
    · refine sgq5_congr U hU m _ _ _ (fun p y hy => ?_) (sgq5_scal U hU k m _ _ (h.2 c))
      exact (sgq5_pd_smul (hU p) (h.1.1 p) k hy c).symm

end RieszChaos.ProofsB
