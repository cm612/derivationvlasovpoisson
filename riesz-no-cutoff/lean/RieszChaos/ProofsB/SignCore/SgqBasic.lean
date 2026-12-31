module

public import RieszChaos.ProofsB.SignCore.SgqDefs
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Add

/-! # Preliminaries for the accounting: congruence, sums, scalars, monotonicity in the
order and in the sets (prefix `sgq0_`). -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set

variable {ι κ P : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {U : P → Set (ι × κ → ℝ)} {W : P → Finset ι → (ι × κ → ℝ) → ℝ}

theorem sgq0_diff {V : Set (ι × κ → ℝ)} (hV : IsOpen V) {g : (ι × κ → ℝ) → ℝ}
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g V) {x : ι × κ → ℝ} (hx : x ∈ V) :
    DifferentiableAt ℝ g x :=
  (hg.differentiableOn (by simp)).differentiableAt (hV.mem_nhds hx)

theorem sgq0_pd_congr {V : Set (ι × κ → ℝ)} (hV : IsOpen V) {g g' : (ι × κ → ℝ) → ℝ}
    (hgg : ∀ x ∈ V, g x = g' x) {x : ι × κ → ℝ} (hx : x ∈ V) (c : ι × κ) :
    sgqPd c g x = sgqPd c g' x := by
  have hEq : g =ᶠ[nhds x] g' := Filter.eventually_of_mem (hV.mem_nhds hx) hgg
  have h := hEq.fderiv_eq (𝕜 := ℝ)
  simp only [sgqPd]
  rw [h]

theorem sgq0_pd_add {g h : (ι × κ → ℝ) → ℝ} {x : ι × κ → ℝ} (c : ι × κ)
    (hg : DifferentiableAt ℝ g x) (hh : DifferentiableAt ℝ h x) :
    sgqPd c (fun y => g y + h y) x = sgqPd c g x + sgqPd c h x := by
  have hd : HasFDerivAt (fun y => g y + h y) (fderiv ℝ g x + fderiv ℝ h x) x :=
    HasFDerivAt.add hg.hasFDerivAt hh.hasFDerivAt
  simp only [sgqPd]
  rw [hd.fderiv]
  rfl

theorem sgq0_pd_mul {g h : (ι × κ → ℝ) → ℝ} {x : ι × κ → ℝ} (c : ι × κ)
    (hg : DifferentiableAt ℝ g x) (hh : DifferentiableAt ℝ h x) :
    sgqPd c (fun y => g y * h y) x = sgqPd c g x * h x + g x * sgqPd c h x := by
  have hd : HasFDerivAt (fun y => g y * h y)
      (g x • fderiv ℝ h x + h x • fderiv ℝ g x) x :=
    HasFDerivAt.mul hg.hasFDerivAt hh.hasFDerivAt
  simp only [sgqPd]
  rw [hd.fderiv]
  simp [smul_eq_mul]
  ring

theorem sgq0_pd_const {g : (ι × κ → ℝ) → ℝ} {x : ι × κ → ℝ} (c : ι × κ) (r : ℝ)
    (hg : DifferentiableAt ℝ g x) :
    sgqPd c (fun y => r * g y) x = r * sgqPd c g x := by
  have hd : HasFDerivAt (fun y => r * g y) (r • fderiv ℝ g x) x :=
    HasFDerivAt.const_mul hg.hasFDerivAt r
  simp only [sgqPd]
  rw [hd.fderiv]
  simp

/-- Congruence: the class only depends on the functions on the open sets `U p`. -/
theorem sgq0_congr (hU : ∀ p, IsOpen (U p)) {b : P → ℝ} {m : ℕ} {E : Finset ι}
    {g g' : P → (ι × κ → ℝ) → ℝ}
    (hgg : ∀ p, ∀ x ∈ U p, g p x = g' p x) (h : SgqCl U W b m E g) : SgqCl U W b m E g' := by
  induction m generalizing E g g' with
  | zero =>
    obtain ⟨hs, C, hC0, hC⟩ := h
    refine ⟨fun p => (hs p).congr (fun x hx => (hgg p x hx).symm), C, hC0, fun p x hx => ?_⟩
    rw [← hgg p x hx]
    exact hC p x hx
  | succ m ih =>
    obtain ⟨⟨hs, C, hC0, hC⟩, hd⟩ := h
    refine ⟨⟨fun p => (hs p).congr (fun x hx => (hgg p x hx).symm), C, hC0,
      fun p x hx => ?_⟩, fun c => ?_⟩
    · rw [← hgg p x hx]
      exact hC p x hx
    · exact ih (fun p x hx => sgq0_pd_congr (hU p) (hgg p) hx c) (hd c)

theorem sgq0_add (hU : ∀ p, IsOpen (U p)) {b : P → ℝ} {m : ℕ} {E : Finset ι}
    {f₁ f₂ : P → (ι × κ → ℝ) → ℝ} (h₁ : SgqCl U W b m E f₁) (h₂ : SgqCl U W b m E f₂) :
    SgqCl U W b m E (fun p x => f₁ p x + f₂ p x) := by
  induction m generalizing E f₁ f₂ with
  | zero =>
    obtain ⟨hs₁, C₁, hC₁, hb₁⟩ := h₁
    obtain ⟨hs₂, C₂, hC₂, hb₂⟩ := h₂
    refine ⟨fun p => (hs₁ p).add (hs₂ p), C₁ + C₂, add_nonneg hC₁ hC₂, fun p x hx => ?_⟩
    calc |f₁ p x + f₂ p x| ≤ |f₁ p x| + |f₂ p x| := abs_add_le _ _
      _ ≤ C₁ * b p * W p E x + C₂ * b p * W p E x := add_le_add (hb₁ p x hx) (hb₂ p x hx)
      _ = (C₁ + C₂) * b p * W p E x := by ring
  | succ m ih =>
    obtain ⟨⟨hs₁, C₁, hC₁, hb₁⟩, hd₁⟩ := h₁
    obtain ⟨⟨hs₂, C₂, hC₂, hb₂⟩, hd₂⟩ := h₂
    refine ⟨⟨fun p => (hs₁ p).add (hs₂ p), C₁ + C₂, add_nonneg hC₁ hC₂, fun p x hx => ?_⟩,
      fun c => ?_⟩
    · calc |f₁ p x + f₂ p x| ≤ |f₁ p x| + |f₂ p x| := abs_add_le _ _
        _ ≤ C₁ * b p * W p E x + C₂ * b p * W p E x := add_le_add (hb₁ p x hx) (hb₂ p x hx)
        _ = (C₁ + C₂) * b p * W p E x := by ring
    · have hI := ih (E := insert c.1 E) (f₁ := fun p => sgqPd c (f₁ p))
        (f₂ := fun p => sgqPd c (f₂ p)) (hd₁ c) (hd₂ c)
      exact sgq0_congr hU (fun p x hx => (sgq0_pd_add c
        (sgq0_diff (hU p) (hs₁ p) hx) (sgq0_diff (hU p) (hs₂ p) hx)).symm) hI

theorem sgq0_const_mul (hU : ∀ p, IsOpen (U p)) (r : ℝ) {b : P → ℝ} {m : ℕ} {E : Finset ι}
    {f : P → (ι × κ → ℝ) → ℝ} (h : SgqCl U W b m E f) :
    SgqCl U W b m E (fun p x => r * f p x) := by
  induction m generalizing E f with
  | zero =>
    obtain ⟨hs, C, hC0, hC⟩ := h
    refine ⟨fun p => contDiffOn_const.mul (hs p), |r| * C, mul_nonneg (abs_nonneg _) hC0,
      fun p x hx => ?_⟩
    calc |r * f p x| = |r| * |f p x| := abs_mul _ _
      _ ≤ |r| * (C * b p * W p E x) := mul_le_mul_of_nonneg_left (hC p x hx) (abs_nonneg _)
      _ = |r| * C * b p * W p E x := by ring
  | succ m ih =>
    obtain ⟨⟨hs, C, hC0, hC⟩, hd⟩ := h
    refine ⟨⟨fun p => contDiffOn_const.mul (hs p), |r| * C, mul_nonneg (abs_nonneg _) hC0,
      fun p x hx => ?_⟩, fun c => ?_⟩
    · calc |r * f p x| = |r| * |f p x| := abs_mul _ _
        _ ≤ |r| * (C * b p * W p E x) := mul_le_mul_of_nonneg_left (hC p x hx) (abs_nonneg _)
        _ = |r| * C * b p * W p E x := by ring
    · have hI := ih (E := insert c.1 E) (f := fun p => sgqPd c (f p)) (hd c)
      exact sgq0_congr hU (fun p x hx => (sgq0_pd_const c r
        (sgq0_diff (hU p) (hs p) hx)).symm) hI

/-- Enlarging the scale keeps the class. -/
theorem sgq0_scale (w : SgqWeight U W) {b b' : P → ℝ} (hb : ∀ p, b p ≤ b' p) {m : ℕ}
    {E : Finset ι} {f : P → (ι × κ → ℝ) → ℝ} (h : SgqCl U W b m E f) :
    SgqCl U W b' m E f := by
  induction m generalizing E f with
  | zero =>
    obtain ⟨hs, C, hC0, hC⟩ := h
    refine ⟨hs, C, hC0, fun p x hx => le_trans (hC p x hx) ?_⟩
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hb p) hC0) (w.nonneg p E x)
  | succ m ih =>
    obtain ⟨⟨hs, C, hC0, hC⟩, hd⟩ := h
    refine ⟨⟨hs, C, hC0, fun p x hx => le_trans (hC p x hx) ?_⟩, fun c => ih (hd c)⟩
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hb p) hC0) (w.nonneg p E x)

/-- Dropping a derivative keeps the class (`SgqCl (m+1) → SgqCl m`). -/
theorem sgq0_mono_m {b : P → ℝ} {m : ℕ} {E : Finset ι} {g : P → (ι × κ → ℝ) → ℝ}
    (h : SgqCl U W b (m + 1) E g) : SgqCl U W b m E g := by
  induction m generalizing E g with
  | zero => exact h.1
  | succ m ih =>
    obtain ⟨h1, h2⟩ := h
    exact ⟨h1, fun c => ih (h2 c)⟩

/-- Shrinking the set of blocks (`∅ ≠ E₁ ⊆ E₂`) keeps the class. -/
theorem sgq0_superset (w : SgqWeight U W) {b : P → ℝ} (hb : ∀ p, 0 ≤ b p) {m : ℕ}
    {E₁ E₂ : Finset ι} {g : P → (ι × κ → ℝ) → ℝ} (hne : E₁.Nonempty) (hsub : E₁ ⊆ E₂)
    (h : SgqCl U W b m E₂ g) : SgqCl U W b m E₁ g := by
  induction m generalizing E₁ E₂ g with
  | zero =>
    obtain ⟨hs, C, hC0, hC⟩ := h
    obtain ⟨C', hC'0, hC'⟩ := w.mono
    refine ⟨hs, C * C', mul_nonneg hC0 hC'0, fun p x hx => ?_⟩
    calc |g p x| ≤ C * b p * W p E₂ x := hC p x hx
      _ ≤ C * b p * (C' * W p E₁ x) :=
          mul_le_mul_of_nonneg_left (hC' p x hx E₁ E₂ hne hsub) (mul_nonneg hC0 (hb p))
      _ = C * C' * b p * W p E₁ x := by ring
  | succ m ih =>
    obtain ⟨⟨hs, C, hC0, hC⟩, hd⟩ := h
    obtain ⟨C', hC'0, hC'⟩ := w.mono
    refine ⟨⟨hs, C * C', mul_nonneg hC0 hC'0, fun p x hx => ?_⟩, fun c => ?_⟩
    · calc |g p x| ≤ C * b p * W p E₂ x := hC p x hx
        _ ≤ C * b p * (C' * W p E₁ x) :=
            mul_le_mul_of_nonneg_left (hC' p x hx E₁ E₂ hne hsub) (mul_nonneg hC0 (hb p))
        _ = C * C' * b p * W p E₁ x := by ring
    · exact ih (E₁ := insert c.1 E₁) (E₂ := insert c.1 E₂) (Finset.insert_nonempty _ _)
        (Finset.insert_subset_insert _ hsub) (hd c)

end RieszChaos.ProofsB
