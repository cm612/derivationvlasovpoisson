module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.ContDiff.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open Set

namespace RieszChaos.ProofsB

/-- Second-order Taylor bound on `[0,1]` for a function with derivatives `d1, d2, d3`. -/
lemma rvs_taylor1d_aux (g d1 d2 d3 : ℝ → ℝ) (hg : ∀ t, HasDerivAt g (d1 t) t)
    (hd1 : ∀ t, HasDerivAt d1 (d2 t) t) (hd2 : ∀ t, HasDerivAt d2 (d3 t) t)
    (C : ℝ) (hC : ∀ t, ‖d3 t‖ ≤ C) :
    ‖g 1 - g 0 - d1 0 - (1 / 2 : ℝ) * d2 0‖ ≤ C := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  -- step 1: `‖d2 t - d2 0‖ ≤ C t` on `[0,1]`
  have s1 : ∀ t ∈ Icc (0:ℝ) 1, ‖d2 t - d2 0‖ ≤ C * (t - 0) :=
    norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := 1) (f := d2) (f' := d3) (C := C)
      (fun x _ => (hd2 x).hasDerivWithinAt) (fun x _ => hC x)
  -- step 2: `ψ1 t = d1 t - d1 0 - d2 0 * t`, with derivative `d2 t - d2 0`
  have hpsi1 : ∀ x, HasDerivAt (fun y => d1 y - d1 0 - d2 0 * y) (d2 x - d2 0) x := by
    intro x
    have := ((hd1 x).sub_const (d1 0)).sub ((hasDerivAt_id x).const_mul (d2 0))
    exact this.congr_deriv (by ring)
  have s2 : ∀ t ∈ Icc (0:ℝ) 1,
      ‖(d1 t - d1 0 - d2 0 * t) - (d1 0 - d1 0 - d2 0 * 0)‖ ≤ C * (t - 0) :=
    norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := 1)
      (f := fun y => d1 y - d1 0 - d2 0 * y) (f' := fun x => d2 x - d2 0) (C := C)
      (fun x _ => (hpsi1 x).hasDerivWithinAt)
      (fun x hx => by
        show ‖d2 x - d2 0‖ ≤ C
        have h := s1 x ⟨hx.1, hx.2.le⟩
        have hx1 : x ≤ 1 := hx.2.le
        nlinarith)
  -- step 3: `ψ0 t = g t - g 0 - d1 0 * t - (1/2) d2 0 * t²`, derivative `ψ1 t`
  have hpsi0 : ∀ x, HasDerivAt
      (fun y => g y - g 0 - d1 0 * y - (1 / 2 : ℝ) * d2 0 * (y * y))
      (d1 x - d1 0 - d2 0 * x) x := by
    intro x
    have := (((hg x).sub_const (g 0)).sub ((hasDerivAt_id x).const_mul (d1 0))).sub
      (((hasDerivAt_id x).mul (hasDerivAt_id x)).const_mul ((1 / 2 : ℝ) * d2 0))
    exact this.congr_deriv (by simp only [id]; ring)
  have s3 : ∀ t ∈ Icc (0:ℝ) 1,
      ‖(g t - g 0 - d1 0 * t - (1 / 2 : ℝ) * d2 0 * (t * t))
        - (g 0 - g 0 - d1 0 * 0 - (1 / 2 : ℝ) * d2 0 * (0 * 0))‖ ≤ C * (t - 0) :=
    norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := 1)
      (f := fun y => g y - g 0 - d1 0 * y - (1 / 2 : ℝ) * d2 0 * (y * y))
      (f' := fun x => d1 x - d1 0 - d2 0 * x) (C := C)
      (fun x _ => (hpsi0 x).hasDerivWithinAt)
      (fun x hx => by
        show ‖d1 x - d1 0 - d2 0 * x‖ ≤ C
        have h := s2 x ⟨hx.1, hx.2.le⟩
        have e0 : d1 0 - d1 0 - d2 0 * 0 = 0 := by ring
        have hx1 : x ≤ 1 := hx.2.le
        have hx0 : 0 ≤ x := hx.1
        have e1 : (d1 x - d1 0 - d2 0 * x) = (d1 x - d1 0 - d2 0 * x) - 0 := by ring
        rw [e0, sub_zero] at h
        nlinarith)
  have h1 := s3 1 ⟨zero_le_one, le_rfl⟩
  have e : (g 1 - g 0 - d1 0 * 1 - (1 / 2 : ℝ) * d2 0 * (1 * 1))
      - (g 0 - g 0 - d1 0 * 0 - (1 / 2 : ℝ) * d2 0 * (0 * 0))
      = g 1 - g 0 - d1 0 - (1 / 2 : ℝ) * d2 0 := by ring
  rw [e] at h1
  simpa using h1

/-- Taylor bound for a `C³` function of one real variable, in terms of `iteratedDeriv`. -/
lemma rvs_taylor1d (g : ℝ → ℝ) (hg : ContDiff ℝ 3 g) (C : ℝ)
    (hC : ∀ t, ‖iteratedDeriv 3 g t‖ ≤ C) :
    ‖g 1 - g 0 - iteratedDeriv 1 g 0 - (1 / 2 : ℝ) * iteratedDeriv 2 g 0‖ ≤ C := by
  have hd : ∀ k : ℕ, k < 3 → ∀ t, HasDerivAt (iteratedDeriv k g) (iteratedDeriv (k + 1) g t) t := by
    intro k hk t
    rw [iteratedDeriv_succ]
    exact ((hg.differentiable_iteratedDeriv k (by exact_mod_cast hk)) t).hasDerivAt
  exact rvs_taylor1d_aux g (iteratedDeriv 1 g) (iteratedDeriv 2 g) (iteratedDeriv 3 g)
    (fun t => by
      have := hd 0 (by norm_num) t
      rw [iteratedDeriv_zero] at this
      exact this)
    (fun t => hd 1 (by norm_num) t) (fun t => hd 2 (by norm_num) t) C hC
/-- The `k`-th derivative of `s ↦ φ (a + s v)` is the `k`-th Fréchet derivative along `v`. -/
lemma rvs_iteratedDeriv_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} (hφ : ContDiff ℝ 3 φ) (a v : E) (k : ℕ) (hk : k ≤ 3) (t : ℝ) :
    iteratedDeriv k (fun s : ℝ => φ (a + s • v)) t = iteratedFDeriv ℝ k φ (a + t • v) (fun _ => v) := by
  have hψ : ContDiff ℝ 3 (fun z => φ (a + z)) := hφ.comp (contDiff_const.add contDiff_id)
  set L : ℝ →L[ℝ] E := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) v with hLdef
  have hL : ∀ s : ℝ, L s = s • v := fun s => by simp [hLdef]
  have hcomp : (fun s : ℝ => φ (a + s • v)) = (fun z => φ (a + z)) ∘ L := by
    funext s
    simp [hL]
  rw [iteratedDeriv_eq_iteratedFDeriv, hcomp,
    ContinuousLinearMap.iteratedFDeriv_comp_right L hψ t (by exact_mod_cast hk),
    ContinuousMultilinearMap.compContinuousLinearMap_apply, iteratedFDeriv_comp_add_left]
  simp [hL]

/-- Bound on the third derivative along a direction. -/
lemma rvs_iteratedFDeriv3_line_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} {M : ℝ} (hM : ∀ z, ‖iteratedFDeriv ℝ 3 φ z‖ ≤ M) (z v : E) :
    ‖iteratedFDeriv ℝ 3 φ z (fun _ => v)‖ ≤ M * ‖v‖ ^ 3 := by
  have h := (iteratedFDeriv ℝ 3 φ z).le_opNorm (fun _ : Fin 3 => v)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  calc ‖iteratedFDeriv ℝ 3 φ z (fun _ => v)‖
      ≤ ‖iteratedFDeriv ℝ 3 φ z‖ * ‖v‖ ^ 3 := h
    _ ≤ M * ‖v‖ ^ 3 := mul_le_mul_of_nonneg_right (hM z) (by positivity)

/-- Third-order Taylor bound on a normed space, with the constant `M` (not `M/6`):
`|φ(a+v) - φ a - Dφ(a)v - ½ D²φ(a)(v,v)| ≤ M ‖v‖³` when `‖D³φ‖ ≤ M`. -/
theorem rvs_taylor3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} (hφ : ContDiff ℝ 3 φ) {M : ℝ} (hM : ∀ z, ‖iteratedFDeriv ℝ 3 φ z‖ ≤ M)
    (a v : E) :
    ‖φ (a + v) - φ a - iteratedFDeriv ℝ 1 φ a (fun _ => v)
      - (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 φ a (fun _ => v)‖ ≤ M * ‖v‖ ^ 3 := by
  have hg : ContDiff ℝ 3 (fun s : ℝ => φ (a + s • v)) :=
    hφ.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have h := rvs_taylor1d (fun s : ℝ => φ (a + s • v)) hg (M * ‖v‖ ^ 3) (fun t => by
    rw [rvs_iteratedDeriv_line hφ a v 3 le_rfl t]
    exact rvs_iteratedFDeriv3_line_bound hM _ v)
  rw [rvs_iteratedDeriv_line hφ a v 1 (by norm_num) 0,
    rvs_iteratedDeriv_line hφ a v 2 (by norm_num) 0] at h
  simpa only [one_smul, zero_smul, add_zero] using h

end RieszChaos.ProofsB
