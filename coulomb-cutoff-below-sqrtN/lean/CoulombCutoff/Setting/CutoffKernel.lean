module

public import CoulombCutoff.Setting.Kernel

/-!
# Cutoff kernels

Realises the class of cutoff kernels of rev3 (`eq:core`) and the kernel
`K_ε(x) = ω x / max(|x|, ε)³` of rev4 §2, nodes A.Set.4, A.Set.5, A.Set.6.
Lean form: the Lipschitz condition is the pointwise inequality with constant `C₀ ε⁻³`.
-/

@[expose] public section

namespace CoulombCutoff

/-- The class of cutoff kernels (rev3 `eq:core`; A.Set.4): odd, equal to `K` outside `B_ε`,
and Lipschitz with constant `C₀ ε⁻³`. -/
structure IsCutoffKernel (ω ε C₀ : ℝ) (Kε : Pos → Pos) : Prop where
  /-- `Kε` is odd. -/
  odd : ∀ x, Kε (-x) = -Kε x
  /-- `Kε = K` outside the ball of radius `ε`. -/
  eq_outside : ∀ x, ε ≤ ‖x‖ → Kε x = coulombKernel ω x
  /-- `Kε` is Lipschitz with constant `C₀ ε⁻³`. -/
  lipschitz : ∀ x y, ‖Kε x - Kε y‖ ≤ C₀ * (ε ^ 3)⁻¹ * ‖x - y‖

/-- The cutoff kernel `K_ε(x) = ω x / max(|x|, ε)³` of rev4 §2 (A.Set.5). -/
noncomputable def maxCutoffKernel (ω ε : ℝ) (x : Pos) : Pos := (ω * (max ‖x‖ ε ^ 3)⁻¹) • x

/-- Elementary estimate: for `a, b ≥ ε > 0`, `|a⁻³ - b⁻³| b ≤ 3 ε⁻³ |a - b|`. -/
lemma abs_inv_cube_sub_mul_le {a b ε : ℝ} (hε : 0 < ε) (ha : ε ≤ a) (hb : ε ≤ b) :
    |(a ^ 3)⁻¹ - (b ^ 3)⁻¹| * b ≤ 3 * (ε ^ 3)⁻¹ * |a - b| := by
  have ha0 : 0 < a := hε.trans_le ha
  have hb0 : 0 < b := hε.trans_le hb
  set u := a⁻¹ with hu
  set v := b⁻¹ with hv
  have hu0 : 0 < u := inv_pos.mpr ha0
  have hv0 : 0 < v := inv_pos.mpr hb0
  have hue : u ≤ ε⁻¹ := inv_anti₀ hε ha
  have hve : v ≤ ε⁻¹ := inv_anti₀ hε hb
  have hvb : v * b = 1 := inv_mul_cancel₀ hb0.ne'
  have key : (a ^ 3)⁻¹ - (b ^ 3)⁻¹ = (b - a) * (u * v * (u ^ 2 + u * v + v ^ 2)) := by
    simp only [hu, hv]
    field_simp
    ring
  have h3 : u * (u ^ 2 + u * v + v ^ 2) ≤ 3 * (ε ^ 3)⁻¹ := by
    have : (ε ^ 3)⁻¹ = ε⁻¹ ^ 3 := by rw [inv_pow]
    rw [this]
    have h1 : u ^ 2 ≤ ε⁻¹ ^ 2 := pow_le_pow_left₀ hu0.le hue 2
    have h2 : u * v ≤ ε⁻¹ ^ 2 := by nlinarith
    have h4 : v ^ 2 ≤ ε⁻¹ ^ 2 := pow_le_pow_left₀ hv0.le hve 2
    have h5 : u * (u ^ 2 + u * v + v ^ 2) ≤ ε⁻¹ * (3 * ε⁻¹ ^ 2) := by
      apply mul_le_mul hue (by linarith) (by positivity) (by positivity)
    nlinarith
  rw [key, abs_mul, abs_of_pos (by positivity : 0 < u * v * (u ^ 2 + u * v + v ^ 2)),
    abs_sub_comm b a]
  calc |a - b| * (u * v * (u ^ 2 + u * v + v ^ 2)) * b
      = |a - b| * (u * (u ^ 2 + u * v + v ^ 2)) * (v * b) := by ring
    _ = |a - b| * (u * (u ^ 2 + u * v + v ^ 2)) := by rw [hvb, mul_one]
    _ ≤ |a - b| * (3 * (ε ^ 3)⁻¹) := mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
    _ = 3 * (ε ^ 3)⁻¹ * |a - b| := by ring

/-- rev4 §2: `K_ε` belongs to the class of rev3 `eq:core`, with a universal constant (A.Set.6). -/
theorem maxCutoffKernel_isCutoffKernel :
    ∃ C₀ : ℝ, ∀ ω ∈ ({1, -1} : Set ℝ), ∀ ε > 0, IsCutoffKernel ω ε C₀ (maxCutoffKernel ω ε) := by
  refine ⟨4, ?_⟩
  intro ω hω ε hε
  have hω1 : |ω| = 1 := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hω
    rcases hω with rfl | rfl <;> simp
  refine ⟨?_, ?_, ?_⟩
  · intro x
    simp [maxCutoffKernel]
  · intro x hx
    simp [maxCutoffKernel, coulombKernel, max_eq_left hx]
  · intro x y
    set a := max ‖x‖ ε with ha
    set b := max ‖y‖ ε with hb
    have hεa : ε ≤ a := le_max_right _ _
    have hεb : ε ≤ b := le_max_right _ _
    have ha0 : 0 < a := hε.trans_le hεa
    have hyb : ‖y‖ ≤ b := le_max_left _ _
    have hab : |a - b| ≤ ‖x - y‖ := by
      have := abs_max_sub_max_le_max ‖x‖ ε ‖y‖ ε
      simp only [sub_self, abs_zero] at this
      refine this.trans ?_
      simp only [max_le_iff]
      exact ⟨abs_norm_sub_norm_le x y, norm_nonneg _⟩
    have hA : (a ^ 3)⁻¹ ≤ (ε ^ 3)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ hε.le hεa 3)
    have heq : maxCutoffKernel ω ε x - maxCutoffKernel ω ε y
        = ω • ((a ^ 3)⁻¹ • (x - y) + ((a ^ 3)⁻¹ - (b ^ 3)⁻¹) • y) := by
      simp only [maxCutoffKernel, ← ha, ← hb, smul_sub, sub_smul, smul_add, smul_smul]
      module
    rw [heq, norm_smul, Real.norm_eq_abs, hω1, one_mul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < (a ^ 3)⁻¹)]
    have h1 := abs_inv_cube_sub_mul_le hε hεa hεb
    have h2 : |(a ^ 3)⁻¹ - (b ^ 3)⁻¹| * ‖y‖ ≤ 3 * (ε ^ 3)⁻¹ * |a - b| :=
      (mul_le_mul_of_nonneg_left hyb (abs_nonneg _)).trans h1
    have h3 : (a ^ 3)⁻¹ * ‖x - y‖ ≤ (ε ^ 3)⁻¹ * ‖x - y‖ :=
      mul_le_mul_of_nonneg_right hA (norm_nonneg _)
    have h4 : 3 * (ε ^ 3)⁻¹ * |a - b| ≤ 3 * (ε ^ 3)⁻¹ * ‖x - y‖ :=
      mul_le_mul_of_nonneg_left hab (by positivity)
    nlinarith

end CoulombCutoff
