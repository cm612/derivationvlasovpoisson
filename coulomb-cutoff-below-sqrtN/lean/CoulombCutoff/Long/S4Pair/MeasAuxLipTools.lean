module

public import CoulombCutoff.Long.S4Pair.LipPre
public import CoulombCutoff.Long.S4Pair.MeasAuxLipFlow

/-!
# Lipschitz-on-a-set calculus (auxiliary to node B.2.1)

Auxiliary to `MeasAuxAe`; realises no numbered statement.  `LipOnSet S g` ("`g` is Lipschitz on
`S` with a nonnegative real constant") with closure under sums, scalar multiples, compositions and
interval integrals with parameter, and the Lipschitz bounds on balls of the elementary scalar
functions used in the weights and in `d_{ik}`: `χ` of a cutoff profile, `K^r = χ(|·|/r) K_ε`,
`R ↦ r_0² (r_0² + |R|²)^{-3/2}`, `R ↦ (ε² + |R|²)⁻¹`, and `a ↦ a/(1 + a)` on `[0, ∞)`.

Main declarations: `LipOnSet`, `LipOnSet.integral`, `IsCutoffProfile.exists_lipschitz`,
`lipOnSet_kernelCut`, `lipOnSet_invCube`, `lipOnSet_invSq`.
-/

@[expose] public section

namespace CoulombCutoff

open Set MeasureTheory

set_option linter.unusedSectionVars false

/-- `g` is Lipschitz on `S` with a nonnegative real constant. -/
def LipOnSet {X V : Type*} [PseudoMetricSpace X] [PseudoMetricSpace V] (S : Set X) (g : X → V) :
    Prop :=
  ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ S, ∀ y ∈ S, dist (g x) (g y) ≤ L * dist x y

section Calculus

variable {X Y V : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

theorem LipOnSet.mono {S S' : Set X} {V : Type*} [PseudoMetricSpace V] {g : X → V}
    (h : LipOnSet S g) (hS : S' ⊆ S) : LipOnSet S' g := by
  obtain ⟨L, hL, h⟩ := h
  exact ⟨L, hL, fun x hx y hy => h x (hS hx) y (hS hy)⟩

theorem lipOnSet_const {S : Set X} {V : Type*} [PseudoMetricSpace V] (c : V) :
    LipOnSet S (fun _ : X => c) :=
  ⟨0, le_rfl, fun x _ y _ => by simp⟩

theorem lipOnSet_id {S : Set X} : LipOnSet S (fun x : X => x) :=
  ⟨1, zero_le_one, fun x _ y _ => by simp⟩

theorem LipOnSet.comp {S : Set X} {T : Set Y} {V : Type*} [PseudoMetricSpace V] {g : Y → V}
    {f : X → Y} (hg : LipOnSet T g) (hf : LipOnSet S f) (hm : MapsTo f S T) :
    LipOnSet S (fun x => g (f x)) := by
  obtain ⟨Lg, hLg, hg⟩ := hg
  obtain ⟨Lf, hLf, hf⟩ := hf
  refine ⟨Lg * Lf, mul_nonneg hLg hLf, fun x hx y hy => ?_⟩
  calc dist (g (f x)) (g (f y)) ≤ Lg * dist (f x) (f y) := hg _ (hm hx) _ (hm hy)
    _ ≤ Lg * (Lf * dist x y) := by gcongr; exact hf x hx y hy
    _ = _ := by ring

variable [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem LipOnSet.add {S : Set X} {f g : X → V} (hf : LipOnSet S f) (hg : LipOnSet S g) :
    LipOnSet S (fun x => f x + g x) := by
  obtain ⟨L, hL, hf⟩ := hf
  obtain ⟨L', hL', hg⟩ := hg
  refine ⟨L + L', add_nonneg hL hL', fun x hx y hy => ?_⟩
  calc dist (f x + g x) (f y + g y) ≤ dist (f x) (f y) + dist (g x) (g y) := dist_add_add_le _ _ _ _
    _ ≤ L * dist x y + L' * dist x y := add_le_add (hf x hx y hy) (hg x hx y hy)
    _ = _ := by ring

theorem LipOnSet.sub {S : Set X} {f g : X → V} (hf : LipOnSet S f) (hg : LipOnSet S g) :
    LipOnSet S (fun x => f x - g x) := by
  obtain ⟨L, hL, hf⟩ := hf
  obtain ⟨L', hL', hg⟩ := hg
  refine ⟨L + L', add_nonneg hL hL', fun x hx y hy => ?_⟩
  calc dist (f x - g x) (f y - g y) ≤ dist (f x) (f y) + dist (g x) (g y) := dist_sub_sub_le _ _ _ _
    _ ≤ L * dist x y + L' * dist x y := add_le_add (hf x hx y hy) (hg x hx y hy)
    _ = _ := by ring

theorem LipOnSet.const_smul {S : Set X} {f : X → V} (hf : LipOnSet S f) (c : ℝ) :
    LipOnSet S (fun x => c • f x) := by
  obtain ⟨L, hL, hf⟩ := hf
  refine ⟨|c| * L, mul_nonneg (abs_nonneg _) hL, fun x hx y hy => ?_⟩
  rw [dist_smul₀, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf x hx y hy) (abs_nonneg _)

theorem LipOnSet.sum {ι : Type*} (s : Finset ι) {S : Set X} {f : ι → X → V}
    (h : ∀ i ∈ s, LipOnSet S (f i)) : LipOnSet S (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using lipOnSet_const (S := S) (0 : V)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- Scalar-vector product with both factors Lipschitz and bounded. -/
theorem LipOnSet.smul_bdd {S : Set X} {a : X → ℝ} {b : X → V} (ha : LipOnSet S a)
    (hb : LipOnSet S b) {A B : ℝ} (hA : ∀ x ∈ S, |a x| ≤ A) (hB : ∀ x ∈ S, ‖b x‖ ≤ B) :
    LipOnSet S (fun x => a x • b x) := by
  obtain ⟨L, hL, ha⟩ := ha
  obtain ⟨L', hL', hb⟩ := hb
  have hA0 : ∀ x ∈ S, 0 ≤ A := fun x hx => (abs_nonneg _).trans (hA x hx)
  have hB0 : ∀ x ∈ S, 0 ≤ B := fun x hx => (norm_nonneg _).trans (hB x hx)
  refine ⟨L * max B 0 + max A 0 * L', by positivity, fun x hx y hy => ?_⟩
  have hBm : B = max B 0 := (max_eq_left (hB0 x hx)).symm
  have hAm : A = max A 0 := (max_eq_left (hA0 x hx)).symm
  rw [← hBm, ← hAm]
  clear hBm hAm
  calc dist (a x • b x) (a y • b y) ≤ dist (a x • b x) (a y • b x) + dist (a y • b x) (a y • b y) :=
          dist_triangle _ _ _
      _ ≤ L * dist x y * B + A * (L' * dist x y) := by
          have h1 : dist (a x • b x) (a y • b x) ≤ dist (a x) (a y) * B := by
            rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, ← Real.dist_eq]
            exact mul_le_mul_of_nonneg_left (hB x hx) dist_nonneg
          have h2 : dist (a y • b x) (a y • b y) ≤ A * dist (b x) (b y) := by
            rw [dist_smul₀, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right (hA y hy) dist_nonneg
          have h3 : dist (a x) (a y) * B ≤ L * dist x y * B :=
            mul_le_mul_of_nonneg_right (ha x hx y hy) (hB0 x hx)
          have h4 : A * dist (b x) (b y) ≤ A * (L' * dist x y) :=
            mul_le_mul_of_nonneg_left (hb x hx y hy) (hA0 x hx)
          linarith
      _ = _ := by ring

/-- Parametric interval integral of integrands Lipschitz in the parameter uniformly in `s`. -/
theorem LipOnSet.integral {S : Set X} {a b : ℝ} (hab : a ≤ b) {g : X → ℝ → V} {L : ℝ}
    (hL : 0 ≤ L) (hg : ∀ s ∈ Icc a b, ∀ x ∈ S, ∀ y ∈ S, dist (g x s) (g y s) ≤ L * dist x y)
    (hint : ∀ x ∈ S, IntervalIntegrable (g x) volume a b) :
    LipOnSet S (fun x => ∫ s in a..b, g x s) := by
  refine ⟨L * (b - a), mul_nonneg hL (sub_nonneg.2 hab), fun x hx y hy => ?_⟩
  rw [dist_eq_norm, ← intervalIntegral.integral_sub (hint x hx) (hint y hy)]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
    (f := fun s => g x s - g y s) (C := L * dist x y) (fun s hs => by
      rw [uIoc_of_le hab] at hs
      rw [← dist_eq_norm]; exact hg s ⟨hs.1.le, hs.2⟩ x hx y hy)
  rw [abs_of_nonneg (sub_nonneg.2 hab)] at this
  calc _ ≤ _ := this
    _ = _ := by ring

end Calculus

section Elementary

variable {X : Type*} [PseudoMetricSpace X]

/-- A cutoff profile is globally Lipschitz. -/
theorem IsCutoffProfile.exists_lipschitz {χ : ℝ → ℝ} (hχ : IsCutoffProfile χ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x y, |χ x - χ y| ≤ L * |x - y| := by
  have hd : Continuous (deriv χ) := hχ.contDiff.continuous_deriv (by norm_num)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    hd.continuousOn
  have hb : ∀ x, ‖deriv χ x‖ ≤ max C 0 := by
    intro x
    by_cases hx : x ∈ Icc (1 : ℝ) 2
    · exact (hC x hx).trans (le_max_left _ _)
    · rw [mem_Icc, not_and_or, not_le, not_le] at hx
      rcases hx with hx | hx
      · have : deriv χ x = 0 := by
          have : χ =ᶠ[nhds x] fun _ => (1 : ℝ) :=
            Filter.eventually_of_mem (Iio_mem_nhds hx) fun y hy => hχ.eq_one y (le_of_lt hy)
          rw [this.deriv_eq]; simp
        rw [this]; simp
      · have : deriv χ x = 0 := by
          have : χ =ᶠ[nhds x] fun _ => (0 : ℝ) :=
            Filter.eventually_of_mem (Ioi_mem_nhds hx) fun y hy => hχ.eq_zero y (le_of_lt hy)
          rw [this.deriv_eq]; simp
        rw [this]; simp
  have hlip : LipschitzWith (max C 0).toNNReal χ :=
    lipschitzWith_of_nnNorm_deriv_le (hχ.contDiff.differentiable (by norm_num)) fun x => by
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (le_max_right _ _)]; exact hb x
  refine ⟨max C 0, le_max_right _ _, fun x y => ?_⟩
  have := hlip.dist_le_mul x y
  rw [Real.coe_toNNReal _ (le_max_right _ _)] at this
  simpa [Real.dist_eq] using this

/-- A `C¹` function is Lipschitz on balls. -/
theorem lipOnSet_of_contDiff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [ProperSpace E] {g : E → ℝ} (hg : ContDiff ℝ 1 g) (ρ : ℝ) :
    LipOnSet (Metric.closedBall (0 : E) ρ) g := by
  obtain ⟨K, hK⟩ := (hg.contDiffOn (s := Metric.closedBall (0 : E) ρ)).exists_lipschitzOnWith
    one_ne_zero (convex_closedBall _ _) (isCompact_closedBall _ _)
  exact ⟨K, K.2, fun x hx y hy => hK.dist_le_mul x hx y hy⟩

/-- `R ↦ r₀² (r₀² + |R|²)^{-3/2}` is `C¹` (`r₀ ≠ 0`). -/
theorem contDiff_invCube {r0 : ℝ} (hr : r0 ≠ 0) :
    ContDiff ℝ 1 (fun R : Pos => r0 ^ 2 / (r0 ^ 2 + ‖R‖ ^ 2) ^ (3 / 2 : ℝ)) := by
  have h0 : ∀ R : Pos, r0 ^ 2 + ‖R‖ ^ 2 ≠ 0 := fun R => by positivity
  have h1 : ContDiff ℝ 1 (fun R : Pos => r0 ^ 2 + ‖R‖ ^ 2) :=
    contDiff_const.add (contDiff_norm_sq ℝ)
  exact contDiff_const.div (h1.rpow_const_of_ne h0) fun R => by
    have : 0 < r0 ^ 2 + ‖R‖ ^ 2 := by positivity
    exact (Real.rpow_pos_of_pos this _).ne'

/-- `R ↦ (ε² + |R|²)⁻¹` is `C¹` (`ε ≠ 0`). -/
theorem contDiff_invSq {ε : ℝ} (hε : ε ≠ 0) :
    ContDiff ℝ 1 (fun R : Pos => (ε ^ 2 + ‖R‖ ^ 2)⁻¹) := by
  have h0 : ∀ R : Pos, ε ^ 2 + ‖R‖ ^ 2 ≠ 0 := fun R => by positivity
  exact (contDiff_const.add (contDiff_norm_sq ℝ)).inv h0

/-- `R ↦ r₀² (r₀² + |R|²)^{-3/2}` is Lipschitz on balls (`r₀ ≠ 0`). -/
theorem lipOnSet_invCube {r0 : ℝ} (hr : r0 ≠ 0) (ρ : ℝ) :
    LipOnSet (Metric.closedBall (0 : Pos) ρ)
      (fun R : Pos => r0 ^ 2 / (r0 ^ 2 + ‖R‖ ^ 2) ^ (3 / 2 : ℝ)) :=
  lipOnSet_of_contDiff (contDiff_invCube hr) ρ

/-- `R ↦ (ε² + |R|²)⁻¹` is Lipschitz on balls (`ε ≠ 0`). -/
theorem lipOnSet_invSq {ε : ℝ} (hε : ε ≠ 0) (ρ : ℝ) :
    LipOnSet (Metric.closedBall (0 : Pos) ρ) (fun R : Pos => (ε ^ 2 + ‖R‖ ^ 2)⁻¹) :=
  lipOnSet_of_contDiff (contDiff_invSq hε) ρ

/-- `a ↦ a/(1 + a)` is `1`-Lipschitz on `[0, ∞)`, so composition preserves `LipOnSet`. -/
theorem LipOnSet.div_one_add {S : Set X} {g : X → ℝ} (hg : LipOnSet S g) (h0 : ∀ x ∈ S, 0 ≤ g x) :
    LipOnSet S (fun x => g x / (1 + g x)) := by
  obtain ⟨L, hL, hg⟩ := hg
  refine ⟨L, hL, fun x hx y hy => ?_⟩
  have ha := h0 x hx
  have hb := h0 y hy
  have e : g x / (1 + g x) - g y / (1 + g y) = (g x - g y) / ((1 + g x) * (1 + g y)) := by
    field_simp; ring
  rw [Real.dist_eq, e, abs_div, abs_of_pos (by positivity : 0 < (1 + g x) * (1 + g y))]
  have : 1 ≤ (1 + g x) * (1 + g y) := by nlinarith
  calc |g x - g y| / ((1 + g x) * (1 + g y)) ≤ |g x - g y| / 1 :=
        div_le_div_of_nonneg_left (abs_nonneg _) one_pos this
    _ = dist (g x) (g y) := by rw [div_one, Real.dist_eq]
    _ ≤ _ := hg x hx y hy

/-- `K^r = χ(|·|/r) K_ε` is Lipschitz on balls (`r > 0`, `K_ε` Lipschitz with `K_ε 0 = 0`). -/
theorem lipOnSet_kernelCut {χ : ℝ → ℝ} (hχ : IsCutoffProfile χ) {Kε : Pos → Pos} {Lk : ℝ}
    (hLk : 0 ≤ Lk) (hK : ∀ x y, ‖Kε x - Kε y‖ ≤ Lk * ‖x - y‖) (hK0 : Kε 0 = 0) {r : ℝ}
    (hr : 0 < r) (ρ : ℝ) :
    LipOnSet (Metric.closedBall (0 : Pos) ρ) (fun x : Pos => χ (‖x‖ / r) • Kε x) := by
  obtain ⟨L, hL, hχL⟩ := hχ.exists_lipschitz
  have ha : LipOnSet (Metric.closedBall (0 : Pos) ρ) (fun x : Pos => χ (‖x‖ / r)) := by
    refine ⟨L / r, by positivity, fun x _ y _ => ?_⟩
    rw [Real.dist_eq, dist_eq_norm]
    calc |χ (‖x‖ / r) - χ (‖y‖ / r)| ≤ L * |‖x‖ / r - ‖y‖ / r| := hχL _ _
      _ = L / r * |‖x‖ - ‖y‖| := by
          rw [← sub_div, abs_div, abs_of_pos hr]; field_simp
      _ ≤ L / r * ‖x - y‖ := by
          gcongr; exact abs_norm_sub_norm_le _ _
  have hb : LipOnSet (Metric.closedBall (0 : Pos) ρ) Kε :=
    ⟨Lk, hLk, fun x _ y _ => by rw [dist_eq_norm, dist_eq_norm]; exact hK x y⟩
  refine ha.smul_bdd hb (A := 1) (B := Lk * ρ) (fun x _ => ?_) (fun x hx => ?_)
  · rw [abs_of_nonneg (hχ.mem_Icc_fixedCore _).1]; exact (hχ.mem_Icc_fixedCore _).2
  · have h1 := hK x 0
    rw [hK0, sub_zero, sub_zero] at h1
    have h2 : ‖x‖ ≤ ρ := by simpa using hx
    exact h1.trans (by gcongr)

end Elementary


end CoulombCutoff
