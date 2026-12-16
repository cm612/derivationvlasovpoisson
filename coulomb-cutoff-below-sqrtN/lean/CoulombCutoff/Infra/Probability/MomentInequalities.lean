module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.MeasureTheory.Order.Group.Lattice
public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Rosenthal--Pinelis moment inequality for bounded independent sums

Deep input of the route to `eq:glz` of rev4 (R4.3.2; node A.I6.4), not stated in the paper:
the Rosenthal--Pinelis inequality with the sharp `q`-dependence, in *sum form*,
`‖∑ ξ_i‖_q ≤ C (√q (∑ E ξ_i²)^{1/2} + q (∑ E |ξ_i|^q)^{1/q})`, `q ≥ 2`, for independent centred
bounded real `ξ_i`, and its corollary for non-negative bounded summands.

Route (DECOMPOSE of A.I6.4, see `harness/notes/A.I6.4.md`): the elementary leave-one-out
argument. With `f(s) = s |s|^{q-2}` (`signedPow`), `|S|^q = ∑_i ξ_i f(S)` and
`E[ξ_i f(S - ξ_i)] = 0`, so `E|S|^q = ∑_i E[ξ_i (f(S) - f(S - ξ_i))]`; the mean value theorem and
an `ε = 1/q` splitting bound each increment, Jensen bounds `E|S - ξ_i|^q ≤ E|S|^q`, and an
algebraic recursion closes the bound with `C = 3`. No entropy method and no Talagrand inequality
are needed. Boundedness is assumed (every application has bounded kernels).
Main declarations: `rosenthal_real`, `rosenthal_sum_moment`, `nonneg_sum_moment`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory ProbabilityTheory
open scoped ENNReal

universe u

/-- The signed power `f(s) = s |s|^{q-2}` (that is `sign(s) |s|^{q-1}`), so that `s f(s) = |s|^q`
and `f' = (q-1) |s|^{q-2}`. -/
noncomputable def signedPow (q s : ℝ) : ℝ := s * |s| ^ (q - 2)

/-- R1: `|s|^q = s f(s)` for `q ≥ 2`. -/
theorem abs_rpow_eq_mul_signedPow {q : ℝ} (hq : 2 ≤ q) (s : ℝ) :
    |s| ^ q = s * signedPow q s := by
  unfold signedPow
  rcases eq_or_ne s 0 with rfl | hs
  · simp; exact Real.zero_rpow (by linarith)
  · have hpos : 0 < |s| := abs_pos.mpr hs
    have h : |s| ^ q = |s| ^ ((2 : ℕ) + (q - 2)) := by
      rw [show ((2 : ℕ) : ℝ) + (q - 2) = q by push_cast; ring]
    rw [h, Real.rpow_add hpos, ← mul_assoc, Real.rpow_natCast, sq_abs]
    ring

/-- `signedPow` on nonnegative reals is the power `x^(q-1)`. -/
theorem signedPow_of_nonneg {q x : ℝ} (hq : 2 ≤ q) (hx : 0 ≤ x) :
    signedPow q x = x ^ (q - 1) := by
  unfold signedPow
  rcases hx.eq_or_lt with rfl | hx
  · simp; exact (Real.zero_rpow (by linarith)).symm
  · rw [abs_of_pos hx, show q - 1 = 1 + (q - 2) by ring, Real.rpow_add hx, Real.rpow_one]

/-- `signedPow` is odd. -/
theorem signedPow_neg (q x : ℝ) : signedPow q (-x) = - signedPow q x := by
  unfold signedPow; rw [abs_neg]; ring

/-- Nonnegative ordered case of the Lipschitz bound, with a free upper bound `M`. -/
theorem signedPow_sub_le_of_nonneg {q a b M : ℝ} (hq : 2 ≤ q) (hb : 0 ≤ b) (hba : b ≤ a)
    (haM : a ≤ M) :
    0 ≤ signedPow q a - signedPow q b ∧
    signedPow q a - signedPow q b ≤ (q - 1) * (a - b) * M ^ (q - 2) := by
  have ha : 0 ≤ a := hb.trans hba
  rw [signedPow_of_nonneg hq ha, signedPow_of_nonneg hq hb]
  refine ⟨sub_nonneg.mpr (Real.rpow_le_rpow hb hba (by linarith)), ?_⟩
  have hM : a ^ (q - 2) ≤ M ^ (q - 2) := Real.rpow_le_rpow ha haM (by linarith)
  rcases eq_or_lt_of_le ha with rfl | hapos
  · have : b = 0 := le_antisymm hba hb
    subst this; simp
  · have hb' : 0 ≤ b / a := by positivity
    have key : 1 + (q - 1) * (b / a - 1) ≤ (1 + (b / a - 1)) ^ (q - 1) :=
      one_add_mul_self_le_rpow_one_add (by linarith) (by linarith)
    have e1 : 1 + (b / a - 1) = b / a := by ring
    rw [e1, Real.div_rpow hb ha] at key
    have hpa : 0 < a ^ (q - 1) := Real.rpow_pos_of_pos hapos _
    have e2 : a ^ (q - 1) = a * a ^ (q - 2) := by
      rw [show q - 1 = 1 + (q - 2) by ring, Real.rpow_add hapos, Real.rpow_one]
    have key2 : a ^ (q - 1) + (q - 1) * (b - a) * a ^ (q - 2) ≤ b ^ (q - 1) := by
      have h4 := mul_le_mul_of_nonneg_left key hpa.le
      rw [mul_add, mul_div_cancel₀ _ hpa.ne'] at h4
      have h3 : a ^ (q - 1) * ((q - 1) * (b / a - 1)) = (q - 1) * (b - a) * a ^ (q - 2) := by
        rw [e2]; field_simp
      nlinarith
    have h5 : (q - 1) * (a - b) * a ^ (q - 2) ≤ (q - 1) * (a - b) * M ^ (q - 2) :=
      mul_le_mul_of_nonneg_left hM (mul_nonneg (by linarith) (by linarith))
    nlinarith

/-- Lipschitz bound with free `M ≥ |a|, |b|`. -/
theorem abs_signedPow_sub_le_of_le {q a b M : ℝ} (hq : 2 ≤ q) (haM : |a| ≤ M) (hbM : |b| ≤ M) :
    |signedPow q a - signedPow q b| ≤ (q - 1) * |a - b| * M ^ (q - 2) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans haM
  have hMp : 0 ≤ M ^ (q - 2) := Real.rpow_nonneg hM0 _
  have hq1 : 1 ≤ q - 1 := by linarith
  have H : ∀ a b : ℝ, 0 ≤ b → b ≤ a → a ≤ M →
      |signedPow q a - signedPow q b| ≤ (q - 1) * |a - b| * M ^ (q - 2) := by
    intro a b hb hba haM
    obtain ⟨h0, h1⟩ := signedPow_sub_le_of_nonneg hq hb hba haM
    rw [abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.mpr hba)]; exact h1
  have H2 : ∀ a b : ℝ, 0 ≤ a → b ≤ 0 → a ≤ M → -b ≤ M →
      |signedPow q a - signedPow q b| ≤ (q - 1) * |a - b| * M ^ (q - 2) := by
    intro a b ha hb haM hbM
    have e : signedPow q a - signedPow q b = a ^ (q - 1) + (-b) ^ (q - 1) := by
      rw [signedPow_of_nonneg hq ha, show b = -(-b) by ring, signedPow_neg,
        signedPow_of_nonneg hq (by linarith)]; simp
    have hA : ∀ x : ℝ, 0 ≤ x → x ≤ M → x ^ (q - 1) ≤ x * M ^ (q - 2) := by
      intro x hx hxM
      rw [← signedPow_of_nonneg hq hx]
      unfold signedPow
      rw [abs_of_nonneg hx]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx hxM (by linarith)) hx
    rw [e, abs_of_nonneg (by linarith : (0:ℝ) ≤ a - b),
      abs_of_nonneg (add_nonneg (Real.rpow_nonneg ha _) (Real.rpow_nonneg (by linarith) _))]
    have h1 := hA a ha haM
    have h2 := hA (-b) (by linarith) hbM
    have h3 : 0 ≤ (a - b) * M ^ (q - 2) := mul_nonneg (by linarith) hMp
    have h4 : (a - b) * M ^ (q - 2) ≤ (q - 1) * (a - b) * M ^ (q - 2) := by
      nlinarith
    have h5 : a ^ (q - 1) + (-b) ^ (q - 1) ≤ (a - b) * M ^ (q - 2) := by
      nlinarith
    exact h5.trans h4
  have haM' := abs_le.mp haM
  have hbM' := abs_le.mp hbM
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · rcases le_total b a with h | h
    · exact H a b hb h haM'.2
    · rw [abs_sub_comm, abs_sub_comm a b]; exact H b a ha h hbM'.2
  · exact H2 a b ha hb haM'.2 (by linarith)
  · rw [abs_sub_comm, abs_sub_comm a b]; exact H2 b a hb ha hbM'.2 (by linarith)
  · have e : |signedPow q a - signedPow q b| = |signedPow q (-a) - signedPow q (-b)| := by
      rw [signedPow_neg, signedPow_neg, ← abs_neg]; congr 1; ring
    have e2 : |a - b| = |-a - -b| := by rw [← abs_neg]; congr 1; ring
    rw [e, e2]
    rcases le_total (-b) (-a) with h | h
    · exact H (-a) (-b) (by linarith) h (by linarith)
    · rw [abs_sub_comm, abs_sub_comm (-a)]; exact H (-b) (-a) (by linarith) h (by linarith)

/-- R3: Lipschitz bound for the signed power, from the mean value theorem:
`|f(a) - f(b)| ≤ (q-1) |a-b| (|b| + |a-b|)^{q-2}` for `q ≥ 2`. -/
theorem abs_signedPow_sub_le {q : ℝ} (hq : 2 ≤ q) (a b : ℝ) :
    |signedPow q a - signedPow q b| ≤ (q - 1) * |a - b| * (|b| + |a - b|) ^ (q - 2) := by
  exact abs_signedPow_sub_le_of_le hq (by
    calc |a| = |b + (a - b)| := by ring_nf
      _ ≤ |b| + |a - b| := abs_add_le _ _) (by linarith [abs_nonneg (a - b)])

/-- R4: splitting `(a+b)^{q-2} ≤ e a^{q-2} + (q+1)^{q-2} b^{q-2}` (cases `b ≤ a/q`, `b > a/q`). -/
theorem add_rpow_le_exp_split {q a b : ℝ} (hq : 2 ≤ q) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ (q - 2) ≤ Real.exp 1 * a ^ (q - 2) + (q + 1) ^ (q - 2) * b ^ (q - 2) := by
  have hq0 : 0 < q := by linarith
  have hp : 0 ≤ q - 2 := by linarith
  have hA : 0 ≤ a ^ (q - 2) := Real.rpow_nonneg ha _
  have hB : 0 ≤ b ^ (q - 2) := Real.rpow_nonneg hb _
  have he : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
  have hq1 : 0 ≤ (q + 1) ^ (q - 2) := Real.rpow_nonneg (by linarith) _
  by_cases h : b ≤ a / q
  · have h1 : a + b ≤ (1 + 1 / q) * a := by
      have : b ≤ a / q := h
      calc a + b ≤ a + a / q := by linarith
        _ = (1 + 1 / q) * a := by ring
    have h2 : (a + b) ^ (q - 2) ≤ (1 + 1 / q) ^ (q - 2) * a ^ (q - 2) := by
      rw [← Real.mul_rpow (by positivity) ha]
      exact Real.rpow_le_rpow (by positivity) h1 hp
    have h3 : (1 + 1 / q) ^ (q - 2) ≤ Real.exp 1 := by
      have h4 : 1 + 1 / q ≤ Real.exp (1 / q) := by linarith [Real.add_one_le_exp (1 / q)]
      calc (1 + 1 / q) ^ (q - 2) ≤ Real.exp (1 / q) ^ (q - 2) :=
            Real.rpow_le_rpow (by positivity) h4 hp
        _ = Real.exp (1 / q * (q - 2)) := (Real.exp_mul _ _).symm
        _ ≤ Real.exp 1 := by
            apply Real.exp_le_exp.mpr
            rw [div_mul_eq_mul_div, div_le_one hq0]; linarith
    have := mul_le_mul_of_nonneg_right h3 hA
    nlinarith [mul_nonneg hq1 hB]
  · push Not at h
    have h1 : a + b ≤ (q + 1) * b := by
      have : a < q * b := by rwa [div_lt_iff₀ hq0, mul_comm] at h
      linarith
    have h2 : (a + b) ^ (q - 2) ≤ (q + 1) ^ (q - 2) * b ^ (q - 2) := by
      rw [← Real.mul_rpow (by linarith) hb]
      exact Real.rpow_le_rpow (by positivity) h1 hp
    nlinarith [mul_nonneg he hA]

/-- R6b: pointwise increment bound, from R3 and R4:
`x (f(s+x) - f(s)) ≤ (q-1) (e x² |s|^{q-2} + (q+1)^{q-2} |x|^q)`. -/
theorem mul_signedPow_sub_le {q : ℝ} (hq : 2 ≤ q) (s x : ℝ) :
    x * (signedPow q (s + x) - signedPow q s) ≤
      (q - 1) * (Real.exp 1 * x ^ 2 * |s| ^ (q - 2) + (q + 1) ^ (q - 2) * |x| ^ q) := by
  have hq1 : 0 ≤ q - 1 := by linarith
  have h1 := abs_signedPow_sub_le hq (s + x) s
  rw [add_sub_cancel_left] at h1
  have h2 := add_rpow_le_exp_split hq (abs_nonneg s) (abs_nonneg x)
  have hxq : |x| ^ q = x ^ 2 * |x| ^ (q - 2) := by
    rcases eq_or_ne x 0 with rfl | hx
    · simp; exact Real.zero_rpow (by linarith)
    · have hpos : 0 < |x| := abs_pos.mpr hx
      have h : |x| ^ q = |x| ^ ((2 : ℕ) + (q - 2)) := by
        rw [show ((2 : ℕ) : ℝ) + (q - 2) = q by push_cast; ring]
      rw [h, Real.rpow_add hpos, Real.rpow_natCast, sq_abs]
  have h3 : x * (signedPow q (s + x) - signedPow q s) ≤ |x| * |signedPow q (s + x) - signedPow q s| := by
    calc _ ≤ |x * (signedPow q (s + x) - signedPow q s)| := le_abs_self _
      _ = _ := abs_mul _ _
  have h4 : |x| * |signedPow q (s + x) - signedPow q s| ≤
      |x| * ((q - 1) * |x| * (|s| + |x|) ^ (q - 2)) :=
    mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
  have h5 : |x| * ((q - 1) * |x| * (|s| + |x|) ^ (q - 2)) = (q - 1) * x ^ 2 * (|s| + |x|) ^ (q - 2) := by
    have : |x| * |x| = x ^ 2 := by rw [← sq, sq_abs]
    calc _ = (q - 1) * (|x| * |x|) * (|s| + |x|) ^ (q - 2) := by ring
      _ = _ := by rw [this]
  have h6 : (q - 1) * x ^ 2 * (|s| + |x|) ^ (q - 2) ≤
      (q - 1) * x ^ 2 * (Real.exp 1 * |s| ^ (q - 2) + (q + 1) ^ (q - 2) * |x| ^ (q - 2)) :=
    mul_le_mul_of_nonneg_left h2 (mul_nonneg hq1 (sq_nonneg _))
  have h7 : (q - 1) * x ^ 2 * (Real.exp 1 * |s| ^ (q - 2) + (q + 1) ^ (q - 2) * |x| ^ (q - 2)) =
      (q - 1) * (Real.exp 1 * x ^ 2 * |s| ^ (q - 2) + (q + 1) ^ (q - 2) * |x| ^ q) := by
    rw [hxq]; ring
  linarith

/-- `signedPow q` is measurable. -/
theorem measurable_signedPow (q : ℝ) : Measurable (signedPow q) := by
  unfold signedPow; fun_prop


section Rosenthal0

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ}
  {ξ : Fin N → Ω → ℝ}

omit [MeasurableSpace Ω] in
/-- A partial sum of `N` summands bounded by `B` is bounded by `N * B`. -/
theorem abs_sum_finset_le (B : ℝ) (hB : ∀ i ω, |ξ i ω| ≤ B) (s : Finset (Fin N)) (ω : Ω) :
    |∑ k ∈ s, ξ k ω| ≤ N * B := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN; rw [Finset.eq_empty_of_isEmpty s]; simp
  · have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB ⟨0, hN⟩ ω)
    calc |∑ k ∈ s, ξ k ω| ≤ ∑ k ∈ s, |ξ k ω| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ s, B := Finset.sum_le_sum fun k _ => hB k ω
      _ = s.card * B := by simp
      _ ≤ N * B := by
          have : (s.card : ℝ) ≤ N := by exact_mod_cast (Finset.card_le_univ s).trans (by simp)
          exact mul_le_mul_of_nonneg_right this hB0

omit [IsProbabilityMeasure P] in
/-- `ξ i` is independent of the sum of the other summands. -/
theorem indepFun_erase (hm : ∀ i, Measurable (ξ i)) (hi : iIndepFun ξ P) (i : Fin N) :
    IndepFun (ξ i) (fun ω => ∑ k ∈ Finset.univ.erase i, ξ k ω) P := by
  have h := hi.indepFun_finset {i} (Finset.univ.erase i) (by simp) hm
  have hφ : Measurable (fun y : ↥({i} : Finset (Fin N)) → ℝ => y ⟨i, Finset.mem_singleton_self i⟩) :=
    measurable_pi_apply _
  have h2 := h.comp (φ := fun y : ({i} : Finset (Fin N)) → ℝ => y ⟨i, Finset.mem_singleton_self i⟩)
    (ψ := fun y : ↥(Finset.univ.erase i) → ℝ => ∑ k, y k)
    hφ (Finset.measurable_sum _ fun k _ => measurable_pi_apply k)
  have e : (fun ω => ∑ k ∈ Finset.univ.erase i, ξ k ω) =
      (fun y : ↥(Finset.univ.erase i) → ℝ => ∑ k, y k) ∘ (fun a (j : ↥(Finset.univ.erase i)) => ξ j a) := by
    funext ω
    simp only [Function.comp]
    exact (Finset.sum_coe_sort (Finset.univ.erase i) (fun k => ξ k ω)).symm
  rw [e]
  exact h2




end Rosenthal0

section Rosenthal

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {N : ℕ}
  (ξ : Fin N → Ω → ℝ)

omit [MeasurableSpace Ω] [IsProbabilityMeasure P] in
/-- `S - ξ_i` is the sum over the other indices. -/
theorem sum_erase_eq (i : Fin N) (ω : Ω) :
    (∑ k, ξ k ω) - ξ i ω = ∑ k ∈ Finset.univ.erase i, ξ k ω :=
  (Finset.sum_erase_eq_sub (Finset.mem_univ i)).symm

/-- Measurability of the leave-one-out sum. -/
theorem measurable_sum_erase (hm : ∀ i, Measurable (ξ i)) (i : Fin N) :
    Measurable (fun ω => ∑ k ∈ Finset.univ.erase i, ξ k ω) :=
  Finset.measurable_sum _ fun k _ => hm k

/-- Measurability of the full sum. -/
theorem measurable_sum (hm : ∀ i, Measurable (ξ i)) :
    Measurable (fun ω => ∑ k, ξ k ω) :=
  Finset.measurable_sum _ fun k _ => hm k

/-- R2: `E[ξ_i f(S - ξ_i)] = 0`, since `ξ_i` is centred and independent of `S - ξ_i`. -/
theorem integral_mul_signedPow_erase (hm : ∀ i, Measurable (ξ i)) (hi : iIndepFun ξ P)
    (hc : ∀ i, ∫ ω, ξ i ω ∂P = 0) (B : ℝ) (hB : ∀ i ω, |ξ i ω| ≤ B) (q : ℝ) (i : Fin N) :
    ∫ ω, ξ i ω * signedPow q ((∑ k, ξ k ω) - ξ i ω) ∂P = 0 := by
  have hind := indepFun_erase hm hi i
  have hind2 := hind.comp (φ := id) (ψ := signedPow q) measurable_id (measurable_signedPow q)
  have h := hind2.integral_fun_mul_eq_mul_integral (hm i).aestronglyMeasurable
    ((measurable_signedPow q).comp (measurable_sum_erase ξ hm i)).aestronglyMeasurable
  simp only [sum_erase_eq]
  simpa [Function.comp, hc i] using h




/-- A measurable function bounded by a constant is integrable on a probability space. -/
theorem integrable_of_abs_le {g : Ω → ℝ} (hg : Measurable g) (C : ℝ) (h : ∀ ω, |g ω| ≤ C) :
    Integrable g P :=
  Integrable.of_bound hg.aestronglyMeasurable C (Filter.Eventually.of_forall fun ω => by
    simpa [Real.norm_eq_abs] using h ω)

/-- Bound `|f(a)| ≤ M^{q-1}` for `|a| ≤ M`, `q ≥ 1`. -/
theorem abs_signedPow_le {q M a : ℝ} (hq : 1 ≤ q) (ha : |a| ≤ M) :
    |signedPow q a| ≤ M ^ (q - 1) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans ha
  rcases eq_or_ne a 0 with rfl | h0
  · simp [signedPow]; exact Real.rpow_nonneg hM0 _
  · have hpos : 0 < |a| := abs_pos.mpr h0
    have : |signedPow q a| = |a| ^ (q - 1) := by
      unfold signedPow
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg a) _), show q - 1 = 1 + (q - 2) by ring, Real.rpow_add hpos, Real.rpow_one]
    rw [this]
    exact Real.rpow_le_rpow (abs_nonneg _) ha (by linarith)

/-- Integrability of `ξ_i f(T)` for bounded measurable `T`. -/
theorem integrable_mul_signedPow (hm : ∀ i, Measurable (ξ i)) (B : ℝ) (hB : ∀ i ω, |ξ i ω| ≤ B)
    {q : ℝ} (hq : 1 ≤ q) (i : Fin N) {T : Ω → ℝ} (hT : Measurable T) (M : ℝ)
    (hTM : ∀ ω, |T ω| ≤ M) :
    Integrable (fun ω => ξ i ω * signedPow q (T ω)) P := by
  refine integrable_of_abs_le P ((hm i).mul ((measurable_signedPow q).comp hT))
    (B * M ^ (q - 1)) fun ω => ?_
  rw [abs_mul]
  exact mul_le_mul (hB i ω) (abs_signedPow_le hq (hTM ω)) (abs_nonneg _)
    ((abs_nonneg _).trans (hB i ω))

/-- R6a: `E|S|^q = ∑_i E[ξ_i (f(S) - f(S - ξ_i))]` (from R1, R2 and linearity). -/
theorem integral_abs_rpow_eq_sum_increments (hm : ∀ i, Measurable (ξ i)) (hi : iIndepFun ξ P)
    (hc : ∀ i, ∫ ω, ξ i ω ∂P = 0) (B : ℝ) (hB : ∀ i ω, |ξ i ω| ≤ B) {q : ℝ} (hq : 2 ≤ q) :
    ∫ ω, |∑ i, ξ i ω| ^ q ∂P =
      ∑ i, ∫ ω, ξ i ω * (signedPow q (∑ k, ξ k ω) - signedPow q ((∑ k, ξ k ω) - ξ i ω)) ∂P := by
  have h1 : ∀ i, Integrable (fun ω => ξ i ω * signedPow q (∑ k, ξ k ω)) P := fun i =>
    integrable_mul_signedPow P ξ hm B hB (by linarith) i (measurable_sum ξ hm) (N * B)
      (fun ω => abs_sum_finset_le B hB Finset.univ ω)
  have h2 : ∀ i, Integrable (fun ω => ξ i ω * signedPow q ((∑ k, ξ k ω) - ξ i ω)) P := fun i =>
    integrable_mul_signedPow P ξ hm B hB (by linarith) i
      ((measurable_sum ξ hm).sub (hm i)) (N * B) (fun ω => by
        rw [sum_erase_eq]; exact abs_sum_finset_le B hB _ ω)
  have e1 : ∀ ω, |∑ i, ξ i ω| ^ q = ∑ i, ξ i ω * signedPow q (∑ k, ξ k ω) := fun ω => by
    rw [abs_rpow_eq_mul_signedPow hq, Finset.sum_mul]
  simp_rw [e1]
  rw [integral_finsetSum _ fun i _ => h1 i]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := integral_mul_signedPow_erase P ξ hm hi hc B hB q i
  simp_rw [mul_sub]
  rw [integral_sub (h1 i) (h2 i), this, sub_zero]



/-- `signedPow` of a positive number is `x^{q-1}`. -/
theorem signedPow_of_pos {q x : ℝ} (hx : 0 < x) : signedPow q x = x ^ (q - 1) := by
  unfold signedPow
  rw [abs_of_pos hx, show q - 1 = 1 + (q - 2) by ring, Real.rpow_add hx, Real.rpow_one]

/-- Tangent-line (subgradient) inequality for `|·|^q`, `q ≥ 1`: `|t|^q + q f(t) x ≤ |t + x|^q`. -/
theorem abs_rpow_tangent {q : ℝ} (hq : 1 ≤ q) (t x : ℝ) :
    |t| ^ q + q * (signedPow q t * x) ≤ |t + x| ^ q := by
  have hq0 : 0 < q := by linarith
  have H : ∀ t x : ℝ, 0 ≤ t → |t| ^ q + q * (signedPow q t * x) ≤ |t + x| ^ q := by
    intro t x ht
    rcases ht.eq_or_lt with rfl | htp
    · have : signedPow q 0 = 0 := by simp [signedPow]
      rw [this]; simp [Real.zero_rpow hq0.ne']
      exact Real.rpow_nonneg (abs_nonneg _) _
    · rw [signedPow_of_pos htp, abs_of_pos htp]
      have ht1 : t ^ (q - 1) * t = t ^ q := by
        rw [← Real.rpow_add_one htp.ne']; congr 1; ring
      by_cases hs : 0 ≤ t + x
      · rw [abs_of_nonneg hs]
        have hb := one_add_mul_self_le_rpow_one_add (s := x / t) (by
          rw [le_div_iff₀ htp]; linarith) hq
        have e1 : 1 + x / t = (t + x) / t := by field_simp
        rw [e1, Real.div_rpow hs htp.le] at hb
        have hpos : 0 < t ^ q := Real.rpow_pos_of_pos htp _
        have h2 := mul_le_mul_of_nonneg_left hb hpos.le
        rw [mul_add, mul_div_cancel₀ _ hpos.ne'] at h2
        have h3 : t ^ q * (q * (x / t)) = q * (t ^ (q - 1) * x) := by
          rw [← ht1]; field_simp
        linarith
      · push Not at hs
        rw [abs_of_neg hs]
        have h0 : 0 ≤ (-(t + x)) ^ q := Real.rpow_nonneg (by linarith) _
        have hpos : 0 < t ^ (q - 1) := Real.rpow_pos_of_pos htp _
        have h1 : t ^ (q - 1) * x ≤ - t ^ (q - 1) * t := by nlinarith
        have h2 : q * (t ^ (q - 1) * x) ≤ - q * t ^ q := by
          rw [← ht1]; nlinarith
        have : 0 ≤ t ^ q := Real.rpow_nonneg htp.le _
        nlinarith
  rcases le_total 0 t with ht | ht
  · exact H t x ht
  · have := H (-t) (-x) (by linarith)
    rw [signedPow_neg, abs_neg, show -t + -x = -(t + x) by ring, abs_neg] at this
    linarith




/-- R5: Jensen with an independent centred summand: `E|S - ξ_i|^q ≤ E|S|^q` for `q ≥ 1` (via the tangent-line inequality and R2). -/
theorem integral_abs_rpow_erase_le (hm : ∀ i, Measurable (ξ i)) (hi : iIndepFun ξ P)
    (hc : ∀ i, ∫ ω, ξ i ω ∂P = 0) (B : ℝ) (hB : ∀ i ω, |ξ i ω| ≤ B) {q : ℝ} (hq : 1 ≤ q)
    (i : Fin N) :
    ∫ ω, |(∑ k, ξ k ω) - ξ i ω| ^ q ∂P ≤ ∫ ω, |∑ k, ξ k ω| ^ q ∂P := by
  have hq0 : 0 < q := by linarith
  have hTm : Measurable (fun ω => (∑ k, ξ k ω) - ξ i ω) := (measurable_sum ξ hm).sub (hm i)
  have hTM : ∀ ω, |(∑ k, ξ k ω) - ξ i ω| ≤ N * B := fun ω => by
    rw [sum_erase_eq]; exact abs_sum_finset_le B hB _ ω
  have hSM : ∀ ω, |∑ k, ξ k ω| ≤ N * B := fun ω => abs_sum_finset_le B hB _ ω
  have iT : Integrable (fun ω => |(∑ k, ξ k ω) - ξ i ω| ^ q) P :=
    integrable_of_abs_le P (hTm.abs.pow_const q) ((N * B) ^ q) fun ω => by
      rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact Real.rpow_le_rpow (abs_nonneg _) (hTM ω) hq0.le
  have iS : Integrable (fun ω => |∑ k, ξ k ω| ^ q) P :=
    integrable_of_abs_le P ((measurable_sum ξ hm).abs.pow_const q) ((N * B) ^ q) fun ω => by
      rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact Real.rpow_le_rpow (abs_nonneg _) (hSM ω) hq0.le
  have iX := integrable_mul_signedPow P ξ hm B hB hq i hTm (N * B) hTM
  have key : ∀ ω, |(∑ k, ξ k ω) - ξ i ω| ^ q + q * (ξ i ω * signedPow q ((∑ k, ξ k ω) - ξ i ω)) ≤
      |∑ k, ξ k ω| ^ q := fun ω => by
    have := abs_rpow_tangent hq ((∑ k, ξ k ω) - ξ i ω) (ξ i ω)
    rw [sub_add_cancel] at this
    linarith [mul_comm (signedPow q ((∑ k, ξ k ω) - ξ i ω)) (ξ i ω)]
  have hmono : ∫ ω, (|(∑ k, ξ k ω) - ξ i ω| ^ q +
      q * (ξ i ω * signedPow q ((∑ k, ξ k ω) - ξ i ω))) ∂P ≤ ∫ ω, |∑ k, ξ k ω| ^ q ∂P :=
    integral_mono (iT.add (iX.const_mul q)) iS key
  rw [integral_add iT (iX.const_mul q), integral_const_mul,
    integral_mul_signedPow_erase P ξ hm hi hc B hB q i] at hmono
  linarith

/-- R6c: `E[ξ_i² |S - ξ_i|^{q-2}] ≤ E ξ_i² (E|S|^q)^{(q-2)/q}` (independence, Lyapunov, R5). -/
theorem integral_sq_mul_rpow_erase_le (hm : ∀ i, Measurable (ξ i)) (hi : iIndepFun ξ P)
    (hc : ∀ i, ∫ ω, ξ i ω ∂P = 0) (B : ℝ) (hB : ∀ i ω, |ξ i ω| ≤ B) {q : ℝ} (hq : 2 ≤ q)
    (i : Fin N) :
    ∫ ω, ξ i ω ^ 2 * |(∑ k, ξ k ω) - ξ i ω| ^ (q - 2) ∂P ≤
      (∫ ω, ξ i ω ^ 2 ∂P) * (∫ ω, |∑ k, ξ k ω| ^ q ∂P) ^ ((q - 2) / q) := by
  have hq0 : 0 < q := by linarith
  have hp0 : 0 ≤ (q - 2) / q := div_nonneg (by linarith) hq0.le
  have hp1 : (q - 2) / q ≤ 1 := by rw [div_le_one hq0]; linarith
  have hTm : Measurable (fun ω => (∑ k, ξ k ω) - ξ i ω) := (measurable_sum ξ hm).sub (hm i)
  have hTM : ∀ ω, |(∑ k, ξ k ω) - ξ i ω| ≤ N * B := fun ω => by
    rw [sum_erase_eq]; exact abs_sum_finset_le B hB _ ω
  have hind := indepFun_erase hm hi i
  have hind2 := hind.comp (φ := fun x : ℝ => x ^ 2) (ψ := fun y : ℝ => |y| ^ (q - 2))
    (by fun_prop) (by fun_prop)
  have h := hind2.integral_fun_mul_eq_mul_integral
    ((hm i).pow_const 2).aestronglyMeasurable
    (((measurable_sum_erase ξ hm i).abs).pow_const (q - 2)).aestronglyMeasurable
  simp only [Function.comp, ← sum_erase_eq] at h
  rw [h]
  have hM0 : 0 ≤ ∫ ω, ξ i ω ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
  refine mul_le_mul_of_nonneg_left ?_ hM0
  -- Lyapunov
  have hqT : Integrable (fun ω => |(∑ k, ξ k ω) - ξ i ω| ^ q) P :=
    integrable_of_abs_le P (hTm.abs.pow_const q) ((N * B) ^ q) fun ω => by
      rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact Real.rpow_le_rpow (abs_nonneg _) (hTM ω) hq0.le
  have hJ := (Real.concaveOn_rpow hp0 hp1).le_map_integral
    (μ := P) (f := fun ω => |(∑ k, ξ k ω) - ξ i ω| ^ q)
    (Real.continuous_rpow_const hp0).continuousOn isClosed_Ici
    (Filter.Eventually.of_forall fun ω => Set.mem_Ici.mpr (Real.rpow_nonneg (abs_nonneg _) _))
    hqT (by
      refine integrable_of_abs_le P ?_ ((N * B) ^ (q - 2)) fun ω => ?_
      · exact (hTm.abs.pow_const q).pow_const _
      · simp only [Function.comp]
        rw [← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hq0.ne',
          abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        exact Real.rpow_le_rpow (abs_nonneg _) (hTM ω) (by linarith))
  have e : ∀ ω, (|(∑ k, ξ k ω) - ξ i ω| ^ q) ^ ((q - 2) / q) = |(∑ k, ξ k ω) - ξ i ω| ^ (q - 2) :=
    fun ω => by rw [← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hq0.ne']
  simp only [Function.comp, e] at hJ
  refine hJ.trans (Real.rpow_le_rpow (integral_nonneg fun ω => Real.rpow_nonneg (abs_nonneg _) _)
    (integral_abs_rpow_erase_le P ξ hm hi hc B hB (by linarith) i) hp0)




/-- R6: the moment recursion
`E|S|^q ≤ (q-1) e (∑ E ξ_i²) (E|S|^q)^{(q-2)/q} + (q-1)(q+1)^{q-2} ∑ E|ξ_i|^q`
(R6a, then R6b integrated with `s = S - ξ_i`, `x = ξ_i`, then R6c). -/
theorem rosenthal_recursion (hm : ∀ i, Measurable (ξ i)) (hi : iIndepFun ξ P)
    (hc : ∀ i, ∫ ω, ξ i ω ∂P = 0) (B : ℝ) (hB : ∀ i ω, |ξ i ω| ≤ B) {q : ℝ} (hq : 2 ≤ q) :
    ∫ ω, |∑ i, ξ i ω| ^ q ∂P ≤
      (q - 1) * Real.exp 1 * (∑ i, ∫ ω, ξ i ω ^ 2 ∂P) * (∫ ω, |∑ i, ξ i ω| ^ q ∂P) ^ ((q - 2) / q) +
        (q - 1) * (q + 1) ^ (q - 2) * ∑ i, ∫ ω, |ξ i ω| ^ q ∂P := by
  have hq0 : 0 < q := by linarith
  have hq1 : 0 ≤ q - 1 := by linarith
  refine (integral_abs_rpow_eq_sum_increments P ξ hm hi hc B hB hq).le.trans ?_
  set pw := (∫ ω, |∑ i, ξ i ω| ^ q ∂P) ^ ((q - 2) / q) with hpw
  have hSM : ∀ ω, |∑ k, ξ k ω| ≤ N * B := fun ω => abs_sum_finset_le B hB _ ω
  have hTM : ∀ i ω, |(∑ k, ξ k ω) - ξ i ω| ≤ N * B := fun i ω => by
    rw [sum_erase_eq]; exact abs_sum_finset_le B hB _ ω
  have per : ∀ i, ∫ ω, ξ i ω * (signedPow q (∑ k, ξ k ω) - signedPow q ((∑ k, ξ k ω) - ξ i ω)) ∂P ≤
      (q - 1) * Real.exp 1 * (∫ ω, ξ i ω ^ 2 ∂P) * pw +
        (q - 1) * (q + 1) ^ (q - 2) * ∫ ω, |ξ i ω| ^ q ∂P := by
    intro i
    have hTm : Measurable (fun ω => (∑ k, ξ k ω) - ξ i ω) := (measurable_sum ξ hm).sub (hm i)
    have h1 := integrable_mul_signedPow P ξ hm B hB (by linarith : 1 ≤ q) i (measurable_sum ξ hm)
      (N * B) hSM
    have h2 := integrable_mul_signedPow P ξ hm B hB (by linarith : 1 ≤ q) i hTm (N * B) (hTM i)
    have hL : Integrable (fun ω => ξ i ω * (signedPow q (∑ k, ξ k ω) -
        signedPow q ((∑ k, ξ k ω) - ξ i ω))) P := by
      simp only [mul_sub]; exact h1.sub h2
    have hA : Integrable (fun ω => ξ i ω ^ 2 * |(∑ k, ξ k ω) - ξ i ω| ^ (q - 2)) P := by
      refine integrable_of_abs_le P (((hm i).pow_const 2).mul (hTm.abs.pow_const _))
        (B ^ 2 * (N * B) ^ (q - 2)) fun ω => ?_
      rw [abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      have hB' : ξ i ω ^ 2 ≤ B ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hB i ω) 2
      exact mul_le_mul hB' (Real.rpow_le_rpow (abs_nonneg _) (hTM i ω) (by linarith))
        (Real.rpow_nonneg (abs_nonneg _) _) (sq_nonneg _)
    have hC : Integrable (fun ω => |ξ i ω| ^ q) P := by
      refine integrable_of_abs_le P ((hm i).abs.pow_const q) (B ^ q) fun ω => ?_
      rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact Real.rpow_le_rpow (abs_nonneg _) (hB i ω) hq0.le
    have hR : Integrable (fun ω => (q - 1) * (Real.exp 1 * (ξ i ω ^ 2 *
        |(∑ k, ξ k ω) - ξ i ω| ^ (q - 2)) + (q + 1) ^ (q - 2) * |ξ i ω| ^ q)) P :=
      ((hA.const_mul _).add (hC.const_mul _)).const_mul _
    have hmono : ∫ ω, ξ i ω * (signedPow q (∑ k, ξ k ω) -
        signedPow q ((∑ k, ξ k ω) - ξ i ω)) ∂P ≤
        ∫ ω, (q - 1) * (Real.exp 1 * (ξ i ω ^ 2 * |(∑ k, ξ k ω) - ξ i ω| ^ (q - 2)) +
          (q + 1) ^ (q - 2) * |ξ i ω| ^ q) ∂P := by
      refine integral_mono hL hR fun ω => ?_
      have := mul_signedPow_sub_le hq ((∑ k, ξ k ω) - ξ i ω) (ξ i ω)
      rw [sub_add_cancel] at this
      calc _ = ξ i ω * (signedPow q (∑ k, ξ k ω) - signedPow q ((∑ k, ξ k ω) - ξ i ω)) := rfl
        _ ≤ _ := this.trans (le_of_eq (by ring))
    refine hmono.trans ?_
    rw [integral_const_mul, integral_add (hA.const_mul _) (hC.const_mul _), integral_const_mul,
      integral_const_mul]
    have hc6 := integral_sq_mul_rpow_erase_le P ξ hm hi hc B hB hq i
    have : Real.exp 1 * ∫ ω, ξ i ω ^ 2 * |(∑ k, ξ k ω) - ξ i ω| ^ (q - 2) ∂P ≤
        Real.exp 1 * ((∫ ω, ξ i ω ^ 2 ∂P) * pw) :=
      mul_le_mul_of_nonneg_left hc6 (Real.exp_pos 1).le
    nlinarith [this]
  refine (Finset.sum_le_sum fun i _ => per i).trans (le_of_eq ?_)
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]



end Rosenthal

/-- R7: algebra of the recursion: `m ≤ a m^{(q-2)/q} + b` implies `m^{1/q} ≤ √(2a) + (2b)^{1/q}`
(compare the two summands; if the first dominates, divide by `m^{(q-2)/q}`). -/
theorem rpow_inv_le_of_le_mul_add {m a b q : ℝ} (hm : 0 ≤ m) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hq : 2 ≤ q) (h : m ≤ a * m ^ ((q - 2) / q) + b) :
    m ^ (1 / q) ≤ Real.sqrt (2 * a) + (2 * b) ^ (1 / q) := by
  have hq0 : 0 < q := by linarith
  have hm1 : 0 ≤ m ^ (1 / q) := Real.rpow_nonneg hm _
  have hs : 0 ≤ Real.sqrt (2 * a) := Real.sqrt_nonneg _
  have hb1 : 0 ≤ (2 * b) ^ (1 / q) := Real.rpow_nonneg (by positivity) _
  by_cases hc : b ≤ a * m ^ ((q - 2) / q)
  · have h2 : m ≤ 2 * a * m ^ ((q - 2) / q) := by linarith
    rcases hm.eq_or_lt with rfl | hmpos
    · rw [Real.zero_rpow (by positivity)]; exact add_nonneg hs hb1
    · have hθ : 0 < m ^ ((q - 2) / q) := Real.rpow_pos_of_pos hmpos _
      have hsplit : m = m ^ ((q - 2) / q) * (m ^ (1 / q)) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hm, ← Real.rpow_add hmpos]
        have : (q - 2) / q + 1 / q * ((2 : ℕ) : ℝ) = 1 := by
          push_cast; field_simp; ring
        rw [this, Real.rpow_one]
      have h3 : (m ^ (1 / q)) ^ 2 ≤ 2 * a := by
        have : m ^ ((q - 2) / q) * (m ^ (1 / q)) ^ 2 ≤ m ^ ((q - 2) / q) * (2 * a) := by
          rw [← hsplit]; linarith
        exact le_of_mul_le_mul_left this hθ
      have h4 : m ^ (1 / q) ≤ Real.sqrt (2 * a) := Real.le_sqrt_of_sq_le h3
      linarith
  · push Not at hc
    have h2 : m ≤ 2 * b := by linarith
    have : m ^ (1 / q) ≤ (2 * b) ^ (1 / q) := Real.rpow_le_rpow hm h2 (by positivity)
    linarith

/-- R8n: numerics: `√(2 (q-1) e s) ≤ 3 √q s^{1/2}` and
`(2 (q-1) (q+1)^{q-2} M)^{1/q} ≤ 3 q M^{1/q}` for `q ≥ 2`. -/
theorem rosenthal_numeric {q s M : ℝ} (hq : 2 ≤ q) (hs : 0 ≤ s) (hM : 0 ≤ M) :
    Real.sqrt (2 * ((q - 1) * Real.exp 1 * s)) + (2 * ((q - 1) * (q + 1) ^ (q - 2) * M)) ^ (1 / q) ≤
      3 * Real.sqrt q * s ^ (1 / 2 : ℝ) + 3 * q * M ^ (1 / q) := by
  have hq0 : 0 < q := by linarith
  have hq1 : 0 ≤ q - 1 := by linarith
  have hM1 : 0 ≤ M ^ (1 / q) := Real.rpow_nonneg hM _
  have h1 : Real.sqrt (2 * ((q - 1) * Real.exp 1 * s)) ≤ 3 * Real.sqrt q * s ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have he := Real.exp_one_lt_d9
    norm_num at he
    rw [mul_pow, mul_pow, Real.sq_sqrt hq0.le, Real.sq_sqrt hs]
    have : 0 ≤ (q - 1) * s := mul_nonneg hq1 hs
    nlinarith [mul_nonneg hq0.le hs]
  have h2 : (2 * ((q - 1) * (q + 1) ^ (q - 2) * M)) ^ (1 / q) ≤ 3 * q * M ^ (1 / q) := by
    have hq1' : 0 ≤ (q + 1) ^ (q - 2) := Real.rpow_nonneg (by linarith) _
    have hpos : 0 ≤ 2 * (q - 1) := by linarith
    rw [show 2 * ((q - 1) * (q + 1) ^ (q - 2) * M) = (2 * (q - 1)) * (q + 1) ^ (q - 2) * M by ring,
      Real.mul_rpow (mul_nonneg hpos hq1') hM, Real.mul_rpow hpos hq1']
    have a1 : (2 * (q - 1)) ^ (1 / q) ≤ 2 := by
      have hb : 1 + (q - 1) ≤ (1 + 1) ^ (q - 1) :=
        by simpa using one_add_mul_self_le_rpow_one_add (s := 1) (by norm_num) (p := q - 1) (by linarith)
      have h2q : (2 : ℝ) ^ q = 2 * 2 ^ (q - 1) := by
        rw [show q = 1 + (q - 1) by ring, Real.rpow_add (by norm_num), Real.rpow_one]
        ring_nf
      have h3 : 2 * (q - 1) ≤ 2 ^ q := by
        rw [h2q]; norm_num at hb; linarith
      calc (2 * (q - 1)) ^ (1 / q) ≤ ((2 : ℝ) ^ q) ^ (1 / q) :=
            Real.rpow_le_rpow hpos h3 (by positivity)
        _ = 2 := by rw [← Real.rpow_mul (by norm_num), mul_one_div_cancel hq0.ne', Real.rpow_one]
    have a2 : ((q + 1) ^ (q - 2)) ^ (1 / q) ≤ q + 1 := by
      rw [← Real.rpow_mul (by linarith)]
      calc (q + 1) ^ ((q - 2) * (1 / q)) ≤ (q + 1) ^ (1 : ℝ) := by
            apply Real.rpow_le_rpow_of_exponent_le (by linarith)
            rw [mul_one_div, div_le_one hq0]; linarith
        _ = q + 1 := Real.rpow_one _
    have a3 : 0 ≤ ((q + 1) ^ (q - 2)) ^ (1 / q) := Real.rpow_nonneg hq1' _
    have a4 : (2 * (q - 1)) ^ (1 / q) * ((q + 1) ^ (q - 2)) ^ (1 / q) ≤ 2 * (q + 1) :=
      mul_le_mul a1 a2 a3 (by norm_num)
    calc (2 * (q - 1)) ^ (1 / q) * ((q + 1) ^ (q - 2)) ^ (1 / q) * M ^ (1 / q)
        ≤ (2 * (q + 1)) * M ^ (1 / q) := mul_le_mul_of_nonneg_right a4 hM1
      _ ≤ 3 * q * M ^ (1 / q) := mul_le_mul_of_nonneg_right (by linarith) hM1
  linarith

/-- R8: Rosenthal--Pinelis, sum form, real-valued, with constant `3`. -/
theorem rosenthal_real {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {N : ℕ} (ξ : Fin N → Ω → ℝ) (hm : ∀ i, Measurable (ξ i)) (hi : iIndepFun ξ P)
    (hc : ∀ i, ∫ ω, ξ i ω ∂P = 0) (B : ℝ) (hB : ∀ i ω, |ξ i ω| ≤ B) (q : ℝ) (hq : 2 ≤ q) :
    (∫ ω, |∑ i, ξ i ω| ^ q ∂P) ^ (1 / q) ≤
      3 * Real.sqrt q * (∑ i, ∫ ω, ξ i ω ^ 2 ∂P) ^ (1 / 2 : ℝ) +
        3 * q * (∑ i, ∫ ω, |ξ i ω| ^ q ∂P) ^ (1 / q) := by
  have hrec := rosenthal_recursion P ξ hm hi hc B hB hq
  have hm0 : 0 ≤ ∫ ω, |∑ i, ξ i ω| ^ q ∂P :=
    integral_nonneg fun ω => Real.rpow_nonneg (abs_nonneg _) _
  have hs : 0 ≤ ∑ i, ∫ ω, ξ i ω ^ 2 ∂P :=
    Finset.sum_nonneg fun i _ => integral_nonneg fun ω => sq_nonneg _
  have hM : 0 ≤ ∑ i, ∫ ω, |ξ i ω| ^ q ∂P :=
    Finset.sum_nonneg fun i _ => integral_nonneg fun ω => Real.rpow_nonneg (abs_nonneg _) _
  have hq1 : 0 ≤ q - 1 := by linarith
  have ha : 0 ≤ (q - 1) * Real.exp 1 * ∑ i, ∫ ω, ξ i ω ^ 2 ∂P :=
    mul_nonneg (mul_nonneg hq1 (Real.exp_pos 1).le) hs
  have hb : 0 ≤ (q - 1) * (q + 1) ^ (q - 2) * ∑ i, ∫ ω, |ξ i ω| ^ q ∂P :=
    mul_nonneg (mul_nonneg hq1 (Real.rpow_nonneg (by linarith) _)) hM
  exact (rpow_inv_le_of_le_mul_add hm0 ha hb hq hrec).trans (rosenthal_numeric hq hs hM)

section Rosenthal6

/-- The `ℝ≥0∞` lintegral of `‖g‖ₑ^p` is `ofReal` of the Bochner integral of `|g|^p`
for a bounded measurable `g`. -/
theorem lintegral_enorm_rpow_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {g : Ω → ℝ} (hg : Measurable g) (C : ℝ) (hC : ∀ ω, |g ω| ≤ C)
    {p : ℝ} (hp : 0 ≤ p) :
    ∫⁻ ω, ‖g ω‖ₑ ^ p ∂P = ENNReal.ofReal (∫ ω, |g ω| ^ p ∂P) := by
  rw [ofReal_integral_eq_lintegral_ofReal]
  · refine lintegral_congr fun ω => ?_
    rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp]
  · refine integrable_of_abs_le P (hg.abs.pow_const p) (C ^ p) fun ω => ?_
    rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact Real.rpow_le_rpow (abs_nonneg _) (hC ω) hp
  · exact Filter.Eventually.of_forall fun ω => Real.rpow_nonneg (abs_nonneg _) _

/-- R9: conversion of the real-valued bound to `ℝ≥0∞` quantities (`eLpNorm` and lower integrals
equal `ofReal` of the Bochner quantities for bounded measurable summands). -/
theorem rosenthal_ennreal_of_real {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {N : ℕ} (ξ : Fin N → Ω → ℝ) (hm : ∀ i, Measurable (ξ i)) (B : ℝ)
    (hB : ∀ i ω, |ξ i ω| ≤ B) (q : ℝ) (hq : 2 ≤ q) (c : ℝ) (hc : 0 ≤ c)
    (h : (∫ ω, |∑ i, ξ i ω| ^ q ∂P) ^ (1 / q) ≤
      c * Real.sqrt q * (∑ i, ∫ ω, ξ i ω ^ 2 ∂P) ^ (1 / 2 : ℝ) +
        c * q * (∑ i, ∫ ω, |ξ i ω| ^ q ∂P) ^ (1 / q)) :
    eLpNorm (fun ω => ∑ i, ξ i ω) (ENNReal.ofReal q) P ≤
      ENNReal.ofReal c *
        (ENNReal.ofReal (Real.sqrt q) * (∑ i, ∫⁻ ω, ‖ξ i ω‖ₑ ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) +
          ENNReal.ofReal q * (∑ i, ∫⁻ ω, ‖ξ i ω‖ₑ ^ q ∂P) ^ (1 / q)) := by
  have hq0 : 0 < q := by linarith
  have hSm := measurable_sum ξ hm
  have hSM : ∀ ω, |∑ i, ξ i ω| ≤ N * B := fun ω => abs_sum_finset_le B hB _ ω
  have e1 : eLpNorm (fun ω => ∑ i, ξ i ω) (ENNReal.ofReal q) P =
      ENNReal.ofReal ((∫ ω, |∑ i, ξ i ω| ^ q ∂P) ^ (1 / q)) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hq0) ENNReal.ofReal_ne_top
      hSm.aestronglyMeasurable, ENNReal.toReal_ofReal hq0.le,
      lintegral_enorm_rpow_eq P hSm _ hSM hq0.le,
      ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun ω => Real.rpow_nonneg (abs_nonneg _) _)
        (by positivity)]
  have e2 : (∑ i, ∫⁻ ω, ‖ξ i ω‖ₑ ^ (2 : ℝ) ∂P) =
      ENNReal.ofReal (∑ i, ∫ ω, ξ i ω ^ 2 ∂P) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ => integral_nonneg fun ω => sq_nonneg _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [lintegral_enorm_rpow_eq P (hm i) B (hB i) (by norm_num)]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    simp only
    rw [Real.rpow_two, sq_abs]
  have e3 : (∑ i, ∫⁻ ω, ‖ξ i ω‖ₑ ^ q ∂P) = ENNReal.ofReal (∑ i, ∫ ω, |ξ i ω| ^ q ∂P) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ =>
      integral_nonneg fun ω => Real.rpow_nonneg (abs_nonneg _) _]
    exact Finset.sum_congr rfl fun i _ => lintegral_enorm_rpow_eq P (hm i) B (hB i) hq0.le
  have hs : 0 ≤ ∑ i, ∫ ω, ξ i ω ^ 2 ∂P :=
    Finset.sum_nonneg fun i _ => integral_nonneg fun ω => sq_nonneg _
  have hM : 0 ≤ ∑ i, ∫ ω, |ξ i ω| ^ q ∂P :=
    Finset.sum_nonneg fun i _ => integral_nonneg fun ω => Real.rpow_nonneg (abs_nonneg _) _
  rw [e1, e2, e3, ENNReal.ofReal_rpow_of_nonneg hs (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg hM (by positivity), ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
    ← ENNReal.ofReal_mul hq0.le, ← ENNReal.ofReal_add
      (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hs _))
      (mul_nonneg hq0.le (Real.rpow_nonneg hM _)),
    ← ENNReal.ofReal_mul hc]
  refine ENNReal.ofReal_le_ofReal (h.trans (le_of_eq ?_))
  ring

end Rosenthal6

/-- Rosenthal--Pinelis inequality with sharp `q`-dependence, sum form, bounded summands:
for independent centred real `ξ_i` and `q ≥ 2`,
`‖∑ ξ_i‖_q ≤ C (√q (∑ E ξ_i²)^{1/2} + q (∑ E |ξ_i|^q)^{1/q})` with `C` absolute
(Pinelis, Ann. Probab. 22 (1994); Latała, Ann. Probab. 25 (1997); here `C = 3`). -/
theorem rosenthal_sum_moment :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : ℕ) (ξ : Fin N → Ω → ℝ) (_ : ∀ i, Measurable (ξ i)) (_ : iIndepFun ξ P)
      (_ : ∀ i, (∫ ω, ξ i ω ∂P) = 0) (B : ℝ) (_ : ∀ i ω, |ξ i ω| ≤ B) (q : ℝ) (_ : 2 ≤ q),
      eLpNorm (fun ω => ∑ i, ξ i ω) (ENNReal.ofReal q) P ≤
        ENNReal.ofReal C *
          (ENNReal.ofReal (Real.sqrt q) * (∑ i, ∫⁻ ω, ‖ξ i ω‖ₑ ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) +
            ENNReal.ofReal q * (∑ i, ∫⁻ ω, ‖ξ i ω‖ₑ ^ q ∂P) ^ (1 / q)) :=
  ⟨3, by norm_num, fun _ _ P _ _ ξ hm hi hc B hB q hq =>
    rosenthal_ennreal_of_real P ξ hm B hB q hq 3 (by norm_num)
      (rosenthal_real P ξ hm hi hc B hB q hq)⟩

/-- Numerics for R10: `3 √r (b m)^{1/2} + 3 r (2 b^{r-1} m)^{1/r} ≤ 8 (r b + m)` for `r ≥ 1`. -/
theorem nonneg_numeric {r b m : ℝ} (hr : 1 ≤ r) (hb : 0 ≤ b) (hm : 0 ≤ m) :
    3 * Real.sqrt r * (b * m) ^ (1 / 2 : ℝ) + 3 * r * (2 * b ^ (r - 1) * m) ^ (1 / r) ≤
      8 * (r * b + m) := by
  have hr0 : 0 < r := by linarith
  have hA : Real.sqrt r * (b * m) ^ (1 / 2 : ℝ) ≤ (r * b + m) / 2 := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul hr0.le, Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    nlinarith [sq_nonneg (r * b - m)]
  have hB : (2 * b ^ (r - 1) * m) ^ (1 / r) ≤ 2 * ((r - 1) / r * b + 1 / r * m) := by
    have h1 : 0 ≤ b ^ (r - 1) := Real.rpow_nonneg hb _
    rw [Real.mul_rpow (by positivity) hm, Real.mul_rpow (by norm_num) h1,
      ← Real.rpow_mul hb, show (r - 1) * (1 / r) = (r - 1) / r by ring]
    have h2 : (2 : ℝ) ^ (1 / r) ≤ 2 := by
      calc (2 : ℝ) ^ (1 / r) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by rw [div_le_one hr0]; exact hr)
        _ = 2 := Real.rpow_one _
    have h3 : b ^ ((r - 1) / r) * m ^ (1 / r) ≤ (r - 1) / r * b + 1 / r * m :=
      Real.geom_mean_le_arith_mean2_weighted (div_nonneg (by linarith) hr0.le) (by positivity) hb hm
        (by field_simp; ring)
    have h4 : 0 ≤ b ^ ((r - 1) / r) * m ^ (1 / r) :=
      mul_nonneg (Real.rpow_nonneg hb _) (Real.rpow_nonneg hm _)
    calc 2 ^ (1 / r) * b ^ ((r - 1) / r) * m ^ (1 / r)
        = 2 ^ (1 / r) * (b ^ ((r - 1) / r) * m ^ (1 / r)) := by ring
      _ ≤ 2 * ((r - 1) / r * b + 1 / r * m) :=
          mul_le_mul h2 h3 h4 (by norm_num)
  have hB' : 3 * r * (2 * b ^ (r - 1) * m) ^ (1 / r) ≤ 6 * ((r - 1) * b + m) := by
    calc 3 * r * (2 * b ^ (r - 1) * m) ^ (1 / r) ≤ 3 * r * (2 * ((r - 1) / r * b + 1 / r * m)) :=
          mul_le_mul_of_nonneg_left hB (by positivity)
      _ = 6 * ((r - 1) * b + m) := by field_simp; ring
  nlinarith

section Rosenthal7

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

/-- `eLpNorm` of a bounded measurable function is `ofReal` of the real moment. -/
theorem eLpNorm_eq_ofReal_rpow_integral {g : Ω → ℝ} (hg : Measurable g) (C : ℝ)
    (hC : ∀ ω, |g ω| ≤ C) {q : ℝ} (hq : 0 < q) :
    eLpNorm g (ENNReal.ofReal q) P = ENNReal.ofReal ((∫ ω, |g ω| ^ q ∂P) ^ (1 / q)) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hq) ENNReal.ofReal_ne_top
    hg.aestronglyMeasurable, ENNReal.toReal_ofReal hq.le,
    lintegral_enorm_rpow_eq P hg C hC hq.le,
    ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun ω => Real.rpow_nonneg (abs_nonneg _) _)
      (by positivity)]

/-- Real-valued form of R10 for `r ≥ 2`. -/
theorem nonneg_sum_moment_real {N : ℕ} (Y : Fin N → Ω → ℝ) (hm : ∀ i, Measurable (Y i))
    (hi : iIndepFun Y P) (b : ℝ) (hb : 0 ≤ b) (h0 : ∀ i ω, 0 ≤ Y i ω) (hY : ∀ i ω, Y i ω ≤ b)
    (r : ℝ) (hr : 2 ≤ r) :
    eLpNorm (fun ω => ∑ i, Y i ω) (ENNReal.ofReal r) P ≤
      ENNReal.ofReal (9 * ((∑ i, ∫ ω, Y i ω ∂P) + r * b)) := by
  have hr0 : 0 < r := by linarith
  set μ : Fin N → ℝ := fun i => ∫ ω, Y i ω ∂P with hμ
  have hint : ∀ i, Integrable (Y i) P := fun i =>
    integrable_of_abs_le P (hm i) b fun ω => by rw [abs_of_nonneg (h0 i ω)]; exact hY i ω
  have hμ0 : ∀ i, 0 ≤ μ i := fun i => integral_nonneg (h0 i)
  have hμb : ∀ i, μ i ≤ b := fun i => by
    have := integral_mono (hint i) (integrable_const b) (fun ω => hY i ω)
    simpa using this
  set Z : Fin N → Ω → ℝ := fun i ω => Y i ω - μ i with hZ
  have hZm : ∀ i, Measurable (Z i) := fun i => (hm i).sub_const _
  have hZi : iIndepFun Z P := hi.comp (fun i y => y - μ i) fun i => measurable_id.sub_const _
  have hZc : ∀ i, ∫ ω, Z i ω ∂P = 0 := fun i => by
    simp only [hZ]
    rw [integral_sub (hint i) (integrable_const _)]
    simp [hμ]
  have hZB : ∀ i ω, |Z i ω| ≤ b := fun i ω => by
    simp only [hZ]
    rw [abs_le]
    constructor <;> linarith [h0 i ω, hY i ω, hμ0 i, hμb i]
  have hZint : ∀ i, Integrable (Z i) P := fun i => (hint i).sub (integrable_const _)
  -- second moments
  have hsq : ∀ i, ∫ ω, Z i ω ^ 2 ∂P ≤ b * μ i := fun i => by
    have hY2 : Integrable (fun ω => Y i ω ^ 2) P :=
      integrable_of_abs_le P ((hm i).pow_const 2) (b ^ 2) fun ω => by
        rw [abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (h0 i ω) (hY i ω) 2
    have e : ∫ ω, Z i ω ^ 2 ∂P = ∫ ω, Y i ω ^ 2 ∂P - μ i ^ 2 := by
      have : ∀ ω, Z i ω ^ 2 = Y i ω ^ 2 - (2 * μ i) * Y i ω + μ i ^ 2 := fun ω => by
        simp only [hZ]; ring
      simp_rw [this]
      have h1 : Integrable (fun ω => Y i ω ^ 2 - 2 * μ i * Y i ω) P :=
        hY2.sub ((hint i).const_mul _)
      rw [integral_add h1 (integrable_const _),
        integral_sub hY2 ((hint i).const_mul (2 * μ i)), integral_const_mul]
      simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
      change _ = _ - μ i ^ 2
      have : ∫ ω, Y i ω ∂P = μ i := rfl
      rw [this]; ring
    have h2 : ∫ ω, Y i ω ^ 2 ∂P ≤ b * μ i := by
      have := integral_mono hY2 ((hint i).const_mul b) (fun ω => by
        simp only
        nlinarith [h0 i ω, hY i ω])
      rwa [integral_const_mul] at this
    rw [e]; nlinarith [sq_nonneg (μ i)]
  -- r-th moments
  have hrp : ∀ i, ∫ ω, |Z i ω| ^ r ∂P ≤ b ^ (r - 1) * (2 * μ i) := fun i => by
    have hZa : Integrable (fun ω => |Z i ω|) P := (hZint i).abs
    have hpt : ∀ ω, |Z i ω| ^ r ≤ b ^ (r - 1) * (Y i ω + μ i) := fun ω => by
      have hz := hZB i ω
      have e : |Z i ω| ^ r = |Z i ω| * |Z i ω| ^ (r - 1) := by
        rw [← Real.rpow_one_add' (abs_nonneg _) (by linarith)]; congr 1; ring
      rw [e]
      have h3 : |Z i ω| ^ (r - 1) ≤ b ^ (r - 1) :=
        Real.rpow_le_rpow (abs_nonneg _) hz (by linarith)
      have h4 : |Z i ω| ≤ Y i ω + μ i := by
        simp only [hZ]; rw [abs_le]; constructor <;> linarith [h0 i ω, hμ0 i]
      calc |Z i ω| * |Z i ω| ^ (r - 1) ≤ (Y i ω + μ i) * b ^ (r - 1) :=
            mul_le_mul h4 h3 (Real.rpow_nonneg (abs_nonneg _) _)
              (add_nonneg (h0 i ω) (hμ0 i))
        _ = _ := by ring
    have iZr : Integrable (fun ω => |Z i ω| ^ r) P :=
      integrable_of_abs_le P ((hZm i).abs.pow_const r) (b ^ r) fun ω => by
        rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        exact Real.rpow_le_rpow (abs_nonneg _) (hZB i ω) hr0.le
    have hs : Integrable (fun ω => Y i ω + μ i) P := (hint i).add (integrable_const _)
    have := integral_mono iZr (hs.const_mul (b ^ (r - 1))) hpt
    rw [integral_const_mul, integral_add (hint i) (integrable_const _)] at this
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at this
    change _ ≤ b ^ (r - 1) * (μ i + μ i) at this
    linarith
  have hsum := rosenthal_real P Z hZm hZi hZc b hZB r hr
  set m := ∑ i, μ i with hm_def
  have hm0 : 0 ≤ m := Finset.sum_nonneg fun i _ => hμ0 i
  have hs : (∑ i, ∫ ω, Z i ω ^ 2 ∂P) ≤ b * m := by
    rw [hm_def, Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => hsq i
  have hM : (∑ i, ∫ ω, |Z i ω| ^ r ∂P) ≤ 2 * b ^ (r - 1) * m := by
    calc _ ≤ ∑ i, b ^ (r - 1) * (2 * μ i) := Finset.sum_le_sum fun i _ => hrp i
      _ = 2 * b ^ (r - 1) * m := by
          rw [hm_def, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
  have hs0 : 0 ≤ ∑ i, ∫ ω, Z i ω ^ 2 ∂P :=
    Finset.sum_nonneg fun i _ => integral_nonneg fun ω => sq_nonneg _
  have hM0 : 0 ≤ ∑ i, ∫ ω, |Z i ω| ^ r ∂P :=
    Finset.sum_nonneg fun i _ => integral_nonneg fun ω => Real.rpow_nonneg (abs_nonneg _) _
  have hR : (∫ ω, |∑ i, Z i ω| ^ r ∂P) ^ (1 / r) ≤ 8 * (r * b + m) := by
    refine hsum.trans ?_
    refine le_trans ?_ (nonneg_numeric (by linarith) hb hm0)
    have a1 : (∑ i, ∫ ω, Z i ω ^ 2 ∂P) ^ (1 / 2 : ℝ) ≤ (b * m) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow hs0 hs (by norm_num)
    have a2 : (∑ i, ∫ ω, |Z i ω| ^ r ∂P) ^ (1 / r) ≤ (2 * b ^ (r - 1) * m) ^ (1 / r) :=
      Real.rpow_le_rpow hM0 hM (by positivity)
    have := mul_le_mul_of_nonneg_left a1 (by positivity : 0 ≤ 3 * Real.sqrt r)
    have := mul_le_mul_of_nonneg_left a2 (by positivity : 0 ≤ 3 * r)
    nlinarith
  -- Minkowski
  have hSZ : Measurable (fun ω => ∑ i, Z i ω) := measurable_sum Z hZm
  have hSZB : ∀ ω, |∑ i, Z i ω| ≤ N * b := fun ω => abs_sum_finset_le b hZB _ ω
  have hdec : (fun ω => ∑ i, Y i ω) = (fun ω => ∑ i, Z i ω) + fun _ => m := by
    funext ω
    simp only [hZ, Pi.add_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [hm_def]; ring
  have hp1 : (1 : ENNReal) ≤ ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  rw [hdec]
  refine (eLpNorm_add_le hp1).trans ?_
  rw [eLpNorm_eq_ofReal_rpow_integral P hSZ _ hSZB hr0]
  have hc : eLpNorm (fun _ : Ω => m) (ENNReal.ofReal r) P = ENNReal.ofReal m := by
    rw [eLpNorm_const _ (by simpa using hr0) (IsProbabilityMeasure.ne_zero P)]
    simp [Real.eNorm_eq_ofReal hm0]
  rw [hc, ← ENNReal.ofReal_add (Real.rpow_nonneg (integral_nonneg fun ω =>
    Real.rpow_nonneg (abs_nonneg _) _) _) hm0]
  refine ENNReal.ofReal_le_ofReal ?_
  nlinarith [hR, mul_nonneg hr0.le hb]

end Rosenthal7

/-- R10: moment bound for sums of independent bounded non-negative variables:
`‖∑ Y_i‖_r ≤ C (∑ E Y_i + r b)` for `0 ≤ Y_i ≤ b`, `r ≥ 1` (from `rosenthal_sum_moment` applied
to `Y_i - E Y_i` for `r ≥ 2`, with `E Y_i² ≤ b E Y_i`, `E|Y_i - EY_i|^r ≤ (2b)^{r-1} 2 E Y_i` and
Young's inequality; monotonicity of `L^r` norms for `1 ≤ r < 2`). Here `C = 18`; the proof uses
`rosenthal_real` (the real form of `rosenthal_sum_moment`) and Minkowski's inequality. -/
theorem nonneg_sum_moment :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : ℕ) (Y : Fin N → Ω → ℝ) (_ : ∀ i, Measurable (Y i)) (_ : iIndepFun Y P)
      (b : ℝ) (_ : ∀ i ω, 0 ≤ Y i ω) (_ : ∀ i ω, Y i ω ≤ b) (r : ℝ) (_ : 1 ≤ r),
      eLpNorm (fun ω => ∑ i, Y i ω) (ENNReal.ofReal r) P ≤
        ENNReal.ofReal C * (∑ i, ∫⁻ ω, ‖Y i ω‖ₑ ∂P + ENNReal.ofReal (r * b)) := by
  refine ⟨18, by norm_num, ?_⟩
  intro Ω _ P _ N Y hm hi b h0 hY r hr
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN; simp
  have hint : ∀ i, Integrable (Y i) P := fun i =>
    integrable_of_abs_le P (hm i) b fun ω => by rw [abs_of_nonneg (h0 i ω)]; exact hY i ω
  have hb : 0 ≤ b := by
    have := integral_mono (hint ⟨0, hN⟩) (integrable_const b) (fun ω => hY _ ω)
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at this
    exact (integral_nonneg (h0 _)).trans this
  have hl : ∀ i, ∫⁻ ω, ‖Y i ω‖ₑ ∂P = ENNReal.ofReal (∫ ω, Y i ω ∂P) := fun i => by
    have := lintegral_enorm_rpow_eq P (hm i) b (fun ω => by rw [abs_of_nonneg (h0 i ω)]; exact hY i ω)
      (p := 1) zero_le_one
    simpa [Real.rpow_one, abs_of_nonneg (h0 i _)] using this
  set m := ∑ i, ∫ ω, Y i ω ∂P with hm_def
  have hm0 : 0 ≤ m := Finset.sum_nonneg fun i _ => integral_nonneg (h0 i)
  have hsum : ∑ i, ∫⁻ ω, ‖Y i ω‖ₑ ∂P = ENNReal.ofReal m := by
    rw [hm_def, ENNReal.ofReal_sum_of_nonneg fun i _ => integral_nonneg (h0 i)]
    exact Finset.sum_congr rfl fun i _ => hl i
  have hrb : 0 ≤ r * b := mul_nonneg (by linarith) hb
  have hR : ENNReal.ofReal 18 * (∑ i, ∫⁻ ω, ‖Y i ω‖ₑ ∂P + ENNReal.ofReal (r * b)) =
      ENNReal.ofReal (18 * (m + r * b)) := by
    rw [hsum, ← ENNReal.ofReal_add hm0 hrb, ← ENNReal.ofReal_mul (by norm_num)]
  rw [hR]
  rcases le_or_gt 2 r with h2 | h2
  · refine (nonneg_sum_moment_real P Y hm hi b hb h0 hY r h2).trans
      (ENNReal.ofReal_le_ofReal ?_)
    nlinarith
  · have hp : ENNReal.ofReal r ≤ ENNReal.ofReal 2 := ENNReal.ofReal_le_ofReal h2.le
    refine (eLpNorm_le_eLpNorm_of_exponent_le hp).trans ?_
    refine (nonneg_sum_moment_real P Y hm hi b hb h0 hY 2 le_rfl).trans
      (ENNReal.ofReal_le_ofReal ?_)
    nlinarith

end CoulombCutoff
