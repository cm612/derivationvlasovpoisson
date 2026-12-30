module

public import RieszChaos.ProofsB.SoftReverse.RvsTraIndex
public import RieszChaos.ProofsB.SoftReverse.RvsTraForm
public import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped BigOperators

namespace RieszChaos.ProofsB

/-- A double sum with uniformly bounded terms is bounded by `N · N · B`. -/
lemma rvsTra_sum2_abs {N : ℕ} (g : Fin N → Fin N → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hg : ∀ i j, |g i j| ≤ B) :
    |∑ i : Fin N, ∑ j : Fin N, g i j| ≤ (N : ℝ) * N * B := by
  calc |∑ i : Fin N, ∑ j : Fin N, g i j| ≤ ∑ i : Fin N, |∑ j : Fin N, g i j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin N, ∑ j : Fin N, |g i j| :=
        Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin N, ∑ j : Fin N, B :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hg i j
    _ = (N : ℝ) * N * B := by
        simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

/-- The pair statistic is measurable. -/
lemma rvsTra_pk_meas {N : ℕ} (H : Phase → Phase → ℝ)
    (hHm : Measurable (fun p : Phase × Phase => H p.1 p.2)) :
    Measurable (fun Z : Fin N → Phase => pairKernelAverage H Z) := by
  unfold pairKernelAverage
  refine Measurable.const_mul ?_ _
  refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
  by_cases hij : i < j
  · simp only [hij, if_true]
    exact hHm.comp (f := fun Z : Fin N → Phase => (Z i, Z j))
      ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
  · simp only [hij, if_false]
    exact measurable_const

/-- The pair statistic is uniformly bounded. -/
lemma rvsTra_pk_bdd {N : ℕ} (H : Phase → Phase → ℝ) {CH : ℝ}
    (hCH : ∀ z w, |H z w| ≤ CH) :
    ∃ C : ℝ, ∀ Z : Fin N → Phase, |pairKernelAverage H Z| ≤ C := by
  refine ⟨(N : ℝ) * N * max CH 0, fun Z => ?_⟩
  unfold pairKernelAverage
  have hinv : |(N : ℝ)⁻¹| ≤ 1 := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · rw [abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))]
      exact inv_le_one_of_one_le₀ (by exact_mod_cast hN)
  have hS := rvsTra_sum2_abs (fun i j => if i < j then H (Z i) (Z j) else 0)
    (le_max_right CH 0) (fun i j => by
      by_cases hij : i < j
      · simp only [hij, if_true]
        exact (hCH _ _).trans (le_max_left _ _)
      · simp only [hij, if_false, abs_zero]
        exact le_max_right _ _)
  rw [abs_mul]
  have hN0 : (0 : ℝ) ≤ (N : ℝ) * N * max CH 0 := by positivity
  calc |(N : ℝ)⁻¹| * |∑ i : Fin N, ∑ j : Fin N, (if i < j then H (Z i) (Z j) else 0)|
      ≤ 1 * ((N : ℝ) * N * max CH 0) :=
        mul_le_mul hinv hS (abs_nonneg _) zero_le_one
    _ = (N : ℝ) * N * max CH 0 := one_mul _

/-- The quadratic-form functional `rvsForm h univ (e ∘ Z)` is measurable. -/
lemma rvsTra_rf_meas {m N : ℕ} (h : RvsV m →L[ℝ] RvsV m) {Ω : Type*} [MeasurableSpace Ω]
    (e : Ω → RvsV m) (he : Measurable e) :
    Measurable (fun Z : Fin N → Ω => rvsForm h Finset.univ (fun i => e (Z i))) :=
  (rvsFormCont2 h Finset.univ).measurable.comp (rvsTra_evec e he)

/-- The quadratic-form functional is uniformly bounded when `e` is. -/
lemma rvsTra_rf_bdd {m N : ℕ} (h : RvsV m →L[ℝ] RvsV m) {Ω : Type*} (e : Ω → RvsV m)
    {Ce : ℝ} (hCe : ∀ z, ‖e z‖ ≤ Ce) :
    ∃ C : ℝ, ∀ Z : Fin N → Ω, |rvsForm h Finset.univ (fun i => e (Z i))| ≤ C := by
  have hCe0 : 0 ≤ max Ce 0 := le_max_right _ _
  have hCe' : ∀ z, ‖e z‖ ≤ max Ce 0 := fun z => (hCe z).trans (le_max_left _ _)
  have hin : ∀ z w, |inner ℝ (e z) (h (e w))| ≤ max Ce 0 * (‖h‖ * max Ce 0) := by
    intro z w
    refine (abs_real_inner_le_norm _ _).trans ?_
    have h2 : ‖h (e w)‖ ≤ ‖h‖ * max Ce 0 :=
      (h.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hCe' w) (norm_nonneg _))
    exact mul_le_mul (hCe' z) h2 (norm_nonneg _) hCe0
  refine ⟨(1 / 2 : ℝ) * ((N : ℝ) * N * (max Ce 0 * (‖h‖ * max Ce 0))), fun Z => ?_⟩
  rw [rvsTra_form_eq]
  have hS := rvsTra_sum2_abs (N := N)
    (fun i j => if i ≠ j then inner ℝ (e (Z i)) (h (e (Z j))) else 0)
    (B := max Ce 0 * (‖h‖ * max Ce 0)) (by positivity) (fun i j => by
      by_cases hij : i ≠ j
      · rw [if_pos hij]
        exact hin _ _
      · rw [if_neg hij, abs_zero]
        positivity)
  have hinv : |(N : ℝ)⁻¹| ≤ 1 := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · rw [abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))]
      exact inv_le_one_of_one_le₀ (by exact_mod_cast hN)
  rw [abs_mul, abs_mul]
  have hhalf : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
  rw [hhalf]
  have hT : |(N : ℝ)⁻¹| * |∑ i : Fin N, ∑ j : Fin N,
      (if i ≠ j then inner ℝ (e (Z i)) (h (e (Z j))) else 0)|
      ≤ 1 * ((N : ℝ) * N * (max Ce 0 * (‖h‖ * max Ce 0))) :=
    mul_le_mul hinv hS (abs_nonneg _) zero_le_one
  rw [one_mul] at hT
  linarith [hT]

/-- The integrand `(pairKernelAverage − rvsForm)²` is integrable for bounded data. -/
lemma rvsTra_sq_int {m N : ℕ} (μ : Measure (Fin N → Phase)) [IsFiniteMeasure μ]
    (H : Phase → Phase → ℝ) (hHm : Measurable (fun p : Phase × Phase => H p.1 p.2))
    {CH : ℝ} (hCH : ∀ z w, |H z w| ≤ CH)
    (h : RvsV m →L[ℝ] RvsV m) (e : Phase → RvsV m) (he : Measurable e)
    {Ce : ℝ} (hCe : ∀ z, ‖e z‖ ≤ Ce) :
    Integrable (fun Z : Fin N → Phase =>
      (pairKernelAverage H Z - rvsForm h Finset.univ (fun i => e (Z i))) ^ 2) μ := by
  obtain ⟨C1, hC1⟩ := rvsTra_pk_bdd (N := N) H hCH
  obtain ⟨C2, hC2⟩ := rvsTra_rf_bdd (N := N) h e hCe
  have hmeas : Measurable (fun Z : Fin N → Phase =>
      (pairKernelAverage H Z - rvsForm h Finset.univ (fun i => e (Z i))) ^ 2) :=
    ((rvsTra_pk_meas H hHm).sub (rvsTra_rf_meas h e he)).pow_const 2
  refine Integrable.of_bound hmeas.aestronglyMeasurable ((C1 + C2) ^ 2)
    (ae_of_all _ fun Z => ?_)
  have hb : |pairKernelAverage H Z - rvsForm h Finset.univ (fun i => e (Z i))| ≤ C1 + C2 :=
    (abs_sub _ _).trans (add_le_add (hC1 Z) (hC2 Z))
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) hb 2

/-- Convergence to zero of finite-valued measures transfers between `ℝ≥0∞` and `toReal`. -/
lemma rvsTra_enn_of_toReal {α : Type*} {l : Filter α} (f : α → ENNReal) (hf : ∀ a, f a ≠ ⊤)
    (h : Tendsto (fun a => (f a).toReal) l (𝓝 0)) : Tendsto f l (𝓝 0) := by
  have h' : Tendsto (fun a => (f a).toReal) l (𝓝 (0 : ENNReal).toReal) := by
    simpa using h
  exact (ENNReal.tendsto_toReal_iff hf (by simp)).mp h'

/-- A shift of the centring by less than `ε/2` moves the level-`ε` event into the level-`ε/2`
event. -/
lemma rvsTra_set_sub (r y y' ε : ℝ) (hd : |y' - y| < ε / 2) (hr : ε < |r - y|) :
    ε / 2 < |r - y'| := by
  have h1 : |r - y| ≤ |r - y'| + |y' - y| := by
    have e1 : r - y = (r - y') + (y' - y) := by ring
    rw [e1]
    exact abs_add_le _ _
  linarith

end RieszChaos.ProofsB
