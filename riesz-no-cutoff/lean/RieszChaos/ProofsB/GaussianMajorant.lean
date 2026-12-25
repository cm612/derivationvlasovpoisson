module

public import RieszChaos.ProofsB.GaussianCovariance
public import RieszChaos.ProofsB.ProductReplacementV3
public import RieszChaos.ProofsB.QuadraticTaylorV3
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Smooth majorants for the quadratic loss bound

A fixed smooth cutoff `ψ` which is `0` below `1/4`, `1` above `1/3`, and has
bounded second and third derivatives.  Composing `ψ` with `P/S` (or `1-P/S`)
gives the smooth majorants of TeX 2393–2412 whose quadratic Taylor bounds are
supplied by `QuadraticTaylor.quadratic_taylor_bound`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Matrix
open scoped Topology InnerProductSpace RealInnerProductSpace ENNReal BigOperators

namespace RieszChaos

open PathLossMixture

noncomputable section

/-- Bounded iterated derivatives of `Real.smoothTransition`. -/
lemma smoothTransition_iteratedDeriv_bound (k : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, |iteratedDeriv k Real.smoothTransition x| ≤ K := by
  have hcont : Continuous (iteratedDeriv k Real.smoothTransition) :=
    Real.smoothTransition.contDiff.continuous_iteratedDeriv' k
  obtain ⟨C, hC⟩ := (isCompact_Icc).exists_bound_of_continuousOn
    (hcont.continuousOn (s := Set.Icc (0 : ℝ) 1))
  refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx0 : x < 0
  · have hev : Real.smoothTransition =ᶠ[𝓝 x] fun _ : ℝ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hx0] with y hy
      exact Real.smoothTransition.zero_of_nonpos hy.le
    have h := Filter.EventuallyEq.iteratedDeriv_eq k hev
    rw [h]
    simpa using le_max_right C 0
  · by_cases hx1 : 1 < x
    · have hev : Real.smoothTransition =ᶠ[𝓝 x] fun _ : ℝ => (1 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hx1] with y hy
        exact Real.smoothTransition.one_of_one_le hy.le
      have h := Filter.EventuallyEq.iteratedDeriv_eq k hev
      by_cases hk : k = 0
      · subst hk
        rw [h, iteratedDeriv_zero]
        have hb := hC 1 (by norm_num : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1)
        simp only [iteratedDeriv_zero, Real.smoothTransition.one, abs_one] at hb
        exact le_trans hb (le_max_left C 0)
      · have h0 : iteratedDeriv k (fun _ : ℝ => (1 : ℝ)) x = 0 := by
          rw [iteratedDeriv_const, if_neg hk]
        rw [h, h0]
        simp
    · have hxI : x ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_not_gt hx0, le_of_not_gt hx1⟩
      have hb := hC x hxI
      rw [Real.norm_eq_abs] at hb
      exact hb.trans (le_max_left _ _)

/-- The fixed smooth cutoff `ψ(u) = smoothTransition (12 u - 3)`. -/
def gaussCutoff (u : ℝ) : ℝ := Real.smoothTransition (12 * u - 3)

lemma gaussCutoff_contDiff : ContDiff ℝ 3 gaussCutoff := by
  unfold gaussCutoff
  exact (Real.smoothTransition.contDiff (n := (3 : ℕ∞))).comp (by fun_prop)

lemma gaussCutoff_nonneg (u : ℝ) : 0 ≤ gaussCutoff u :=
  Real.smoothTransition.nonneg _

lemma gaussCutoff_le_one (u : ℝ) : gaussCutoff u ≤ 1 :=
  Real.smoothTransition.le_one _

lemma gaussCutoff_eq_zero {u : ℝ} (hu : u ≤ 1 / 4) : gaussCutoff u = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  linarith

lemma gaussCutoff_eq_one {u : ℝ} (hu : 1 / 3 ≤ u) : gaussCutoff u = 1 := by
  apply Real.smoothTransition.one_of_one_le
  linarith

lemma gaussCutoff_iteratedDeriv_eq (k : ℕ) (x : ℝ) :
    iteratedDeriv k gaussCutoff x =
      12 ^ k * iteratedDeriv k Real.smoothTransition (12 * x - 3) := by
  let g : ℝ → ℝ := fun y => Real.smoothTransition (y - 3)
  have hg : ContDiff ℝ (k : ℕ∞) g := by
    have h : ContDiff ℝ (k : ℕ∞) Real.smoothTransition :=
      Real.smoothTransition.contDiff (n := (k : ℕ∞))
    exact h.comp (by fun_prop)
  have hcomp : gaussCutoff = fun x => g (12 * x) := rfl
  rw [hcomp]
  have h1 := iteratedDeriv_comp_const_mul hg 12 (n := k)
  have h2 := iteratedDeriv_comp_sub_const (n := k) (f := Real.smoothTransition) (s := 3)
  rw [h1]
  dsimp only
  rw [show iteratedDeriv k g (12 * x) =
      iteratedDeriv k Real.smoothTransition (12 * x - 3) from congrFun h2 (12 * x)]

/-- Second and third derivative bounds of `gaussCutoff`. -/
lemma gaussCutoff_deriv_bounds :
    ∃ K2 K3 : ℝ, 0 ≤ K2 ∧ 0 ≤ K3 ∧
      (∀ x : ℝ, |iteratedDeriv 2 gaussCutoff x| ≤ K2) ∧
      (∀ x : ℝ, |iteratedDeriv 3 gaussCutoff x| ≤ K3) := by
  obtain ⟨Ks2, hKs2nn, hKs2⟩ := smoothTransition_iteratedDeriv_bound 2
  obtain ⟨Ks3, hKs3nn, hKs3⟩ := smoothTransition_iteratedDeriv_bound 3
  refine ⟨12 ^ 2 * Ks2, 12 ^ 3 * Ks3, by positivity, by positivity, ?_, ?_⟩
  · intro x
    rw [gaussCutoff_iteratedDeriv_eq 2 x, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hKs2 _) (by positivity)
  · intro x
    rw [gaussCutoff_iteratedDeriv_eq 3 x, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hKs3 _) (by positivity)

/-- Explicit third-order Taylor bound for the smooth majorant
`x ↦ ψ ((P(x) - c) / δ)`, in the form consumed by the cubic replacement
engine. -/
lemma majorant_taylor_bound
    {l : ℕ} {B : Matrix (Fin l) (Fin l) ℝ} (hB : B.IsHermitian)
    {c δ CB K2 K3 s : ℝ} (hδ : 0 < δ) (hCB : 0 ≤ CB)
    (hBop : ∀ x : Euc l,
      ‖Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) B x‖ ≤ CB * ‖x‖)
    (hK2 : ∀ x : ℝ, |iteratedDeriv 2 gaussCutoff x| ≤ K2)
    (hK3 : ∀ x : ℝ, |iteratedDeriv 3 gaussCutoff x| ≤ K3) :
    ∀ A z : Euc l,
      |gaussCutoff (quadU B c δ (A + s • z)) - gaussCutoff (quadU B c δ A)
          - s * quadEll B gaussCutoff c δ A z
          - s ^ 2 * quadQ B gaussCutoff c δ A z| ≤
        (8 * K3 * CB ^ 3 / δ ^ 3) * (‖A‖ + ‖s • z‖) ^ 3 * ‖s • z‖ ^ 3 +
          (12 * K2 * CB ^ 2 / δ ^ 2) * (‖A‖ + ‖s • z‖) * ‖s • z‖ ^ 3 :=
  fun A z =>
    quadratic_taylor_bound hB gaussCutoff_contDiff hδ hCB hBop hK2 hK3 A z

/-- Continuity of the majorant. -/
lemma majorant_continuous {l : ℕ} (B : Matrix (Fin l) (Fin l) ℝ) (c δ : ℝ) :
    Continuous (fun x : Euc l => gaussCutoff (quadU B c δ x)) := by
  unfold quadU matQuad gaussCutoff
  fun_prop

lemma majorant_abs_le_one {l : ℕ} (B : Matrix (Fin l) (Fin l) ℝ) (c δ : ℝ)
    (x : Euc l) :
    |gaussCutoff (quadU B c δ x)| ≤ 1 := by
  rw [abs_of_nonneg (gaussCutoff_nonneg _)]
  exact gaussCutoff_le_one _

end

end RieszChaos
