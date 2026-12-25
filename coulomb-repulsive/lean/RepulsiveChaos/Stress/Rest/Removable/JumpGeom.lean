module

public import RepulsiveChaos.Stress.Rest.Removable.Defs
public import RepulsiveChaos.Stress.Rest.Growing.Defs

/-! # Removable work: geometry of the jump terms (blueprint `R4`, helper lemmas). -/

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set

theorem phaseE_neg (a : Phase) : phaseEuclideanNorm (-a) = phaseEuclideanNorm a := by
  unfold phaseEuclideanNorm
  simp [norm_neg]

theorem phaseE_le_sum (z : Phase) : phaseEuclideanNorm z ≤ ‖z.1‖ + ‖z.2‖ := by
  unfold phaseEuclideanNorm
  apply Real.sqrt_le_iff.2
  refine ⟨by positivity, ?_⟩
  nlinarith [mul_nonneg (norm_nonneg z.1) (norm_nonneg z.2)]

theorem phaseE_add_le (a b : Phase) :
    phaseEuclideanNorm (a + b) ≤ phaseEuclideanNorm a + phaseEuclideanNorm b := by
  set x1 := ‖a.1‖
  set x2 := ‖a.2‖
  set y1 := ‖b.1‖
  set y2 := ‖b.2‖
  have hx1 : 0 ≤ x1 := norm_nonneg _
  have hx2 : 0 ≤ x2 := norm_nonneg _
  have hy1 : 0 ≤ y1 := norm_nonneg _
  have hy2 : 0 ≤ y2 := norm_nonneg _
  have hA : Real.sqrt (x1^2 + x2^2) ^ 2 = x1^2 + x2^2 := Real.sq_sqrt (by positivity)
  have hB : Real.sqrt (y1^2 + y2^2) ^ 2 = y1^2 + y2^2 := Real.sq_sqrt (by positivity)
  have hAB : 0 ≤ Real.sqrt (x1^2 + x2^2) * Real.sqrt (y1^2 + y2^2) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hsq : (x1*y1 + x2*y2)^2 ≤ (Real.sqrt (x1^2 + x2^2) * Real.sqrt (y1^2 + y2^2))^2 := by
    rw [mul_pow, hA, hB]
    nlinarith [sq_nonneg (x1*y2 - x2*y1)]
  have hcs : x1*y1 + x2*y2 ≤ Real.sqrt (x1^2 + x2^2) * Real.sqrt (y1^2 + y2^2) :=
    le_of_pow_le_pow_left₀ two_ne_zero hAB hsq
  have hn1 : ‖(a + b).1‖ ≤ x1 + y1 := by
    rw [Prod.fst_add]; exact norm_add_le _ _
  have hn2 : ‖(a + b).2‖ ≤ x2 + y2 := by
    rw [Prod.snd_add]; exact norm_add_le _ _
  unfold phaseEuclideanNorm
  rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg (x1^2+x2^2)) (Real.sqrt_nonneg (y1^2+y2^2)))]
  apply Real.sqrt_le_sqrt
  have e1 : ‖(a+b).1‖^2 ≤ (x1+y1)^2 := pow_le_pow_left₀ (norm_nonneg _) hn1 2
  have e2 : ‖(a+b).2‖^2 ≤ (x2+y2)^2 := pow_le_pow_left₀ (norm_nonneg _) hn2 2
  have hA' : Real.sqrt (x1^2 + x2^2) ^ 2 = x1^2 + x2^2 := hA
  nlinarith [e1, e2, hcs, hA, hB]

theorem phaseE_sub_abs_le (a b : Phase) :
    |phaseEuclideanNorm a - phaseEuclideanNorm b| ≤ phaseEuclideanNorm (a - b) := by
  have h1 : phaseEuclideanNorm a ≤ phaseEuclideanNorm (a - b) + phaseEuclideanNorm b := by
    have := phaseE_add_le (a - b) b
    rwa [sub_add_cancel] at this
  have h2 : phaseEuclideanNorm b ≤ phaseEuclideanNorm (a - b) + phaseEuclideanNorm a := by
    have := phaseE_add_le (b - a) a
    rw [sub_add_cancel, ← neg_sub a b, phaseE_neg] at this
    linarith
  rw [abs_le]
  constructor <;> linarith

theorem sqrt_one_add_sq_le_add (x y : ℝ) :
    Real.sqrt (1 + x^2) ≤ Real.sqrt (1 + y^2) + |x - y| := by
  have hy : |y| ≤ Real.sqrt (1 + y^2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 1 + y^2 by positivity)
  have hs0 := Real.sqrt_nonneg (1 + y^2)
  have h1 : y * (x - y) ≤ |y| * |x - y| := by
    rw [← abs_mul]; exact le_abs_self _
  have h2 : |y| * |x - y| ≤ Real.sqrt (1 + y^2) * |x - y| :=
    mul_le_mul_of_nonneg_right hy (abs_nonneg _)
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have hd := sq_abs (x - y)
  nlinarith [mul_le_mul_of_nonneg_right hy (abs_nonneg (x - y))]

/-- The positive bump is Lipschitz in the exponent: `β(w + Δ) ≤ e^{E(Δ)} β(w)`. -/
theorem positiveBump_add_le (w Δ : Phase) :
    positiveBump (w + Δ) ≤ Real.exp (phaseEuclideanNorm Δ) * positiveBump w := by
  unfold positiveBump
  rw [← Real.exp_add]
  apply Real.exp_le_exp.2
  have h1 := phaseE_sub_abs_le (w + Δ) w
  rw [add_sub_cancel_left] at h1
  have h2 := sqrt_one_add_sq_le_add (phaseEuclideanNorm w) (phaseEuclideanNorm (w + Δ))
  have h3 : |phaseEuclideanNorm w - phaseEuclideanNorm (w + Δ)| ≤ phaseEuclideanNorm Δ := by
    rw [abs_sub_comm]; exact h1
  linarith

/-- Free coordinates of two chord points at the same time differ by at most `23` in phase norm. -/
theorem free_diff_phaseE_le (xi xj vi vj : Pos) (T t u : ℝ) (hT : 0 < T) (ht0 : 0 ≤ t)
    (htT : t ≤ T) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hr : ‖xi - xj‖ ≤ T) (hv : ‖vi - vj‖ < 11) :
    phaseEuclideanNorm (freeCoordinate T t (chord u xi xj, chord u vi vj) -
      freeCoordinate T t (xi, vi)) ≤ 23 := by
  have hfst : (freeCoordinate T t (chord u xi xj, chord u vi vj) -
      freeCoordinate T t (xi, vi)).1 =
      T⁻¹ • ((1 - u) • (xj - xi) - (t * (1 - u)) • (vj - vi)) := by
    simp only [freeCoordinate, chord, Prod.fst_sub]
    module
  have hsnd : (freeCoordinate T t (chord u xi xj, chord u vi vj) -
      freeCoordinate T t (xi, vi)).2 = (1 - u) • (vj - vi) := by
    simp only [freeCoordinate, chord, Prod.snd_sub]
    module
  have hu' : 0 ≤ 1 - u := by linarith
  have hn1 : ‖(1 - u) • (xj - xi)‖ ≤ T := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hu', norm_sub_rev]
    nlinarith [norm_nonneg (xi - xj)]
  have hn2 : ‖(t * (1 - u)) • (vj - vi)‖ ≤ T * 11 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ht0 hu'), norm_sub_rev]
    have ht : t * (1 - u) ≤ T := by nlinarith
    have hv' : ‖vi - vj‖ ≤ 11 := hv.le
    exact mul_le_mul ht hv' (norm_nonneg _) hT.le
  have hdot1 : ‖(1 - u) • (xj - xi) - (t * (1 - u)) • (vj - vi)‖ ≤ T + T * 11 :=
    (norm_sub_le _ _).trans (add_le_add hn1 hn2)
  have hD1 : ‖(freeCoordinate T t (chord u xi xj, chord u vi vj) -
      freeCoordinate T t (xi, vi)).1‖ ≤ 12 := by
    rw [hfst, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 hT.le)]
    have h := mul_le_mul_of_nonneg_left hdot1 (inv_nonneg.2 hT.le)
    have e : T⁻¹ * (T + T * 11) = 12 := by field_simp; ring
    linarith
  have hD2 : ‖(freeCoordinate T t (chord u xi xj, chord u vi vj) -
      freeCoordinate T t (xi, vi)).2‖ ≤ 11 := by
    rw [hsnd, norm_smul, Real.norm_eq_abs, abs_of_nonneg hu']
    have hv' : ‖vj - vi‖ ≤ 11 := by rw [norm_sub_rev]; exact hv.le
    nlinarith [norm_nonneg (vj - vi)]
  have := phaseE_le_sum (freeCoordinate T t (chord u xi xj, chord u vi vj) -
      freeCoordinate T t (xi, vi))
  linarith

end RepulsiveChaos
