module
public import RepulsiveChaos.Long.Affine.Defs
public import RepulsiveChaos.Infra.Convex.Widths
public import RepulsiveChaos.Long.Affine.GapGroup
public import RepulsiveChaos.Fast.Metric.TrimAffine
public import RepulsiveChaos.Long.Affine.Lower

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set Filter Topology
open scoped ENNReal
open Classical
open Finset

/-- (AB3) subadditivity of `x ↦ x^{2/3}`. -/
theorem sum_rpow_two_thirds_le {ι : Type*} (S : Finset ι) (x : ι → ℝ) (hx : ∀ i ∈ S, 0 ≤ x i) :
    (∑ i ∈ S, x i) ^ (2 / 3 : ℝ) ≤ ∑ i ∈ S, x i ^ (2 / 3 : ℝ) :=
  Real.rpow_sum_le_sum_rpow S hx (by norm_num) (by norm_num)

/-- (WP3) incidence count: each label's incidence count is at most `M`. -/
theorem incidence_sum_le {n : ℕ} {ι : Type*} (Q : Finset ι) (labels : Finset (Fin n)) (anc comp : ι → Fin n)
    (hanc : ∀ q ∈ Q, anc q ∈ labels) (hcomp : ∀ q ∈ Q, comp q ∈ labels) (hne : ∀ q ∈ Q, anc q ≠ comp q)
    (f : Fin n → ℝ) (hf : ∀ i, 0 ≤ f i) (M : ℝ)
    (hM : ∀ i ∈ labels, ((Q.filter (fun q => anc q = i ∨ comp q = i)).card : ℝ) ≤ M) :
    ∑ q ∈ Q, (f (anc q) + f (comp q)) ≤ M * ∑ i ∈ labels, f i := by
  have hsplit : ∑ q ∈ Q, (f (anc q) + f (comp q)) =
      ∑ i ∈ labels, f i * ((Q.filter (fun q => anc q = i ∨ comp q = i)).card : ℝ) := by
    have h1 : ∀ i ∈ labels, f i * ((Q.filter (fun q => anc q = i ∨ comp q = i)).card : ℝ) =
        ∑ q ∈ Q, (if anc q = i ∨ comp q = i then f i else 0) := by
      intro i _
      rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun q _ => ?_)
      split_ifs <;> simp
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun q hq => ?_)
    have hpt : ∑ i ∈ labels, (if anc q = i ∨ comp q = i then f i else 0) =
        ∑ i ∈ labels, ((if anc q = i then f i else 0) + (if comp q = i then f i else 0)) := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      by_cases ha : anc q = i
      · have hc : comp q ≠ i := fun h => hne q hq (ha.trans h.symm)
        simp [ha, hc]
      · by_cases hc : comp q = i
        · simp [ha, hc]
        · simp [ha, hc]
    rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq labels (anc q) (fun i => f i),
      Finset.sum_ite_eq labels (comp q) (fun i => f i), if_pos (hanc q hq), if_pos (hcomp q hq)]
  rw [hsplit, Finset.mul_sum]
  refine Finset.sum_le_sum (fun i hi => ?_)
  calc f i * ((Q.filter (fun q => anc q = i ∨ comp q = i)).card : ℝ)
      ≤ f i * M := mul_le_mul_of_nonneg_left (hM i hi) (hf i)
    _ = M * f i := mul_comm _ _

/-- (WP7) Algebra of the cube: from `K D_q ≤ Λ (A/m) W⁻_q W⁺_q`, `∑(W⁻+W⁺) ≤ Λ U m A` and `ell U² m ≤ Λ`, the cube root of `ell K (∑ D)²` is at most `4Λ³ A`. -/
theorem cube_root_combination (Λ ell U m A K : ℝ) (hΛ : 1 ≤ Λ) (hell : 0 < ell) (hU : 0 < U) (hm : 1 ≤ m)
    (hA : 0 ≤ A) (hK : 0 ≤ K) {ι : Type*} (Q : Finset ι) (D Wm Wp : ι → ℝ) (hD0 : ∀ q ∈ Q, 0 ≤ D q)
    (hD1 : ∀ q ∈ Q, D q ≤ 1) (hW : ∀ q ∈ Q, 0 ≤ Wm q ∧ 0 ≤ Wp q)
    (hq : ∀ q ∈ Q, K * D q ≤ Λ * (A / m) * (Wm q * Wp q))
    (hsum : ∑ q ∈ Q, (Wm q + Wp q) ≤ Λ * U * m * A) (hcount : ell * U ^ 2 * m ≤ Λ) :
    (ell * K * (∑ q ∈ Q, D q) ^ 2) ^ (1 / 3 : ℝ) ≤ (4 * Λ ^ 3) * A := by
  have hΛ0 : 0 ≤ Λ := by linarith
  have hm0 : 0 < m := by linarith
  have hRHS : 0 ≤ (4 * Λ ^ 3) * A := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hΛ0 3)) hA
  rcases hK.eq_or_lt with hK0 | hKpos
  · rw [← hK0, mul_zero, zero_mul, Real.zero_rpow (by norm_num)]
    exact hRHS
  have hc0 : 0 ≤ Λ * (A / m) := mul_nonneg hΛ0 (div_nonneg hA hm0.le)
  have hu2 : Real.sqrt ((Λ * (A / m)) / K) ^ 2 = (Λ * (A / m)) / K :=
    Real.sq_sqrt (div_nonneg hc0 hKpos.le)
  have hu0 : 0 ≤ Real.sqrt ((Λ * (A / m)) / K) := Real.sqrt_nonneg _
  have hDt : ∀ q ∈ Q, D q ≤ Real.sqrt ((Λ * (A / m)) / K) * ((Wm q + Wp q) / 2) := by
    intro q hq'
    obtain ⟨hw1, hw2⟩ := hW q hq'
    have ht0 : 0 ≤ (Wm q + Wp q) / 2 := by linarith
    have hAM : Wm q * Wp q ≤ ((Wm q + Wp q) / 2) ^ 2 := by nlinarith [sq_nonneg (Wm q - Wp q)]
    have h1 : K * D q ≤ (Λ * (A / m)) * ((Wm q + Wp q) / 2) ^ 2 :=
      le_trans (hq q hq') (mul_le_mul_of_nonneg_left hAM hc0)
    have h2 : D q ≤ Real.sqrt ((Λ * (A / m)) / K) ^ 2 * ((Wm q + Wp q) / 2) ^ 2 := by
      rw [hu2, div_mul_eq_mul_div, le_div_iff₀ hKpos]
      nlinarith [h1]
    by_cases hut : Real.sqrt ((Λ * (A / m)) / K) * ((Wm q + Wp q) / 2) ≤ 1
    · have hp := mul_nonneg hu0 ht0
      nlinarith [h2, hut, hp]
    · push_neg at hut
      linarith [hD1 q hq']
  have hS : ∑ q ∈ Q, D q ≤ Real.sqrt ((Λ * (A / m)) / K) * ((Λ * U * m * A) / 2) := by
    calc ∑ q ∈ Q, D q ≤ ∑ q ∈ Q, Real.sqrt ((Λ * (A / m)) / K) * ((Wm q + Wp q) / 2) :=
          Finset.sum_le_sum hDt
      _ = Real.sqrt ((Λ * (A / m)) / K) * ((∑ q ∈ Q, (Wm q + Wp q)) / 2) := by
          rw [Finset.sum_div, Finset.mul_sum]
      _ ≤ Real.sqrt ((Λ * (A / m)) / K) * ((Λ * U * m * A) / 2) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsum (by norm_num)) hu0
  have hS0 : 0 ≤ ∑ q ∈ Q, D q := Finset.sum_nonneg (fun q hq' => hD0 q hq')
  have hS2 : (∑ q ∈ Q, D q) ^ 2 ≤ (Real.sqrt ((Λ * (A / m)) / K) * ((Λ * U * m * A) / 2)) ^ 2 :=
    pow_le_pow_left₀ hS0 hS 2
  have hX : ell * K * (∑ q ∈ Q, D q) ^ 2 ≤
      ell * K * (Real.sqrt ((Λ * (A / m)) / K) * ((Λ * U * m * A) / 2)) ^ 2 :=
    mul_le_mul_of_nonneg_left hS2 (mul_nonneg hell.le hK)
  have hKu : K * Real.sqrt ((Λ * (A / m)) / K) ^ 2 = Λ * (A / m) := by
    rw [hu2]; field_simp
  have hX2 : ell * K * (Real.sqrt ((Λ * (A / m)) / K) * ((Λ * U * m * A) / 2)) ^ 2 =
      ell * (Λ * (A / m)) * (Λ * U * m * A) ^ 2 / 4 := by
    rw [show ell * K * (Real.sqrt ((Λ * (A / m)) / K) * ((Λ * U * m * A) / 2)) ^ 2 =
      ell * (K * Real.sqrt ((Λ * (A / m)) / K) ^ 2) * (Λ * U * m * A) ^ 2 / 4 by ring, hKu]
  have hfin : ell * (Λ * (A / m)) * (Λ * U * m * A) ^ 2 / 4 ≤ Λ ^ 4 * A ^ 3 / 4 := by
    have e : ell * (Λ * (A / m)) * (Λ * U * m * A) ^ 2 / 4 =
        (ell * U ^ 2 * m) * (Λ ^ 3 * A ^ 3) / 4 := by
      field_simp
    rw [e]
    have h3 : (ell * U ^ 2 * m) * (Λ ^ 3 * A ^ 3) ≤ Λ * (Λ ^ 3 * A ^ 3) :=
      mul_le_mul_of_nonneg_right hcount (mul_nonneg (pow_nonneg hΛ0 3) (pow_nonneg hA 3))
    have h4 : Λ * (Λ ^ 3 * A ^ 3) = Λ ^ 4 * A ^ 3 := by ring
    have h5 := le_of_le_of_eq h3 h4
    exact div_le_div_of_nonneg_right h5 (by norm_num)
  have hX3 : ell * K * (∑ q ∈ Q, D q) ^ 2 ≤ Λ ^ 4 * A ^ 3 / 4 := by
    linarith [hX, hX2, hfin]
  have hpos : 0 ≤ ell * K * (∑ q ∈ Q, D q) ^ 2 := mul_nonneg (mul_nonneg hell.le hK) (sq_nonneg _)
  have hZ0 : 0 ≤ 4 * Λ ^ 3 * A := by linarith [hRHS]
  have hΛ4 : Λ ^ 4 ≤ Λ ^ 9 := pow_le_pow_right₀ hΛ (by norm_num)
  have hZ3 : Λ ^ 4 * A ^ 3 / 4 ≤ (4 * Λ ^ 3 * A) ^ 3 := by
    nlinarith [mul_le_mul_of_nonneg_right hΛ4 (pow_nonneg hA 3)]
  have hcube : ((4 * Λ ^ 3 * A) ^ 3) ^ (1 / 3 : ℝ) = 4 * Λ ^ 3 * A := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hZ0]
    norm_num
  calc (ell * K * (∑ q ∈ Q, D q) ^ 2) ^ (1 / 3 : ℝ)
      ≤ (Λ ^ 4 * A ^ 3 / 4) ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow hpos hX3 (by norm_num)
    _ ≤ (((4 * Λ ^ 3 * A) ^ 3)) ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow (div_nonneg (mul_nonneg (pow_nonneg hΛ0 4) (pow_nonneg hA 3)) (by norm_num)) hZ3
          (by norm_num)
    _ = 4 * Λ ^ 3 * A := hcube
    _ = (4 * Λ ^ 3) * A := by ring

theorem stv_c0_w (t : ℝ) (x : Space 2) : spaceTimeVector t x 0 = t := by
  rw [finiteDim_spaceTime_apply]; rfl

theorem stv_c1_w (t : ℝ) (x : Space 2) : spaceTimeVector t x 1 = x 0 := by
  rw [finiteDim_spaceTime_apply]; rfl

theorem stv_c2_w (t : ℝ) (x : Space 2) : spaceTimeVector t x 2 = x 1 := by
  rw [finiteDim_spaceTime_apply]; rfl

theorem det_rows_gen (P : CoordinateProj 2) (τ : ℝ) (x : Space 2) (v w : Pos) :
    |Matrix.det (fun i j : Fin 3 => (![spaceTimeVector τ x, spaceTimeVector 0 (projection P v),
      spaceTimeVector 0 (projection P w)] i) j)| = |τ| * planeCross P v w := by
  have hlag : ‖projection P v‖^2 * ‖projection P w‖^2 - (inner ℝ (projection P v) (projection P w))^2
      = ((projection P v) 0 * (projection P w) 1 - (projection P v) 1 * (projection P w) 0)^2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp [PiLp.inner_apply, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    ring
  have hpc : planeCross P v w =
      |(projection P v) 0 * (projection P w) 1 - (projection P v) 1 * (projection P w) 0| := by
    unfold planeCross
    rw [hlag, Real.sqrt_sq_eq_abs]
  have hdet : Matrix.det (Matrix.of fun i j : Fin 3 => (![spaceTimeVector τ x,
      spaceTimeVector 0 (projection P v), spaceTimeVector 0 (projection P w)] i) j) =
      τ * ((projection P v) 0 * (projection P w) 1 - (projection P v) 1 * (projection P w) 0) := by
    rw [Matrix.det_fin_three]
    simp [Matrix.of_apply, stv_c0_w, stv_c1_w, stv_c2_w]
    ring
  rw [hpc]
  exact (congrArg abs hdet).trans (abs_mul _ _)

theorem width_nonneg_of_compact {d : ℕ} (K : Set (Space d)) (hK : IsCompact K) (hK' : K.Nonempty)
    (y : Space d) : 0 ≤ width K y := by
  obtain ⟨x, hx⟩ := hK'
  unfold width
  have hc : IsCompact ((fun p : Space d × Space d => inner ℝ (p.1 - p.2) y) '' (K ×ˢ K)) :=
    (hK.prod hK).image (by fun_prop)
  have hbdd : BddAbove {r | ∃ ξ ∈ K, ∃ ζ ∈ K, r = inner ℝ (ξ - ζ) y} := by
    obtain ⟨M, hM⟩ := hc.bddAbove
    refine ⟨M, ?_⟩
    rintro r ⟨ξ, hξ, ζ, hζ, rfl⟩
    exact hM ⟨(ξ, ζ), ⟨hξ, hζ⟩, rfl⟩
  have h0 : (0:ℝ) ∈ {r | ∃ ξ ∈ K, ∃ ζ ∈ K, r = inner ℝ (ξ - ζ) y} :=
    ⟨x, hx, x, hx, by simp⟩
  exact le_csSup hbdd h0

/-- (WP6) Volume times plane angle of one centre: from `determinant_widths` (X5) for `K = slopes` compact nonempty, `WP5` with `τ = U/4`,
the time-row width bound `B0`, and integration of the product of two widths (pointwise bound, then `integral_mono`). -/
theorem plane_angle_volume (P : CoordinateProj 2) (K : Set (Space 3)) (hK : IsCompact K) (hK' : K.Nonempty)
    (y0 : Space 3) (τ B0 : ℝ) (hτ : 0 < τ) (hy0 : ∃ x : Space 2, y0 = spaceTimeVector τ x) (hB0 : width K y0 ≤ B0)
    (μin μout : Measure Pos) [IsProbabilityMeasure μin] [IsProbabilityMeasure μout]
    (hin : ∀ᵐ v ∂μin, ‖v‖ = 1) (hout : ∀ᵐ v ∂μout, ‖v‖ = 1)
    (hmin : Integrable (fun v => width K (spaceTimeVector 0 (projection P v))) μin)
    (hmout : Integrable (fun v => width K (spaceTimeVector 0 (projection P v))) μout) :
    τ * (volume K).toReal * (∫ v, ∫ w, planeCross P v w ∂μout ∂μin) ≤
      B0 * incidentWidth P K μin * incidentWidth P K μout := by
  obtain ⟨x0, rfl⟩ := hy0
  have hvfin : volume K ≠ ⊤ := hK.measure_lt_top.ne
  have hvV : volume K = ENNReal.ofReal (volume K).toReal := (ENNReal.ofReal_toReal hvfin).symm
  have hV0 : 0 ≤ (volume K).toReal := ENNReal.toReal_nonneg
  have hg0 : ∀ v : Pos, 0 ≤ width K (spaceTimeVector 0 (projection P v)) :=
    fun v => width_nonneg_of_compact K hK hK' _
  have hB00 : 0 ≤ B0 := le_trans (width_nonneg_of_compact K hK hK' _) hB0
  have hWout0 : 0 ≤ ∫ w, width K (spaceTimeVector 0 (projection P w)) ∂μout :=
    integral_nonneg hg0
  have hpt : ∀ v w : Pos, τ * (volume K).toReal * planeCross P v w ≤
      B0 * width K (spaceTimeVector 0 (projection P v)) * width K (spaceTimeVector 0 (projection P w)) := by
    intro v w
    have hpc0 : 0 ≤ planeCross P v w := by
      unfold planeCross; exact Real.sqrt_nonneg _
    have hdw := ConvexProof.determinant_widths K hK hK' ![spaceTimeVector τ x0,
      spaceTimeVector 0 (projection P v), spaceTimeVector 0 (projection P w)]
    rw [det_rows_gen P τ x0 v w, abs_of_pos hτ] at hdw
    have hτpc0 : 0 ≤ τ * planeCross P v w := mul_nonneg hτ.le hpc0
    rw [Fin.prod_univ_three] at hdw
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] at hdw
    have hrhs0 : 0 ≤ width K (spaceTimeVector τ x0) * width K (spaceTimeVector 0 (projection P v)) *
        width K (spaceTimeVector 0 (projection P w)) :=
      mul_nonneg (mul_nonneg (width_nonneg_of_compact K hK hK' _) (hg0 v)) (hg0 w)
    rw [hvV, ← ENNReal.ofReal_mul hτpc0] at hdw
    have hreal := (ENNReal.ofReal_le_ofReal_iff hrhs0).1 hdw
    calc τ * (volume K).toReal * planeCross P v w = τ * planeCross P v w * (volume K).toReal := by ring
      _ ≤ width K (spaceTimeVector τ x0) * width K (spaceTimeVector 0 (projection P v)) *
            width K (spaceTimeVector 0 (projection P w)) := hreal
      _ ≤ B0 * width K (spaceTimeVector 0 (projection P v)) * width K (spaceTimeVector 0 (projection P w)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB0 (hg0 v)) (hg0 w)
  have key : ∀ v : Pos, ∫ w, τ * (volume K).toReal * planeCross P v w ∂μout ≤
      B0 * width K (spaceTimeVector 0 (projection P v)) * ∫ w, width K (spaceTimeVector 0 (projection P w)) ∂μout := by
    intro v
    by_cases hI : Integrable (fun w => τ * (volume K).toReal * planeCross P v w) μout
    · calc ∫ w, τ * (volume K).toReal * planeCross P v w ∂μout
          ≤ ∫ w, B0 * width K (spaceTimeVector 0 (projection P v)) * width K (spaceTimeVector 0 (projection P w)) ∂μout :=
            integral_mono hI (hmout.const_mul _) (fun w => hpt v w)
        _ = B0 * width K (spaceTimeVector 0 (projection P v)) *
            ∫ w, width K (spaceTimeVector 0 (projection P w)) ∂μout := integral_const_mul _ _
    · rw [integral_undef hI]
      exact mul_nonneg (mul_nonneg hB00 (hg0 v)) hWout0
  have hF : ∫ v, ∫ w, τ * (volume K).toReal * planeCross P v w ∂μout ∂μin ≤
      ∫ v, B0 * width K (spaceTimeVector 0 (projection P v)) *
        ∫ w, width K (spaceTimeVector 0 (projection P w)) ∂μout ∂μin := by
    by_cases hI : Integrable (fun v => ∫ w, τ * (volume K).toReal * planeCross P v w ∂μout) μin
    · exact integral_mono hI ((hmin.const_mul B0).mul_const _) key
    · rw [integral_undef hI]
      exact integral_nonneg (fun v => mul_nonneg (mul_nonneg hB00 (hg0 v)) hWout0)
  have hL : ∫ v, ∫ w, τ * (volume K).toReal * planeCross P v w ∂μout ∂μin =
      τ * (volume K).toReal * ∫ v, ∫ w, planeCross P v w ∂μout ∂μin := by
    simp only [integral_const_mul]
  have hR : ∫ v, B0 * width K (spaceTimeVector 0 (projection P v)) *
      ∫ w, width K (spaceTimeVector 0 (projection P w)) ∂μout ∂μin =
      B0 * incidentWidth P K μin * incidentWidth P K μout := by
    unfold incidentWidth
    rw [integral_mul_const, integral_const_mul]
  rw [← hL, ← hR]
  exact hF

/-- (WP5) Determinant of the three rows (time row with time coordinate `τ`, two purely spatial rows): `|det| = |τ| · planeCross P v w`
(`spaceTimeVector`, expansion along the first coordinate; Lagrange identity `‖a‖²‖b‖² - ⟨a,b⟩² = (a₁b₂ - a₂b₁)²` for `Space 2`). -/
theorem det_time_row (P : CoordinateProj 2) (τ : ℝ) (x v w : Pos) :
    |Matrix.det (fun i j : Fin 3 => (![spaceTimeVector τ (projection P x), spaceTimeVector 0 (projection P v),
      spaceTimeVector 0 (projection P w)] i) j)| = |τ| * planeCross P v w :=
  det_rows_gen P τ (projection P x) v w

/-- (AB1, norm part) The assigned frame has `‖frameVec b‖ ≤ N^{D+2}`: the floor moves each coordinate by at most one and `‖V‖ ≤ N^D`
(`trim_scaledV_norm`), with the anchor time in the base interval (`group_base_bounds`). -/
theorem assigned_frame_norm (D Delta sigma B : ℝ) (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma)
    (hσ' : sigma < 1/2) (hB : 0 ≤ B) :
    ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n), fixedStressParams p D Delta sigma B →
    N₀ ≤ p.N → ∀ full : FullStress p a, ∀ (P : CoordinateProj 2) H s rho, LongData p a full H s rho →
    ∀ fam : CentreFamily n, fam.Valid p a H s rho → ∀ K ∈ groupKeys p a H s fam,
    ‖frameVec (assignedFrame p a H s fam K)‖ ≤ (p.N:ℝ)^(p.D+2) := by
  refine ⟨2, fun {n} p a hfix hN full P H s rho hL fam hfam K hK => ?_⟩
  have hsd : StressData p a := hL.1
  have hH : speedScale p H := hL.2.2.1
  have hs : s ∈ Icc 0 p.T := hL.2.2.2.1
  have hH0 : 0 < H := speedScale_pos hH
  have hN2 : (2:ℝ) ≤ p.N := by exact_mod_cast hN
  have hDp : p.D = D := hfix.1
  have hU0 : 0 < heightUnit K.scale := by unfold heightUnit; positivity
  obtain ⟨-, hlo, hhi, -, -, hsubB⟩ := group_base_bounds p a hsd H s rho hH hs fam hfam K hK
  have hMD : 1 ≤ (p.N:ℝ)^(p.D) := Real.one_le_rpow (by linarith) (by rw [hDp]; exact hD.le)
  have hpow : (p.N:ℝ)^(p.D+2) = (p.N:ℝ)^(p.D) * (p.N:ℝ)^2 := by
    rw [Real.rpow_add (by linarith), Real.rpow_two]
  rw [hpow]
  unfold assignedFrame
  split_ifs with hne
  · dsimp only
    set t := longCellMid (heightUnit K.scale) K.cell with ht
    have htI : t ∈ Icc 0 (H * s) := hsubB ⟨by linarith, by linarith⟩
    have hHs : H * s ≤ H * p.T := mul_le_mul_of_nonneg_left hs.2 hH0.le
    have htT : t / H ∈ Icc 0 p.T := by
      refine ⟨div_nonneg htI.1 hH0.le, ?_⟩
      rw [div_le_iff₀ hH0]
      linarith [htI.2, hHs, mul_comm H p.T]
    set i := (fam.centre ((groupCentres p a H s fam K).min' hne)).anchor with hi
    have hV : ‖scaledV a H t i‖ ≤ (p.N:ℝ)^p.D := trim_scaledV_norm p a hsd H t hH htT i
    set b : Fin 3 → ℤ := fun j => Int.floor ((scaledV a H t i) j + 1/2) with hb
    have hcoord : ∀ j : Fin 3, |((b j : ℤ) : ℝ)| ≤ (p.N:ℝ)^(p.D) + 1 := by
      intro j
      have hxj : |(scaledV a H t i) j| ≤ (p.N:ℝ)^(p.D) :=
        le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (scaledV a H t i) j) hV
      have h1 : ((b j : ℤ) : ℝ) ≤ (scaledV a H t i) j + 1/2 := Int.floor_le _
      have h2 : (scaledV a H t i) j + 1/2 < ((b j : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
      rw [abs_le]
      constructor <;> linarith [abs_le.1 hxj]
    have hnorm : ‖frameVec b‖ ≤ 2 * ((p.N:ℝ)^(p.D) + 1) := by
      rw [EuclideanSpace.norm_eq]
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, ?_⟩
      simp only [Fin.sum_univ_three, frameVec, PiLp.toLp_apply, Real.norm_eq_abs, sq_abs]
      have c0 := hcoord 0
      have c1 := hcoord 1
      have c2 := hcoord 2
      have hA : 0 ≤ (p.N:ℝ)^(p.D) + 1 := by positivity
      nlinarith [sq_abs ((b 0 : ℤ) : ℝ), sq_abs ((b 1 : ℤ) : ℝ), sq_abs ((b 2 : ℤ) : ℝ),
        abs_nonneg ((b 0 : ℤ) : ℝ), abs_nonneg ((b 1 : ℤ) : ℝ), abs_nonneg ((b 2 : ℤ) : ℝ)]
    have hsq : (4:ℝ) ≤ (p.N:ℝ)^2 := by nlinarith
    have h4 : 4 * (p.N:ℝ)^(p.D) ≤ (p.N:ℝ)^(p.D) * (p.N:ℝ)^2 := by
      nlinarith [hMD]
    have hfin : 2 * ((p.N:ℝ)^(p.D) + 1) ≤ (p.N:ℝ)^(p.D) * (p.N:ℝ)^2 := by
      linarith [hMD, h4]
    exact le_trans hnorm hfin
  · have h0 : ‖frameVec (0 : Frame)‖ = 0 := by
      simp [frameVec]
      rfl
    rw [h0]
    positivity


/-- (WP2) Time-row width (first conjunct): `(ξ-ξ')·y_G = (1/m) ∑_i (ξ-ξ')·(Z_i(t_*+U/8) - Z_i(t_*-U/8)) ≤ (1/m) ∑_i 4 · (gaps) ≤ C L^A U A_G/m`;
`t_* ± U/8 ∈ interior` (`group_inner_contains`), `WP1`, `gap_group_slopes`, sum of labels costs `= A_G`, `sSup` of widths. -/
theorem group_time_row_width (D Delta sigma B c : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B) (hc : 0 < c) :
    ∃ C A : ℝ, 0 < C ∧ 0 ≤ A ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N →
    ∀ full : FullStress p a, ∀ (P : CoordinateProj 2) H s rho, LongData p a full H s rho →
    ∀ fam : CentreFamily n, fam.Valid p a H s rho → ObservationLower p a H s c fam →
    ∀ K ∈ groupKeys p a H s fam, ∀ φ : Space 3 → ℝ, ConvexLip φ →
      let b := assignedFrame p a H s fam K
      width (groupSlopes p a P H s c fam K b φ) (groupTimeRow p a P H s fam K b) ≤
        C * (logScale p.N) ^ A * heightUnit K.scale * groupCost p a P H s fam K b φ /
          ((groupLabels p a H s fam K).card : ℝ) := by
  obtain ⟨C7, A7, hC7, hA7, N7, hG7⟩ := gap_group_slopes D Delta sigma B c hD hDelta hσ hσ' hB hc
  obtain ⟨Ni, hInner⟩ := group_inner_contains D Delta sigma B hD hDelta hσ hσ' hB
  obtain ⟨Nf, hframe⟩ := assigned_frame_norm D Delta sigma B hD hDelta hσ hσ' hB
  obtain ⟨Nm, hmark⟩ := marked_ball_membership D hD
  refine ⟨4 * C7, A7, by linarith, hA7, max (max (max N7 Ni) Nf) Nm, ?_⟩
  intro n p a hfix hN full P H s rho hL fam hfam hobs K hK φ hφ
  dsimp only
  have hN7p : N7 ≤ p.N :=
    le_trans (le_trans (le_trans (le_max_left N7 Ni) (le_max_left _ Nf)) (le_max_left _ Nm)) hN
  have hNip : Ni ≤ p.N :=
    le_trans (le_trans (le_trans (le_max_right N7 Ni) (le_max_left _ Nf)) (le_max_left _ Nm)) hN
  have hNfp : Nf ≤ p.N := le_trans (le_trans (le_max_right _ Nf) (le_max_left _ Nm)) hN
  have hNmp : Nm ≤ p.N := le_trans (le_max_right _ Nm) hN
  have hLD := hL
  unfold LongData at hL
  have hsd : StressData p a := hL.1
  have hH : speedScale p H := hL.2.2.1
  have hs : s ∈ Icc 0 p.T := hL.2.2.2.1
  have hH0 : 0 < H := speedScale_pos hH
  have hLpos : 1 ≤ logScale p.N := one_le_logScale_of hsd.valid.1
  have hU : 0 < heightUnit K.scale := by unfold heightUnit; positivity
  obtain ⟨-, hlo, hhi, -, -, hsubB⟩ := group_base_bounds p a hsd H s rho hH hs fam hfam K hK
  set U := heightUnit K.scale with hUdef
  set t := longCellMid U K.cell with htdef
  set b := assignedFrame p a H s fam K with hbdef
  have hsubI : Icc (t - U / 2) (t + U / 2) ⊆ groupInterior p a H s fam K :=
    hInner p a hfix hNip full H s rho hLD fam hfam K hK
  have hbnd : ‖frameVec b‖ ≤ (p.N:ℝ)^(p.D+2) := hframe p a hfix hNfp full P H s rho hLD fam hfam K hK
  have ht1 : t + U / 8 ∈ groupInterior p a H s fam K := hsubI ⟨by linarith, by linarith⟩
  have ht2 : t - U / 8 ∈ groupInterior p a H s fam K := hsubI ⟨by linarith, by linarith⟩
  have hb1 : t + U / 8 ∈ Icc 0 (H * s) := hsubB ⟨by linarith, by linarith⟩
  have hb2 : t - U / 8 ∈ Icc 0 (H * s) := hsubB ⟨by linarith, by linarith⟩
  have hball := hmark p a hfix.1 hNmp hsd P H s hH hs b hbnd
  have hκ : 0 ≤ metricKappa p := by
    obtain ⟨hκpos, -⟩ := frameKappa_le_radius p hsd.valid
    exact hκpos.le
  have hIm : MeasurableSet (groupInterior p a H s fam K) := by
    unfold groupInterior; exact measurableSet_Icc
  have hgap : ∀ ξ ∈ groupSlopes p a P H s c fam K b φ, ∀ t' ∈ groupInterior p a H s fam K,
      ∀ i ∈ groupLabels p a H s fam K,
      supportGap φ (frameCenter a P H b) ξ (frameZ a P H t' b i) (metricRadius p) ≤
        C7 * (logScale p.N) ^ A7 * U * groupLabelCost p a P H s fam K b φ i := fun ξ hξ t' ht' i hi =>
    hG7 p a hfix hN7p full P H s rho (Or.inr rfl) hLD fam hfam hobs K hK b hbnd φ hφ i hi t' ht' ξ hξ
  have hlab : ∀ ξ ∈ groupSlopes p a P H s c fam K b φ, ∀ ζ ∈ groupSlopes p a P H s c fam K b φ,
      ∀ i ∈ groupLabels p a H s fam K,
      inner ℝ (ξ - ζ) (frameZ a P H (t + U / 8) b i - frameZ a P H (t - U / 8) b i) ≤
        4 * (C7 * (logScale p.N) ^ A7 * U * groupLabelCost p a P H s fam K b φ i) := by
    intro ξ hξ ζ hζ i hi
    have hz1 : frameZ a P H (t + U / 8) b i ∈ Metric.closedBall (frameCenter a P H b) (metricRadius p) :=
      hball _ hb1 i
    have hz2 : frameZ a P H (t - U / 8) b i ∈ Metric.closedBall (frameCenter a P H b) (metricRadius p) :=
      hball _ hb2 i
    have hw := slope_difference_gap φ hφ (frameCenter a P H b) (metricRadius p) _ _ ξ ζ hz1 hz2
    have g1 := hgap ξ hξ _ ht1 i hi
    have g2 := hgap ξ hξ _ ht2 i hi
    have g3 := hgap ζ hζ _ ht1 i hi
    have g4 := hgap ζ hζ _ ht2 i hi
    have habs := le_abs_self (inner ℝ (ξ - ζ) (frameZ a P H (t + U / 8) b i - frameZ a P H (t - U / 8) b i))
    linarith
  have hrow : groupTimeRow p a P H s fam K b =
      (((groupLabels p a H s fam K).card : ℝ)⁻¹) • ∑ i ∈ groupLabels p a H s fam K,
        (frameZ a P H (t + U / 8) b i - frameZ a P H (t - U / 8) b i) := by
    simp only [groupTimeRow, groupMeanZ, Finset.smul_sum, smul_sub, Finset.sum_sub_distrib]
    rfl
  have hG : ∑ i ∈ groupLabels p a H s fam K, 4 * (C7 * (logScale p.N) ^ A7 * U *
      groupLabelCost p a P H s fam K b φ i) =
      4 * C7 * (logScale p.N) ^ A7 * U * groupCost p a P H s fam K b φ := by
    unfold groupCost
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hS : ∀ ξ ∈ groupSlopes p a P H s c fam K b φ, ∀ ζ ∈ groupSlopes p a P H s c fam K b φ,
      inner ℝ (ξ - ζ) (groupTimeRow p a P H s fam K b) ≤
        4 * C7 * (logScale p.N) ^ A7 * U * groupCost p a P H s fam K b φ /
          ((groupLabels p a H s fam K).card : ℝ) := by
    intro ξ hξ ζ hζ
    rw [hrow, real_inner_smul_right, inner_sum]
    have hsum := Finset.sum_le_sum (fun i (hi : i ∈ groupLabels p a H s fam K) => hlab ξ hξ ζ hζ i hi)
    refine le_trans (mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 (Nat.cast_nonneg _))) ?_
    rw [hG]
    exact le_of_eq (by ring)
  have hG0 : 0 ≤ groupCost p a P H s fam K b φ := by
    unfold groupCost
    exact Finset.sum_nonneg (fun i hi => groupLabelCost_nonneg p a P H s fam K b φ hφ i hsd hH0 hIm hκ hU)
  unfold width
  apply Real.sSup_le
  · rintro r ⟨ξ, hξ, ζ, hζ, rfl⟩
    exact hS ξ hξ ζ hζ
  · exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC7.le)
      (Real.rpow_nonneg (by linarith) _)) hU.le) hG0) (Nat.cast_nonneg _)

/-! ## WP3: incident width of a centre (chord identity, Dirac and observed laws) -/

theorem projection_smul_w {d : ℕ} (P : CoordinateProj d) (c : ℝ) (z : Pos) :
    projection P (c • z) = c • projection P z := by
  unfold projection
  ext i
  simp

theorem stv_smul_zero_w {d : ℕ} (c : ℝ) (x : Space d) :
    spaceTimeVector 0 (c • x) = c • spaceTimeVector 0 x := by
  ext i
  induction i using Fin.cases with
  | zero => simp [finiteDim_spaceTime_apply]
  | succ j => simp [finiteDim_spaceTime_apply]

theorem vec_norm_smul_inv_w (X : Pos) : X = ‖X‖ • (‖X‖⁻¹ • X) := by
  by_cases h : ‖X‖ = 0
  · rw [h, zero_smul]
    exact norm_eq_zero.1 h
  · rw [smul_inv_smul₀ h]

theorem frameZ_chord_w {n d : ℕ} (a : StressPaths n) (P : CoordinateProj d) (H τ : ℝ) (b : Frame) (i j : Fin n) :
    frameZ a P H τ b i - frameZ a P H τ b j =
      scaledR a H τ i j • spaceTimeVector 0 (projection P (scaledN a H τ i j)) := by
  rw [StressChord.frameZ_sub_eq]
  have hX : a.x (τ / H) i - a.x (τ / H) j = scaledR a H τ i j • scaledN a H τ i j :=
    vec_norm_smul_inv_w (relX a (τ / H) i j)
  rw [hX, projection_smul_w, stv_smul_zero_w]

theorem width_le_of_chord_w {d : ℕ} (K : Set (Space d)) (y D : Space d) (r B : ℝ)
    (hK : K.Nonempty) (hr : 0 < r) (hD : D = r • y)
    (hB : ∀ ξ ∈ K, ∀ ζ ∈ K, |inner ℝ (ξ - ζ) D| ≤ B) : width K y ≤ B / r := by
  obtain ⟨x0, hx0⟩ := hK
  have hB0 : 0 ≤ B := by
    have := hB x0 hx0 x0 hx0
    simpa using this
  unfold width
  apply Real.sSup_le
  · rintro _ ⟨ξ, hξ, ζ, hζ, rfl⟩
    rw [le_div_iff₀ hr]
    have h1 := hB ξ hξ ζ hζ
    rw [hD, real_inner_smul_right] at h1
    have h2 : r * inner ℝ (ξ - ζ) y ≤ B := le_trans (le_abs_self _) h1
    rw [mul_comm]
    exact h2
  · exact div_nonneg hB0 hr.le

theorem integral_map_le_lintegral_w {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (ν : Measure α)
    (f : α → β) (hf : AEMeasurable f ν) (h : β → ℝ) (hh0 : ∀ x, 0 ≤ h x) (X : ℝ) (hX : 0 ≤ X)
    (hlint : ∫⁻ y, ENNReal.ofReal (h (f y)) ∂ν ≤ ENNReal.ofReal X) :
    ∫ v, h v ∂(ν.map f) ≤ X := by
  by_cases hm : AEStronglyMeasurable h (ν.map f)
  · have hm' : AEStronglyMeasurable (fun y => h (f y)) ν := hm.comp_aemeasurable hf
    rw [integral_map hf hm, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun y => hh0 _)) hm']
    exact ENNReal.toReal_le_of_le_ofReal hX hlint
  · rw [integral_non_aestronglyMeasurable hm]
    exact hX

theorem observed_incident_width_w (D Delta sigma B c : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B) (hc : 0 < c) :
    ∃ C A : ℝ, 0 < C ∧ 0 ≤ A ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N →
    ∀ full : FullStress p a, ∀ (P : CoordinateProj 2) H s rho, LongData p a full H s rho →
    ∀ fam : CentreFamily n, fam.Valid p a H s rho → ObservationLower p a H s c fam →
    ∀ K ∈ groupKeys p a H s fam, ∀ b : Frame, ‖frameVec b‖ ≤ (p.N:ℝ)^(p.D+2) →
    ∀ φ : Space (2+1) → ℝ, ConvexLip φ → ∀ i ∈ groupLabels p a H s fam K, ∀ t : ℝ,
    (i, t) ∈ groupTentPoints p a H s fam K →
    ∫ v, width (groupSlopes p a P H s c fam K b φ) (spaceTimeVector 0 (projection P v))
        ∂(directionLaw p a H s t c i) ≤
      C * (logScale p.N) ^ A * heightUnit K.scale * groupLabelCost p a P H s fam K b φ i := by
  obtain ⟨C7, A7, hC7, hA7, N7, hG7⟩ := gap_group_slopes D Delta sigma B c hD hDelta hσ hσ' hB hc
  obtain ⟨C2, hC2, hd2⟩ := gap_square_diff 2 (by norm_num)
  obtain ⟨Ce, hCe, Ne, hE⟩ := gap_error_integral D Delta sigma B c C2 hD hDelta hσ hσ' hB hc hC2.le
  obtain ⟨Nm, hmark⟩ := marked_ball_membership D hD
  obtain ⟨Ns, hsupp⟩ := observer_support_interior D Delta sigma B c hD hDelta hσ hσ' hB
  obtain ⟨Ni, hInner⟩ := group_inner_contains D Delta sigma B hD hDelta hσ hσ' hB
  refine ⟨c⁻¹ * (12 * C7 + 8 * Ce), 8 / sigma + max A7 8,
    mul_pos (inv_pos.2 hc) (by linarith),
    add_nonneg (div_nonneg (by norm_num) hσ.le) (le_trans (by norm_num) (le_max_right _ _)),
    max (max (max N7 Ne) (max Ns Nm)) (max Ni 2), ?_⟩
  intro n p a hfix hN full P H s rho hL fam hfam hobs K hK b hb φ hφ i hi t hz
  have hA1 := le_trans (le_max_left (max (max N7 Ne) (max Ns Nm)) (max Ni 2)) hN
  have hA2 := le_trans (le_max_right (max (max N7 Ne) (max Ns Nm)) (max Ni 2)) hN
  have hN7p : N7 ≤ p.N := le_trans (le_trans (le_max_left N7 Ne) (le_max_left _ (max Ns Nm))) hA1
  have hNe : Ne ≤ p.N := le_trans (le_trans (le_max_right N7 Ne) (le_max_left _ (max Ns Nm))) hA1
  have hNs : Ns ≤ p.N := le_trans (le_trans (le_max_left Ns Nm) (le_max_right (max N7 Ne) (max Ns Nm))) hA1
  have hNm : Nm ≤ p.N := le_trans (le_trans (le_max_right Ns Nm) (le_max_right (max N7 Ne) (max Ns Nm))) hA1
  have hNi : Ni ≤ p.N := le_trans (le_max_left Ni 2) hA2
  have hN2' : 2 ≤ p.N := le_trans (le_max_right Ni 2) hA2
  have hσp : p.sigma = sigma := hfix.2.2.1
  unfold LongData at hL
  have ha : StressData p a := hL.1
  have hH : speedScale p H := hL.2.2.1
  have hs : s ∈ Icc 0 p.T := hL.2.2.2.1
  have hH0 : 0 < H := speedScale_pos hH
  have hLpos : 1 ≤ logScale p.N := one_le_logScale_of hN2'
  have hL0 : 0 ≤ logScale p.N := le_trans zero_le_one hLpos
  have hLp : 0 < logScale p.N := lt_of_lt_of_le one_pos hLpos
  obtain ⟨hκpos, hκR⟩ := frameKappa_le_radius p ha.valid
  have hκ0 : 0 ≤ metricKappa p := hκpos.le
  have hball := hmark p a hfix.1 hNm ha P H s hH hs b hb
  obtain ⟨-, -, -, hlo, hhi, hsubB⟩ := group_base_bounds p a ha H s rho hH hs fam hfam K hK
  have hU : 0 < heightUnit K.scale := by unfold heightUnit; positivity
  have hL2 : 0 ≤ (logScale p.N) ^ 2 := sq_nonneg _
  have hIsub : groupInterior p a H s fam K ⊆ Icc 0 (H * s) := by
    intro x hx
    unfold groupInterior at hx
    exact hsubB ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hIconv : ∀ x ∈ groupInterior p a H s fam K, ∀ y ∈ groupInterior p a H s fam K,
      uIcc x y ⊆ groupInterior p a H s fam K := by
    intro x hx y hy
    unfold groupInterior at hx hy ⊢
    exact Set.uIcc_subset_Icc hx hy
  have hIlen : ∀ x ∈ groupInterior p a H s fam K, ∀ y ∈ groupInterior p a H s fam K,
      |x - y| ≤ 6 * heightUnit K.scale := by
    intro x hx y hy
    unfold groupInterior at hx hy
    rw [abs_le]
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  have hIm : MeasurableSet (groupInterior p a H s fam K) := by
    unfold groupInterior; exact measurableSet_Icc
  have hIcomp : IsCompact (groupInterior p a H s fam K) := by
    unfold groupInterior; exact isCompact_Icc
  have hIK : IntegrableOn (fun τ => metricKinetic p a P H τ b φ i) (groupInterior p a H s fam K) :=
    ((metricKinetic_cont p a ha P H s hH hs b φ hφ i).mono hIsub).integrableOn_compact hIcomp
  have hKint0 : 0 ≤ ∫ τ in groupInterior p a H s fam K, metricKinetic p a P H τ b φ i :=
    setIntegral_nonneg hIm (fun τ _ => metricKinetic_nn p a P H τ b φ hφ i)
  have hG0 : 0 ≤ groupLabelCost p a P H s fam K b φ i :=
    groupLabelCost_nonneg p a P H s fam K b φ hφ i ha hH0 hIm hκ0 hU
  have ht0 : longCellMid (heightUnit K.scale) K.cell ∈ groupInterior p a H s fam K := by
    have hsub := hInner p a hfix hNi full H s rho hL fam hfam K hK
    apply hsub
    rw [Set.mem_Icc]
    constructor <;> linarith
  have hC2' : 0 ≤ C2 := hC2.le
  have hsuppPt := hsupp p a hfix hNs full H s rho hL fam hfam K hK (i, t) hz
  have hFm : MeasurableSet (observationFilter p a H s t c i) :=
    norm_meas_filter ha H s t c hH0 hs i
  have hnorm : normalizedObservation p a H s t c i =
      ((((observations p a H s t i).restrict (observationFilter p a H s t c i)) univ)⁻¹) •
      ((observations p a H s t i).restrict (observationFilter p a H s t c i)) := rfl
  have hae : ∀ᵐ y ∂(normalizedObservation p a H s t c i), y ∈ observationFilter p a H s t c i := by
    rw [hnorm]
    exact Measure.ae_smul_measure (ae_restrict_mem (μ := observations p a H s t i) hFm) _
  have hmass1 : normalizedObservation p a H s t c i univ ≤ 1 := by
    rw [hnorm, Measure.smul_apply, smul_eq_mul]
    exact ennreal_inv_mul_self_le_one _
  have hHT : H * s ≤ H * p.T := mul_le_mul_of_nonneg_left hs.2 hH0.le
  have hEnn : ∀ y : ℝ × Fin n, 0 ≤ metricKappa p + 2 * C2 * (6 * heightUnit K.scale *
      ∫ τ in groupInterior p a H s fam K, metricKinetic p a P H τ b φ i) +
      2 * C2 * metricChord p a P H (pressureClamp H s y.1) b φ i y.2 := fun y =>
    add_nonneg (add_nonneg hκ0 (mul_nonneg (mul_nonneg (by norm_num) hC2')
      (mul_nonneg (mul_nonneg (by norm_num) hU.le) hKint0)))
      (mul_nonneg (mul_nonneg (by norm_num) hC2') (metricChord_nn p a P H _ b φ hφ i y.2))
  -- observed label, against the fixed tent reference (GB8 chain)
  have hG8 : ∀ ξ ∈ groupSlopes p a P H s c fam K b φ, ∀ y ∈ observationFilter p a H s t c i,
      supportGap φ (frameCenter a P H b) ξ (frameZ a P H y.1 b y.2) (metricRadius p) ≤
        2 * (C7 * logScale p.N ^ A7 * heightUnit K.scale * groupLabelCost p a P H s fam K b φ i) +
        (metricKappa p + 2 * C2 * (6 * heightUnit K.scale *
          ∫ τ in groupInterior p a H s fam K, metricKinetic p a P H τ b φ i) +
          2 * C2 * metricChord p a P H (pressureClamp H s y.1) b φ i y.2) := by
    intro ξ hξ y hy
    have hξS : ξ ∈ supportSlopes φ (groupBary p a P H s c fam K b) := hξ
    have hξball : ξ ∈ Metric.closedBall (0 : Space (2+1)) 1 :=
      ConvexProof.supportSlopes_subset_ball hφ _ hξS
    have hy1 : y.1 ∈ Icc 0 (H * s) := hy.1
    have hyI : y.1 ∈ groupInterior p a H s fam K := (hsuppPt hy).1
    have hsl : frameZ a P H y.1 b y.2 ∈ Metric.closedBall (frameCenter a P H b) (metricRadius p) :=
      hball y.1 hy1 y.2
    have hwt : frameZ a P H (longCellMid (heightUnit K.scale) K.cell) b i ∈
        Metric.closedBall (frameCenter a P H b) (metricRadius p) :=
      hball _ (hIsub ht0) i
    have hti : ∀ τ ∈ uIcc (longCellMid (heightUnit K.scale) K.cell) y.1,
        frameZ a P H τ b i ∈ Metric.closedBall (frameCenter a P H b) (metricRadius p) :=
      fun τ hτ => hball τ (Set.uIcc_subset_Icc (hIsub ht0) hy1 hτ) i
    have hsT : y.1 ≤ H * p.T := hy1.2.trans hHT
    have htT : longCellMid (heightUnit K.scale) K.cell ≤ H * p.T := (hIsub ht0).2.trans hHT
    have ht0' : 0 ≤ longCellMid (heightUnit K.scale) K.cell := (hIsub ht0).1
    have hT : 0 ≤ |y.1 - longCellMid (heightUnit K.scale) K.cell| *
        (∫ τ in uIcc (longCellMid (heightUnit K.scale) K.cell) y.1, metricKinetic p a P H τ b φ i) +
        metricChord p a P H y.1 b φ i y.2 :=
      add_nonneg (mul_nonneg (abs_nonneg _) (setIntegral_nonneg measurableSet_uIcc
        (fun τ _ => metricKinetic_nn p a P H τ b φ hφ i))) (metricChord_nn p a P H _ b φ hφ i _)
    have hdiff : (gapMetric φ (frameCenter a P H b) ξ (frameZ a P H y.1 b y.2) (metricRadius p) (metricKappa p) -
        gapMetric φ (frameCenter a P H b) ξ (frameZ a P H (longCellMid (heightUnit K.scale) K.cell) b i)
          (metricRadius p) (metricKappa p)) ^ 2 ≤
        C2 * (|y.1 - longCellMid (heightUnit K.scale) K.cell| *
          (∫ τ in uIcc (longCellMid (heightUnit K.scale) K.cell) y.1, metricKinetic p a P H τ b φ i) +
          metricChord p a P H y.1 b φ i y.2) :=
      hd2 p a P H b φ ha hH0 hφ ξ hξball i y.2 _ y.1 ht0' hy1.1 htT hsT hti hsl hκpos hκR
    have hpair := gap_pair_of_diff_fwd φ hφ (frameCenter a P H b) (metricRadius p) (metricKappa p) hκ0 ξ
      (frameZ a P H y.1 b y.2) (frameZ a P H (longCellMid (heightUnit K.scale) K.cell) b i) hsl hwt
      (|y.1 - longCellMid (heightUnit K.scale) K.cell| *
          (∫ τ in uIcc (longCellMid (heightUnit K.scale) K.cell) y.1, metricKinetic p a P H τ b φ i) +
        metricChord p a P H y.1 b φ i y.2)
      C2 hdiff
    have hGb7 := hG7 p a hfix hN7p full P H s rho (Or.inr rfl) hL fam hfam hobs K hK b hb φ hφ i hi _ ht0 ξ hξ
    have hTb : |y.1 - longCellMid (heightUnit K.scale) K.cell| *
        (∫ τ in uIcc (longCellMid (heightUnit K.scale) K.cell) y.1, metricKinetic p a P H τ b φ i) ≤
        6 * heightUnit K.scale * (∫ τ in groupInterior p a H s fam K, metricKinetic p a P H τ b φ i) :=
      kin_path_le (fun τ => metricKinetic p a P H τ b φ i)
        (fun τ => metricKinetic_nn p a P H τ b φ hφ i) (groupInterior p a H s fam K) hIK hIconv
        y.1 _ (6 * heightUnit K.scale) hyI ht0 (hIlen y.1 hyI _ ht0)
    have hMT := mul_le_mul_of_nonneg_left hTb (by linarith [hC2'] : (0:ℝ) ≤ 2 * C2)
    have hexp : 2 * C2 * (|y.1 - longCellMid (heightUnit K.scale) K.cell| *
        (∫ τ in uIcc (longCellMid (heightUnit K.scale) K.cell) y.1, metricKinetic p a P H τ b φ i) +
        metricChord p a P H y.1 b φ i y.2) =
        2 * C2 * (|y.1 - longCellMid (heightUnit K.scale) K.cell| *
          (∫ τ in uIcc (longCellMid (heightUnit K.scale) K.cell) y.1, metricKinetic p a P H τ b φ i)) +
          2 * C2 * metricChord p a P H y.1 b φ i y.2 := by ring
    rw [pressureClamp_eq hy1]
    linarith [hpair, hGb7, hMT, hexp]
  -- anchor at the observed time, against the observed label at that time
  have hO1 : ∀ ξ ∈ groupSlopes p a P H s c fam K b φ, ∀ y ∈ observationFilter p a H s t c i,
      supportGap φ (frameCenter a P H b) ξ (frameZ a P H y.1 b i) (metricRadius p) ≤
        2 * supportGap φ (frameCenter a P H b) ξ (frameZ a P H y.1 b y.2) (metricRadius p) +
        (metricKappa p + 2 * C2 * (6 * heightUnit K.scale *
          ∫ τ in groupInterior p a H s fam K, metricKinetic p a P H τ b φ i) +
          2 * C2 * metricChord p a P H (pressureClamp H s y.1) b φ i y.2) := by
    intro ξ hξ y hy
    have hξS : ξ ∈ supportSlopes φ (groupBary p a P H s c fam K b) := hξ
    have hξball : ξ ∈ Metric.closedBall (0 : Space (2+1)) 1 :=
      ConvexProof.supportSlopes_subset_ball hφ _ hξS
    have hy1 : y.1 ∈ Icc 0 (H * s) := hy.1
    have hsT : y.1 ≤ H * p.T := hy1.2.trans hHT
    have hwi : frameZ a P H y.1 b i ∈ Metric.closedBall (frameCenter a P H b) (metricRadius p) :=
      hball y.1 hy1 i
    have hsl : frameZ a P H y.1 b y.2 ∈ Metric.closedBall (frameCenter a P H b) (metricRadius p) :=
      hball y.1 hy1 y.2
    have hti : ∀ τ ∈ uIcc y.1 y.1,
        frameZ a P H τ b i ∈ Metric.closedBall (frameCenter a P H b) (metricRadius p) :=
      fun τ hτ => hball τ (Set.uIcc_subset_Icc hy1 hy1 hτ) i
    have hd : (gapMetric φ (frameCenter a P H b) ξ (frameZ a P H y.1 b i) (metricRadius p) (metricKappa p) -
        gapMetric φ (frameCenter a P H b) ξ (frameZ a P H y.1 b y.2) (metricRadius p) (metricKappa p)) ^ 2 ≤
        C2 * metricChord p a P H y.1 b φ i y.2 := by
      have h0 := hd2 p a P H b φ ha hH0 hφ ξ hξball i y.2 y.1 y.1 hy1.1 hy1.1 hsT hsT hti hsl hκpos hκR
      simp only [sub_self, abs_zero, zero_mul, zero_add] at h0
      have hsym : (gapMetric φ (frameCenter a P H b) ξ (frameZ a P H y.1 b i) (metricRadius p) (metricKappa p) -
          gapMetric φ (frameCenter a P H b) ξ (frameZ a P H y.1 b y.2) (metricRadius p) (metricKappa p)) ^ 2 =
          (gapMetric φ (frameCenter a P H b) ξ (frameZ a P H y.1 b y.2) (metricRadius p) (metricKappa p) -
          gapMetric φ (frameCenter a P H b) ξ (frameZ a P H y.1 b i) (metricRadius p) (metricKappa p)) ^ 2 := by
        ring
      rw [hsym]; exact h0
    have hpair := gap_pair_of_diff_fwd φ hφ (frameCenter a P H b) (metricRadius p) (metricKappa p) hκ0 ξ
      (frameZ a P H y.1 b i) (frameZ a P H y.1 b y.2) hwi hsl (metricChord p a P H y.1 b φ i y.2) C2 hd
    have hk : 0 ≤ 2 * C2 * (6 * heightUnit K.scale *
        ∫ τ in groupInterior p a H s fam K, metricKinetic p a P H τ b φ i) :=
      mul_nonneg (mul_nonneg (by norm_num) hC2') (mul_nonneg (mul_nonneg (by norm_num) hU.le) hKint0)
    rw [pressureClamp_eq hy1]
    linarith [hpair, hk]
  have hE' : ∫⁻ y, ENNReal.ofReal (metricKappa p + 2 * C2 * (6 * heightUnit K.scale *
          ∫ τ in groupInterior p a H s fam K, metricKinetic p a P H τ b φ i) +
          2 * C2 * metricChord p a P H (pressureClamp H s y.1) b φ i y.2)
        ∂normalizedObservation p a H s t c i ≤
      ENNReal.ofReal (Ce * logScale p.N ^ (8:ℝ) * heightUnit K.scale * groupLabelCost p a P H s fam K b φ i) :=
    hE p a hfix hNe full P H s rho (Or.inr rfl) hL fam hfam hobs K hK b hb φ hφ i hi (i, t) hz
  have hrad_pos : 0 < observationRadius p c := by
    unfold observationRadius tentEta
    rw [hσp]
    exact mul_pos hc (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hLp _) _)
  have hrad_inv : (observationRadius p c)⁻¹ = c⁻¹ * (logScale p.N) ^ (8 / sigma) := by
    unfold observationRadius tentEta
    rw [hσp, ← Real.rpow_mul hL0, show (-8:ℝ) * sigma⁻¹ = -(8 / sigma) by ring,
      Real.rpow_neg hL0, mul_inv, inv_inv]
  have hKne : (groupSlopes p a P H s c fam K b φ).Nonempty :=
    (ConvexProof.supportSlopes_compact hφ (groupBary p a P H s c fam K b)).1
  have hKcpt : IsCompact (groupSlopes p a P H s c fam K b φ) :=
    (ConvexProof.supportSlopes_compact hφ (groupBary p a P H s c fam K b)).2.1
  have hK0 : 0 ≤ C7 * logScale p.N ^ A7 * heightUnit K.scale * groupLabelCost p a P H s fam K b φ i :=
    mul_nonneg (mul_nonneg (mul_nonneg hC7.le (Real.rpow_nonneg hL0 _)) hU.le) hG0
  -- pointwise width bound on the observation
  have hpt : ∀ y ∈ observationFilter p a H s t c i,
      ENNReal.ofReal (width (groupSlopes p a P H s c fam K b φ)
          (spaceTimeVector 0 (projection P (scaledN a H y.1 i y.2)))) ≤
        ENNReal.ofReal (12 * (C7 * logScale p.N ^ A7 * heightUnit K.scale * groupLabelCost p a P H s fam K b φ i) /
            observationRadius p c) +
          ENNReal.ofReal (8 / observationRadius p c) *
            ENNReal.ofReal (metricKappa p + 2 * C2 * (6 * heightUnit K.scale *
              ∫ τ in groupInterior p a H s fam K, metricKinetic p a P H τ b φ i) +
              2 * C2 * metricChord p a P H (pressureClamp H s y.1) b φ i y.2) := by
    intro y hy
    have hy1 : y.1 ∈ Icc 0 (H * s) := hy.1
    have hr : observationRadius p c < scaledR a H y.1 i y.2 := hy.2.2.2.2
    have hwi : frameZ a P H y.1 b i ∈ Metric.closedBall (frameCenter a P H b) (metricRadius p) :=
      hball y.1 hy1 i
    have hsl : frameZ a P H y.1 b y.2 ∈ Metric.closedBall (frameCenter a P H b) (metricRadius p) :=
      hball y.1 hy1 y.2
    have hBpair : ∀ ξ ∈ groupSlopes p a P H s c fam K b φ, ∀ ζ ∈ groupSlopes p a P H s c fam K b φ,
        |inner ℝ (ξ - ζ) (frameZ a P H y.1 b i - frameZ a P H y.1 b y.2)| ≤
          12 * (C7 * logScale p.N ^ A7 * heightUnit K.scale * groupLabelCost p a P H s fam K b φ i) +
          8 * (metricKappa p + 2 * C2 * (6 * heightUnit K.scale *
            ∫ τ in groupInterior p a H s fam K, metricKinetic p a P H τ b φ i) +
            2 * C2 * metricChord p a P H (pressureClamp H s y.1) b φ i y.2) := by
      intro ξ hξ ζ hζ
      have hsd := slope_difference_gap φ hφ (frameCenter a P H b) (metricRadius p)
        (frameZ a P H y.1 b i) (frameZ a P H y.1 b y.2) ξ ζ hwi hsl
      have g1 := hG8 ξ hξ y hy
      have g2 := hG8 ζ hζ y hy
      have a1 := hO1 ξ hξ y hy
      have a2 := hO1 ζ hζ y hy
      linarith [hsd, g1, g2, a1, a2]
    have hw := width_le_of_chord_w (groupSlopes p a P H s c fam K b φ)
      (spaceTimeVector 0 (projection P (scaledN a H y.1 i y.2)))
      (frameZ a P H y.1 b i - frameZ a P H y.1 b y.2) (scaledR a H y.1 i y.2)
      (12 * (C7 * logScale p.N ^ A7 * heightUnit K.scale * groupLabelCost p a P H s fam K b φ i) +
          8 * (metricKappa p + 2 * C2 * (6 * heightUnit K.scale *
            ∫ τ in groupInterior p a H s fam K, metricKinetic p a P H τ b φ i) +
            2 * C2 * metricChord p a P H (pressureClamp H s y.1) b φ i y.2))
      hKne (lt_trans hrad_pos hr) (frameZ_chord_w a P H y.1 b i y.2) hBpair
    have hB0 : 0 ≤ 12 * (C7 * logScale p.N ^ A7 * heightUnit K.scale * groupLabelCost p a P H s fam K b φ i) +
          8 * (metricKappa p + 2 * C2 * (6 * heightUnit K.scale *
            ∫ τ in groupInterior p a H s fam K, metricKinetic p a P H τ b φ i) +
            2 * C2 * metricChord p a P H (pressureClamp H s y.1) b φ i y.2) := by
      linarith [hK0, hEnn y]
    have hdiv := div_le_div_of_nonneg_left hB0 hrad_pos hr.le
    have hsplit : (12 * (C7 * logScale p.N ^ A7 * heightUnit K.scale * groupLabelCost p a P H s fam K b φ i) +
          8 * (metricKappa p + 2 * C2 * (6 * heightUnit K.scale *
            ∫ τ in groupInterior p a H s fam K, metricKinetic p a P H τ b φ i) +
            2 * C2 * metricChord p a P H (pressureClamp H s y.1) b φ i y.2)) / observationRadius p c =
        12 * (C7 * logScale p.N ^ A7 * heightUnit K.scale * groupLabelCost p a P H s fam K b φ i) /
            observationRadius p c +
          8 / observationRadius p c * (metricKappa p + 2 * C2 * (6 * heightUnit K.scale *
            ∫ τ in groupInterior p a H s fam K, metricKinetic p a P H τ b φ i) +
            2 * C2 * metricChord p a P H (pressureClamp H s y.1) b φ i y.2) := by ring
    have h1 : 0 ≤ 12 * (C7 * logScale p.N ^ A7 * heightUnit K.scale * groupLabelCost p a P H s fam K b φ i) /
        observationRadius p c := div_nonneg (by linarith [hK0]) hrad_pos.le
    have h2 : 0 ≤ 8 / observationRadius p c * (metricKappa p + 2 * C2 * (6 * heightUnit K.scale *
            ∫ τ in groupInterior p a H s fam K, metricKinetic p a P H τ b φ i) +
            2 * C2 * metricChord p a P H (pressureClamp H s y.1) b φ i y.2) :=
      mul_nonneg (div_nonneg (by norm_num) hrad_pos.le) (hEnn y)
    have h8 : 0 ≤ 8 / observationRadius p c := div_nonneg (by norm_num) hrad_pos.le
    calc ENNReal.ofReal (width (groupSlopes p a P H s c fam K b φ)
          (spaceTimeVector 0 (projection P (scaledN a H y.1 i y.2))))
        ≤ ENNReal.ofReal (12 * (C7 * logScale p.N ^ A7 * heightUnit K.scale * groupLabelCost p a P H s fam K b φ i) /
            observationRadius p c + 8 / observationRadius p c * (metricKappa p + 2 * C2 * (6 * heightUnit K.scale *
            ∫ τ in groupInterior p a H s fam K, metricKinetic p a P H τ b φ i) +
            2 * C2 * metricChord p a P H (pressureClamp H s y.1) b φ i y.2)) := by
          apply ENNReal.ofReal_le_ofReal
          rw [← hsplit]
          exact le_trans hw hdiv
      _ = _ := by rw [ENNReal.ofReal_add h1 h2, ENNReal.ofReal_mul h8]
  -- integrate over the observation law
  have hlint : ∫⁻ y, ENNReal.ofReal (width (groupSlopes p a P H s c fam K b φ)
        (spaceTimeVector 0 (projection P (scaledN a H y.1 i y.2)))) ∂normalizedObservation p a H s t c i ≤
      ENNReal.ofReal (12 * (C7 * logScale p.N ^ A7 * heightUnit K.scale * groupLabelCost p a P H s fam K b φ i) /
            observationRadius p c + 8 / observationRadius p c *
          (Ce * logScale p.N ^ (8:ℝ) * heightUnit K.scale * groupLabelCost p a P H s fam K b φ i)) := by
    have h1 : 0 ≤ 12 * (C7 * logScale p.N ^ A7 * heightUnit K.scale * groupLabelCost p a P H s fam K b φ i) /
        observationRadius p c := div_nonneg (by linarith [hK0]) hrad_pos.le
    have h8 : 0 ≤ 8 / observationRadius p c := div_nonneg (by norm_num) hrad_pos.le
    have h2' : 0 ≤ 8 / observationRadius p c * (Ce * logScale p.N ^ (8:ℝ) * heightUnit K.scale *
        groupLabelCost p a P H s fam K b φ i) :=
      mul_nonneg h8 (mul_nonneg (mul_nonneg (mul_nonneg hCe.le (Real.rpow_nonneg hL0 _)) hU.le) hG0)
    calc _ ≤ ∫⁻ y, (ENNReal.ofReal (12 * (C7 * logScale p.N ^ A7 * heightUnit K.scale * groupLabelCost p a P H s fam K b φ i) /
            observationRadius p c) + ENNReal.ofReal (8 / observationRadius p c) *
          ENNReal.ofReal (metricKappa p + 2 * C2 * (6 * heightUnit K.scale *
            ∫ τ in groupInterior p a H s fam K, metricKinetic p a P H τ b φ i) +
            2 * C2 * metricChord p a P H (pressureClamp H s y.1) b φ i y.2))
          ∂normalizedObservation p a H s t c i :=
        lintegral_mono_ae (hae.mono fun y hy => hpt y hy)
      _ = ENNReal.ofReal (12 * (C7 * logScale p.N ^ A7 * heightUnit K.scale * groupLabelCost p a P H s fam K b φ i) /
            observationRadius p c) * normalizedObservation p a H s t c i univ +
          ENNReal.ofReal (8 / observationRadius p c) * ∫⁻ y, ENNReal.ofReal (metricKappa p + 2 * C2 * (6 * heightUnit K.scale *
            ∫ τ in groupInterior p a H s fam K, metricKinetic p a P H τ b φ i) +
            2 * C2 * metricChord p a P H (pressureClamp H s y.1) b φ i y.2)
          ∂normalizedObservation p a H s t c i := by
        rw [lintegral_add_left measurable_const, lintegral_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal (12 * (C7 * logScale p.N ^ A7 * heightUnit K.scale * groupLabelCost p a P H s fam K b φ i) /
            observationRadius p c) + ENNReal.ofReal (8 / observationRadius p c) *
          ENNReal.ofReal (Ce * logScale p.N ^ (8:ℝ) * heightUnit K.scale * groupLabelCost p a P H s fam K b φ i) :=
        add_le_add (mul_le_of_le_one_right zero_le hmass1) (mul_le_mul_of_nonneg_left hE' zero_le)
      _ = _ := by rw [ENNReal.ofReal_add h1 h2', ENNReal.ofReal_mul h8]
  -- measurability of the observed direction
  have hS : normalizedObservation p a H s t c i (Icc 0 (H * s) ×ˢ (univ : Set (Fin n)))ᶜ = 0 :=
    by
      refine measure_mono_null ?_ (ae_iff.1 hae)
      intro y hy hF
      exact hy ⟨hF.1, mem_univ _⟩
  have hmeas := scaledN_aemeasurable p a ha hH hs i _ hS
  have hX0 : 0 ≤ 12 * (C7 * logScale p.N ^ A7 * heightUnit K.scale * groupLabelCost p a P H s fam K b φ i) /
        observationRadius p c + 8 / observationRadius p c *
          (Ce * logScale p.N ^ (8:ℝ) * heightUnit K.scale * groupLabelCost p a P H s fam K b φ i) := by
    have h1 : 0 ≤ 12 * (C7 * logScale p.N ^ A7 * heightUnit K.scale * groupLabelCost p a P H s fam K b φ i) /
        observationRadius p c := div_nonneg (by linarith [hK0]) hrad_pos.le
    have h2' : 0 ≤ 8 / observationRadius p c * (Ce * logScale p.N ^ (8:ℝ) * heightUnit K.scale *
        groupLabelCost p a P H s fam K b φ i) :=
      mul_nonneg (div_nonneg (by norm_num) hrad_pos.le)
        (mul_nonneg (mul_nonneg (mul_nonneg hCe.le (Real.rpow_nonneg hL0 _)) hU.le) hG0)
    linarith
  unfold directionLaw
  refine le_trans (integral_map_le_lintegral_w (normalizedObservation p a H s t c i)
    (fun z => scaledN a H z.1 i z.2) hmeas
    (fun v => width (groupSlopes p a P H s c fam K b φ) (spaceTimeVector 0 (projection P v)))
    (fun v => width_nonneg_of_compact _ hKcpt hKne _) _ hX0 hlint) ?_
  -- constant comparison
  have hLM7 : logScale p.N ^ A7 ≤ logScale p.N ^ (max A7 8) :=
    Real.rpow_le_rpow_of_exponent_le hLpos (le_max_left _ _)
  have hL8M : logScale p.N ^ (8:ℝ) ≤ logScale p.N ^ (max A7 8) :=
    Real.rpow_le_rpow_of_exponent_le hLpos (le_max_right _ _)
  have hUc : 0 ≤ heightUnit K.scale * groupLabelCost p a P H s fam K b φ i := mul_nonneg hU.le hG0
  have hx1 : C7 * logScale p.N ^ A7 * heightUnit K.scale * groupLabelCost p a P H s fam K b φ i ≤
      C7 * logScale p.N ^ (max A7 8) * heightUnit K.scale * groupLabelCost p a P H s fam K b φ i := by
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLM7 hC7.le) hUc
    calc _ = C7 * logScale p.N ^ A7 * (heightUnit K.scale * groupLabelCost p a P H s fam K b φ i) := by ring
      _ ≤ C7 * logScale p.N ^ (max A7 8) * (heightUnit K.scale * groupLabelCost p a P H s fam K b φ i) := h
      _ = _ := by ring
  have hx2 : Ce * logScale p.N ^ (8:ℝ) * heightUnit K.scale * groupLabelCost p a P H s fam K b φ i ≤
      Ce * logScale p.N ^ (max A7 8) * heightUnit K.scale * groupLabelCost p a P H s fam K b φ i := by
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL8M hCe.le) hUc
    calc _ = Ce * logScale p.N ^ (8:ℝ) * (heightUnit K.scale * groupLabelCost p a P H s fam K b φ i) := by ring
      _ ≤ Ce * logScale p.N ^ (max A7 8) * (heightUnit K.scale * groupLabelCost p a P H s fam K b φ i) := h
      _ = _ := by ring
  have hcomb : 12 * (C7 * logScale p.N ^ A7 * heightUnit K.scale * groupLabelCost p a P H s fam K b φ i) +
      8 * (Ce * logScale p.N ^ (8:ℝ) * heightUnit K.scale * groupLabelCost p a P H s fam K b φ i) ≤
      (12 * C7 + 8 * Ce) * logScale p.N ^ (max A7 8) * heightUnit K.scale * groupLabelCost p a P H s fam K b φ i := by
    have e : (12 * C7 + 8 * Ce) * logScale p.N ^ (max A7 8) * heightUnit K.scale * groupLabelCost p a P H s fam K b φ i =
        12 * (C7 * logScale p.N ^ (max A7 8) * heightUnit K.scale * groupLabelCost p a P H s fam K b φ i) +
        8 * (Ce * logScale p.N ^ (max A7 8) * heightUnit K.scale * groupLabelCost p a P H s fam K b φ i) := by ring
    rw [e]
    linarith [hx1, hx2]
  calc 12 * (C7 * logScale p.N ^ A7 * heightUnit K.scale * groupLabelCost p a P H s fam K b φ i) /
            observationRadius p c + 8 / observationRadius p c *
          (Ce * logScale p.N ^ (8:ℝ) * heightUnit K.scale * groupLabelCost p a P H s fam K b φ i)
      = c⁻¹ * (logScale p.N) ^ (8 / sigma) *
          (12 * (C7 * logScale p.N ^ A7 * heightUnit K.scale * groupLabelCost p a P H s fam K b φ i) +
            8 * (Ce * logScale p.N ^ (8:ℝ) * heightUnit K.scale * groupLabelCost p a P H s fam K b φ i)) := by
        rw [div_eq_mul_inv, div_eq_mul_inv, ← hrad_inv]
        ring
    _ ≤ c⁻¹ * (logScale p.N) ^ (8 / sigma) *
          ((12 * C7 + 8 * Ce) * logScale p.N ^ (max A7 8) * heightUnit K.scale * groupLabelCost p a P H s fam K b φ i) :=
        mul_le_mul_of_nonneg_left hcomb (mul_nonneg (inv_nonneg.2 hc.le) (Real.rpow_nonneg hL0 _))
    _ = c⁻¹ * (12 * C7 + 8 * Ce) * logScale p.N ^ (8 / sigma + max A7 8) * heightUnit K.scale *
          groupLabelCost p a P H s fam K b φ i := by
        rw [Real.rpow_add hLp]
        ring


theorem dirac_incident_width_w (D Delta sigma B c : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B) (hc : 0 < c) :
    ∃ C A : ℝ, 0 < C ∧ 0 ≤ A ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N →
    ∀ full : FullStress p a, ∀ (P : CoordinateProj 2) H s rho, LongData p a full H s rho →
    ∀ fam : CentreFamily n, fam.Valid p a H s rho → ObservationLower p a H s c fam →
    ∀ K ∈ groupKeys p a H s fam, ∀ b : Frame, ‖frameVec b‖ ≤ (p.N:ℝ)^(p.D+2) →
    ∀ φ : Space (2+1) → ℝ, ConvexLip φ → ∀ i ∈ groupLabels p a H s fam K,
    ∀ l ∈ groupLabels p a H s fam K, ∀ t ∈ groupInterior p a H s fam K,
    scaledR a H t i l = rho →
    width (groupSlopes p a P H s c fam K b φ) (spaceTimeVector 0 (projection P (scaledN a H t i l))) ≤
      C * (logScale p.N) ^ A * heightUnit K.scale *
        (groupLabelCost p a P H s fam K b φ i + groupLabelCost p a P H s fam K b φ l) := by
  obtain ⟨C7, A7, hC7, hA7, N7, hG7⟩ := gap_group_slopes D Delta sigma B c hD hDelta hσ hσ' hB hc
  obtain ⟨Nm, hmark⟩ := marked_ball_membership D hD
  refine ⟨4 * C7, A7, by linarith, hA7, max (max N7 Nm) 2, ?_⟩
  intro n p a hfix hN full P H s rho hL fam hfam hobs K hK b hb φ hφ i hi l hl t ht hscal
  have hN7p : N7 ≤ p.N := le_trans (le_trans (le_max_left N7 Nm) (le_max_left _ 2)) hN
  have hNm : Nm ≤ p.N := le_trans (le_trans (le_max_right N7 Nm) (le_max_left _ 2)) hN
  have hN2' : 2 ≤ p.N := le_trans (le_max_right _ 2) hN
  unfold LongData at hL
  have ha : StressData p a := hL.1
  have hH : speedScale p H := hL.2.2.1
  have hs : s ∈ Icc 0 p.T := hL.2.2.2.1
  have hrho : rho ∈ Icc (1/2:ℝ) 1 := hL.2.2.2.2.1
  have hH0 : 0 < H := speedScale_pos hH
  have hLpos : 1 ≤ logScale p.N := one_le_logScale_of hN2'
  have hL0 : 0 ≤ logScale p.N := le_trans zero_le_one hLpos
  obtain ⟨hκpos, hκR⟩ := frameKappa_le_radius p ha.valid
  have hκ0 : 0 ≤ metricKappa p := hκpos.le
  have hball := hmark p a hfix.1 hNm ha P H s hH hs b hb
  obtain ⟨-, -, -, hlo, hhi, hsubB⟩ := group_base_bounds p a ha H s rho hH hs fam hfam K hK
  have hU : 0 < heightUnit K.scale := by unfold heightUnit; positivity
  have hL2 : 0 ≤ (logScale p.N) ^ 2 := sq_nonneg _
  have hIsub : groupInterior p a H s fam K ⊆ Icc 0 (H * s) := by
    intro x hx
    unfold groupInterior at hx
    exact hsubB ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hIm : MeasurableSet (groupInterior p a H s fam K) := by
    unfold groupInterior; exact measurableSet_Icc
  have hG0i : 0 ≤ groupLabelCost p a P H s fam K b φ i :=
    groupLabelCost_nonneg p a P H s fam K b φ hφ i ha hH0 hIm hκ0 hU
  have hG0l : 0 ≤ groupLabelCost p a P H s fam K b φ l :=
    groupLabelCost_nonneg p a P H s fam K b φ hφ l ha hH0 hIm hκ0 hU
  have hKi : 0 ≤ C7 * logScale p.N ^ A7 * heightUnit K.scale * groupLabelCost p a P H s fam K b φ i :=
    mul_nonneg (mul_nonneg (mul_nonneg hC7.le (Real.rpow_nonneg hL0 _)) hU.le) hG0i
  have hKl : 0 ≤ C7 * logScale p.N ^ A7 * heightUnit K.scale * groupLabelCost p a P H s fam K b φ l :=
    mul_nonneg (mul_nonneg (mul_nonneg hC7.le (Real.rpow_nonneg hL0 _)) hU.le) hG0l
  have hti : frameZ a P H t b i ∈ Metric.closedBall (frameCenter a P H b) (metricRadius p) :=
    hball t (hIsub ht) i
  have htl : frameZ a P H t b l ∈ Metric.closedBall (frameCenter a P H b) (metricRadius p) :=
    hball t (hIsub ht) l
  have hKne : (groupSlopes p a P H s c fam K b φ).Nonempty :=
    (ConvexProof.supportSlopes_compact hφ (groupBary p a P H s c fam K b)).1
  have hrpos : 0 < rho := lt_of_lt_of_le (by norm_num) hrho.1
  have hchord := frameZ_chord_w a P H t b i l
  rw [hscal] at hchord
  have hB' : ∀ ξ ∈ groupSlopes p a P H s c fam K b φ, ∀ ζ ∈ groupSlopes p a P H s c fam K b φ,
      |inner ℝ (ξ - ζ) (frameZ a P H t b i - frameZ a P H t b l)| ≤
        2 * (C7 * logScale p.N ^ A7 * heightUnit K.scale * groupLabelCost p a P H s fam K b φ i) +
        2 * (C7 * logScale p.N ^ A7 * heightUnit K.scale * groupLabelCost p a P H s fam K b φ l) := by
    intro ξ hξ ζ hζ
    have hsd := slope_difference_gap φ hφ (frameCenter a P H b) (metricRadius p)
      (frameZ a P H t b i) (frameZ a P H t b l) ξ ζ hti htl
    have g1 := hG7 p a hfix hN7p full P H s rho (Or.inr rfl) hL fam hfam hobs K hK b hb φ hφ i hi t ht ξ hξ
    have g2 := hG7 p a hfix hN7p full P H s rho (Or.inr rfl) hL fam hfam hobs K hK b hb φ hφ l hl t ht ξ hξ
    have g3 := hG7 p a hfix hN7p full P H s rho (Or.inr rfl) hL fam hfam hobs K hK b hb φ hφ i hi t ht ζ hζ
    have g4 := hG7 p a hfix hN7p full P H s rho (Or.inr rfl) hL fam hfam hobs K hK b hb φ hφ l hl t ht ζ hζ
    linarith [hsd, g1, g2, g3, g4]
  have hw := width_le_of_chord_w (groupSlopes p a P H s c fam K b φ)
    (spaceTimeVector 0 (projection P (scaledN a H t i l)))
    (frameZ a P H t b i - frameZ a P H t b l) rho
    (2 * (C7 * logScale p.N ^ A7 * heightUnit K.scale * groupLabelCost p a P H s fam K b φ i) +
      2 * (C7 * logScale p.N ^ A7 * heightUnit K.scale * groupLabelCost p a P H s fam K b φ l))
    hKne hrpos hchord hB'
  have hdiv : (2 * (C7 * logScale p.N ^ A7 * heightUnit K.scale * groupLabelCost p a P H s fam K b φ i) +
      2 * (C7 * logScale p.N ^ A7 * heightUnit K.scale * groupLabelCost p a P H s fam K b φ l)) / rho ≤
      4 * (C7 * logScale p.N ^ A7 * heightUnit K.scale * groupLabelCost p a P H s fam K b φ i +
        C7 * logScale p.N ^ A7 * heightUnit K.scale * groupLabelCost p a P H s fam K b φ l) := by
    rw [div_le_iff₀ hrpos]
    nlinarith [mul_nonneg (add_nonneg hKi hKl) (sub_nonneg.2 hrho.1)]
  calc _ ≤ _ := le_trans hw hdiv
    _ = _ := by ring


theorem centre_time_mem_centreTimes_w {n : ℕ} (z : LongCentre n) : z.time ∈ centreTimes z := by
  unfold centreTimes
  rcases hz : z.previous with _ | t <;> simp [hz]

theorem centre_tent_mem_w {n : ℕ} (p : StressParams) (a : StressPaths n) (H s : ℝ) (fam : CentreFamily n)
    (K : GroupKey) (q : Fin fam.count) (hq : q ∈ groupCentres p a H s fam K) (t : ℝ)
    (ht : t ∈ centreTimes (fam.centre q)) :
    ((fam.centre q).anchor, t) ∈ groupTentPoints p a H s fam K := by
  unfold groupTentPoints
  rw [Finset.mem_biUnion]
  exact ⟨q, hq, Finset.mem_image.2 ⟨t, ht, rfl⟩⟩

theorem centre_anchor_label_w {n : ℕ} (p : StressParams) (a : StressPaths n) (H s : ℝ) (fam : CentreFamily n)
    (K : GroupKey) (q : Fin fam.count) (hq : q ∈ groupCentres p a H s fam K) :
    (fam.centre q).anchor ∈ groupLabels p a H s fam K := by
  unfold groupLabels
  rw [Finset.mem_biUnion]
  exact ⟨q, hq, by simp⟩

theorem centre_companion_label_w {n : ℕ} (p : StressParams) (a : StressPaths n) (H s : ℝ) (fam : CentreFamily n)
    (K : GroupKey) (q : Fin fam.count) (hq : q ∈ groupCentres p a H s fam K) :
    (fam.centre q).companion ∈ groupLabels p a H s fam K := by
  unfold groupLabels
  rw [Finset.mem_biUnion]
  exact ⟨q, hq, by simp⟩

theorem centre_time_of_none_w {n : ℕ} (p : StressParams) (a : StressPaths n) (H s rho : ℝ)
    (fam : CentreFamily n) (hV : fam.Valid p a H s rho) (q : Fin fam.count)
    (hq : (fam.centre q).previous = none) :
    (fam.centre q).time = (fam.centre q).passage.1 := by
  obtain ⟨-, hc, hseq⟩ := hV
  obtain ⟨hlt, hret, hlong, hclean, -⟩ := hc q
  obtain ⟨m, hm2, seq, hinj, hiff, h0, hlast, hcons⟩ :=
    hseq (fam.centre q).anchor (fam.centre q).companion (fam.centre q).passage hlt hret hlong hclean
  obtain ⟨r, hr⟩ := (hiff q).1 ⟨rfl, rfl, rfl⟩
  by_cases hr0 : r.val = 0
  · have h := (h0 r hr0).1
    rw [hr] at h
    exact h
  · exfalso
    have hr1 : r.val - 1 < m := lt_of_le_of_lt (Nat.sub_le _ _) r.isLt
    obtain ⟨-, -, hprev⟩ := hcons ⟨r.val - 1, hr1⟩ r (by show r.val = r.val - 1 + 1; omega)
    rw [hr, hq] at hprev
    simp at hprev

theorem centre_incident_width (D Delta sigma B c : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B) (hc : 0 < c) :
    ∃ C A : ℝ, 0 < C ∧ 0 ≤ A ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N →
    ∀ full : FullStress p a, ∀ (P : CoordinateProj 2) H s rho, LongData p a full H s rho →
    ∀ fam : CentreFamily n, fam.Valid p a H s rho → ObservationLower p a H s c fam →
    ∀ K ∈ groupKeys p a H s fam, ∀ φ : Space 3 → ℝ, ConvexLip φ →
    ∀ q ∈ groupCentres p a H s fam K,
      let b := assignedFrame p a H s fam K
      let slopes := groupSlopes p a P H s c fam K b φ
      incidentWidth P slopes (incomingLaw p a H s c (fam.centre q)) +
        incidentWidth P slopes (outgoingLaw p a H s c (fam.centre q)) ≤
      C * (logScale p.N) ^ A * heightUnit K.scale *
        (groupLabelCost p a P H s fam K b φ (fam.centre q).anchor +
          groupLabelCost p a P H s fam K b φ (fam.centre q).companion) := by
  obtain ⟨Co, Ao, hCo, hAo, No, hObs⟩ := observed_incident_width_w D Delta sigma B c hD hDelta hσ hσ' hB hc
  obtain ⟨Cd, Ad, hCd, hAd, Nd, hDir⟩ := dirac_incident_width_w D Delta sigma B c hD hDelta hσ hσ' hB hc
  obtain ⟨Nf, hNorm⟩ := assigned_frame_norm D Delta sigma B hD hDelta hσ hσ' hB
  obtain ⟨Nt, htent⟩ := tentpoint_time_interior D Delta sigma B hD hDelta hσ hσ' hB
  refine ⟨2 * (Co + Cd), max Ao Ad, by linarith, le_trans hAo (le_max_left _ _),
    max (max (max No Nd) (max Nf Nt)) 2, ?_⟩
  intro n p a hfix hN full P H s rho hL fam hfam hobs K hK φ hφ q hq
  intro b slopes
  have hNo : No ≤ p.N := le_trans (le_trans (le_max_left No Nd) (le_max_left _ (max Nf Nt)))
    (le_trans (le_max_left _ 2) hN)
  have hNd : Nd ≤ p.N := le_trans (le_trans (le_max_right No Nd) (le_max_left _ (max Nf Nt)))
    (le_trans (le_max_left _ 2) hN)
  have hNf : Nf ≤ p.N := le_trans (le_trans (le_max_left Nf Nt) (le_max_right (max No Nd) (max Nf Nt)))
    (le_trans (le_max_left _ 2) hN)
  have hNt : Nt ≤ p.N := le_trans (le_trans (le_max_right Nf Nt) (le_max_right (max No Nd) (max Nf Nt)))
    (le_trans (le_max_left _ 2) hN)
  have hN2 : 2 ≤ p.N := le_trans (le_max_right _ 2) hN
  have hb : ‖frameVec b‖ ≤ (p.N:ℝ)^(p.D+2) := hNorm p a hfix hNf full P H s rho hL fam hfam K hK
  have hL1 : 1 ≤ logScale p.N := one_le_logScale_of hN2
  have hL0 : 0 ≤ logScale p.N := le_trans zero_le_one hL1
  have hL' := hL
  unfold LongData at hL'
  have hsd : StressData p a := hL'.1
  have hH0 : 0 < H := speedScale_pos hL'.2.2.1
  obtain ⟨hκpos, -⟩ := frameKappa_le_radius p hsd.valid
  have hU : 0 < heightUnit K.scale := by unfold heightUnit; positivity
  have hIm : MeasurableSet (groupInterior p a H s fam K) := by
    unfold groupInterior; exact measurableSet_Icc
  have hG0 : ∀ x : Fin n, 0 ≤ groupLabelCost p a P H s fam K b φ x := fun x =>
    groupLabelCost_nonneg p a P H s fam K b φ hφ x hsd hH0 hIm hκpos.le hU
  have hanc := centre_anchor_label_w p a H s fam K q hq
  have hcomp := centre_companion_label_w p a H s fam K q hq
  have htimeTent := centre_tent_mem_w p a H s fam K q hq _ (centre_time_mem_centreTimes_w (fam.centre q))
  have htimeInt : (fam.centre q).time ∈ groupInterior p a H s fam K :=
    htent p a hfix hNt full H s rho hL fam hfam K hK _ htimeTent
  have hret := (hfam.2.1 q).2.1
  have hcc : ∀ x y : ℝ, x ≤ y → 0 ≤ x → True := fun _ _ _ _ => trivial
  -- the common bound for each of the two laws
  have hM : 0 ≤ Co + Cd := by linarith
  have hobsBound : ∀ t : ℝ, (fam.centre q).anchor ∈ groupLabels p a H s fam K →
      (((fam.centre q).anchor, t) ∈ groupTentPoints p a H s fam K) →
      ∫ v, width (groupSlopes p a P H s c fam K b φ) (spaceTimeVector 0 (projection P v))
          ∂(directionLaw p a H s t c (fam.centre q).anchor) ≤
        (Co + Cd) * logScale p.N ^ (max Ao Ad) * heightUnit K.scale *
          (groupLabelCost p a P H s fam K b φ (fam.centre q).anchor +
            groupLabelCost p a P H s fam K b φ (fam.centre q).companion) := by
    intro t hi ht
    have h0 := hObs p a hfix hNo full P H s rho hL fam hfam hobs K hK b hb φ hφ _ hi t ht
    have hpos : 0 ≤ Co * logScale p.N ^ Ao * heightUnit K.scale :=
      mul_nonneg (mul_nonneg hCo.le (Real.rpow_nonneg hL0 _)) hU.le
    have hm1 : Co * logScale p.N ^ Ao * heightUnit K.scale *
        groupLabelCost p a P H s fam K b φ (fam.centre q).anchor ≤
        Co * logScale p.N ^ Ao * heightUnit K.scale *
          (groupLabelCost p a P H s fam K b φ (fam.centre q).anchor +
            groupLabelCost p a P H s fam K b φ (fam.centre q).companion) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hG0 _)) hpos
    have hm2 := cost_mono_aux Co (Co + Cd) Ao (max Ao Ad) (logScale p.N) (heightUnit K.scale)
      (groupLabelCost p a P H s fam K b φ (fam.centre q).anchor +
        groupLabelCost p a P H s fam K b φ (fam.centre q).companion)
      (by linarith) hCo.le (le_max_left _ _) hL1 hU.le
      (add_nonneg (hG0 _) (hG0 _))
    exact le_trans h0 (le_trans hm1 hm2)
  have hdiracBound : ∀ t : ℝ, t ∈ groupInterior p a H s fam K →
      scaledR a H t (fam.centre q).anchor (fam.centre q).companion = rho →
      width (groupSlopes p a P H s c fam K b φ)
          (spaceTimeVector 0 (projection P (scaledN a H t (fam.centre q).anchor (fam.centre q).companion))) ≤
        (Co + Cd) * logScale p.N ^ (max Ao Ad) * heightUnit K.scale *
          (groupLabelCost p a P H s fam K b φ (fam.centre q).anchor +
            groupLabelCost p a P H s fam K b φ (fam.centre q).companion) := by
    intro t ht hsc
    have h0 := hDir p a hfix hNd full P H s rho hL fam hfam hobs K hK b hb φ hφ _ hanc _ hcomp t ht hsc
    exact le_trans h0 (cost_mono_aux Cd (Co + Cd) Ad (max Ao Ad) (logScale p.N) (heightUnit K.scale)
      (groupLabelCost p a P H s fam K b φ (fam.centre q).anchor +
        groupLabelCost p a P H s fam K b φ (fam.centre q).companion)
      (by linarith) hCd.le (le_max_right _ _) hL1 hU.le (add_nonneg (hG0 _) (hG0 _)))
  -- incoming law
  have hin : incidentWidth P slopes (incomingLaw p a H s c (fam.centre q)) ≤
      (Co + Cd) * logScale p.N ^ (max Ao Ad) * heightUnit K.scale *
        (groupLabelCost p a P H s fam K b φ (fam.centre q).anchor +
          groupLabelCost p a P H s fam K b φ (fam.centre q).companion) := by
    rcases hprev : (fam.centre q).previous with _ | t
    · have htime := centre_time_of_none_w p a H s rho fam hfam q hprev
      have hin_eq : incomingLaw p a H s c (fam.centre q) =
          Measure.dirac (scaledN a H (fam.centre q).passage.1 (fam.centre q).anchor (fam.centre q).companion) := by
        unfold incomingLaw
        rw [hprev]
      have hsc : scaledR a H (fam.centre q).passage.1 (fam.centre q).anchor (fam.centre q).companion = rho := by
        obtain ⟨⟨-, -, -, hr1, -, -, -⟩, -⟩ := (hfam.2.1 q).2.1
        exact hr1
      unfold incidentWidth
      rw [hin_eq, integral_dirac, ← htime]
      exact hdiracBound _ htimeInt (by rw [htime]; exact hsc)
    · have hin_eq : incomingLaw p a H s c (fam.centre q) = directionLaw p a H s t c (fam.centre q).anchor := by
        unfold incomingLaw
        rw [hprev]
      unfold incidentWidth
      rw [hin_eq]
      exact hobsBound t hanc (centre_tent_mem_w p a H s fam K q hq t (by simp [centreTimes, hprev]))
  -- outgoing law
  have hout : incidentWidth P slopes (outgoingLaw p a H s c (fam.centre q)) ≤
      (Co + Cd) * logScale p.N ^ (max Ao Ad) * heightUnit K.scale *
        (groupLabelCost p a P H s fam K b φ (fam.centre q).anchor +
          groupLabelCost p a P H s fam K b φ (fam.centre q).companion) := by
    unfold outgoingLaw
    unfold incidentWidth
    split_ifs with hte
    · have hsc : scaledR a H (fam.centre q).time (fam.centre q).anchor (fam.centre q).companion = rho := by
        obtain ⟨⟨-, -, -, -, hr2, -, -⟩, -⟩ := (hfam.2.1 q).2.1
        rw [hte]
        exact hr2
      rw [integral_dirac, ← hte]
      exact hdiracBound _ htimeInt hsc
    · exact hobsBound _ hanc htimeTent
  calc _ ≤ (Co + Cd) * logScale p.N ^ (max Ao Ad) * heightUnit K.scale *
          (groupLabelCost p a P H s fam K b φ (fam.centre q).anchor +
            groupLabelCost p a P H s fam K b φ (fam.centre q).companion) +
        (Co + Cd) * logScale p.N ^ (max Ao Ad) * heightUnit K.scale *
          (groupLabelCost p a P H s fam K b φ (fam.centre q).anchor +
            groupLabelCost p a P H s fam K b φ (fam.centre q).companion) := add_le_add hin hout
    _ = _ := by ring
end RepulsiveChaos
