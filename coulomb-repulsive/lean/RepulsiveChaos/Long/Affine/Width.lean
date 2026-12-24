module
public import RepulsiveChaos.Long.Affine.Defs
public import RepulsiveChaos.Infra.Convex.Widths
public import RepulsiveChaos.Long.Affine.GapGroup
public import RepulsiveChaos.Fast.Metric.TrimAffine

@[expose] public section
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

end RepulsiveChaos
