module

public import RieszChaos.ProofsB.SwiScale

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos

/-- The coarse radius `b` is positive. -/
theorem swi_signB_pos (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) : 0 < signB row N :=
  lengthScale_pos _ hN

/-- Line derivative of the radius `B_l(W)` in the direction `u`, with the bound
`|∂_u B_l(W)| ≤ p B_l(W) |u| / ρ_l(W)` (TeX 1508–1514, using `ρ ≥ U/√(1+U²)`). -/
theorem swi_radius_line_deriv (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) {lval : ℝ}
    (hl : 0 < lval) (hθ1 : predictionTheta row N lval ≤ 1) (W u : Pos) :
    ∃ D : ℝ, HasDerivAt (fun t : ℝ => predictionRadius row N lval (W + t • u)) D 0 ∧
      |D| ≤ |predictionP row| * predictionRadius row N lval W * ‖u‖ /
        predictionRho row N lval W := by
  set θ := predictionTheta row N lval with hθdef
  have hθ0 : 0 ≤ θ := (predictionTheta_pos row hN hl).le
  set U := ‖W‖ with hUdef
  have hU0 : 0 ≤ U := norm_nonneg W
  have hNd : ∀ t : ℝ, ‖W + t • u‖ ^ 2 = U ^ 2 + 2 * t * ⟪W, u⟫_ℝ + t ^ 2 * ‖u‖ ^ 2 :=
    fun t => swi_norm_add_smul_sq W u t
  have hN' : HasDerivAt (fun t : ℝ => ‖W + t • u‖ ^ 2) (2 * ⟪W, u⟫_ℝ) 0 := by
    have hfun : (fun t : ℝ => ‖W + t • u‖ ^ 2) =
        fun t : ℝ => U ^ 2 + 2 * t * ⟪W, u⟫_ℝ + t ^ 2 * ‖u‖ ^ 2 := funext hNd
    rw [hfun]
    have h1 := ((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const ⟪W, u⟫_ℝ
    have h2 := (hasDerivAt_pow 2 (0 : ℝ)).mul_const (‖u‖ ^ 2)
    have h3 : HasDerivAt (fun t : ℝ => U ^ 2 + 2 * t * ⟪W, u⟫_ℝ + t ^ 2 * ‖u‖ ^ 2)
        (0 + 2 * 1 * ⟪W, u⟫_ℝ + ((2 : ℕ) : ℝ) * (0 : ℝ) ^ (2 - 1) * ‖u‖ ^ 2) 0 :=
      ((hasDerivAt_const (0 : ℝ) (U ^ 2)).add h1).add h2
    exact h3.congr_deriv (by simp)
  have hden : ∀ t : ℝ, 1 + ‖W + t • u‖ ^ 2 ≠ 0 := fun t => by positivity
  have hg : HasDerivAt (fun t : ℝ => (θ ^ 2 + ‖W + t • u‖ ^ 2) / (1 + ‖W + t • u‖ ^ 2))
      ((2 * ⟪W, u⟫_ℝ) * (1 - θ ^ 2) / (1 + U ^ 2) ^ 2) 0 := by
    have hc : HasDerivAt (fun t : ℝ => θ ^ 2 + ‖W + t • u‖ ^ 2) (2 * ⟪W, u⟫_ℝ) 0 :=
      hN'.const_add _
    have hd : HasDerivAt (fun t : ℝ => 1 + ‖W + t • u‖ ^ 2) (2 * ⟪W, u⟫_ℝ) 0 :=
      hN'.const_add _
    have := hc.div hd (by simpa using hden 0)
    convert this using 1
    simp only [zero_smul, add_zero]
    field_simp
    ring
  have hr0 : 0 < predictionRho row N lval W := predictionRho_pos row N lval W (predictionTheta_pos row hN hl)
  have hρ : HasDerivAt (fun t : ℝ => predictionRho row N lval (W + t • u))
      (((2 * ⟪W, u⟫_ℝ) * (1 - θ ^ 2) / (1 + U ^ 2) ^ 2) / (2 * predictionRho row N lval W)) 0 := by
    have hg0 : (θ ^ 2 + ‖W + (0:ℝ) • u‖ ^ 2) / (1 + ‖W + (0:ℝ) • u‖ ^ 2) ≠ 0 := by
      simp only [zero_smul, add_zero]
      have : (θ ^ 2 + U ^ 2) / (1 + U ^ 2) = predictionRho row N lval W ^ 2 := by
        unfold predictionRho
        rw [Real.sq_sqrt (by positivity)]
      rw [this]; positivity
    have := hg.sqrt hg0
    convert this using 1
    · simp [predictionRho, hθdef]
    · simp only [zero_smul, add_zero]
      unfold predictionRho
      rfl
  refine ⟨_, (hρ.rpow_const (Or.inl (by simpa using hr0.ne'))).const_mul lval, ?_⟩
  simp only [zero_smul, add_zero]
  set ρ0 := predictionRho row N lval W with hρ0
  set p := predictionP row with hp
  set B := predictionRadius row N lval W with hBdef
  have hBeq : B = lval * ρ0 ^ (-p) := rfl
  have hr2 : ρ0 ^ 2 = (θ ^ 2 + U ^ 2) / (1 + U ^ 2) := by
    rw [hρ0]; unfold predictionRho
    exact Real.sq_sqrt (by positivity)
  have hsq : ρ0 ^ 2 * (1 + U ^ 2) = θ ^ 2 + U ^ 2 := by
    rw [hr2]; field_simp
  have hX : U ^ 2 ≤ ((1 + U ^ 2) ^ 2 * ρ0) ^ 2 := by
    have e : ((1 + U ^ 2) ^ 2 * ρ0) ^ 2 = (1 + U ^ 2) ^ 3 * (θ ^ 2 + U ^ 2) := by
      rw [← hsq]; ring
    have hA : 1 ≤ (1 + U ^ 2) ^ 3 := one_le_pow₀ (by nlinarith [sq_nonneg U])
    have hB2 : θ ^ 2 + U ^ 2 ≤ (1 + U ^ 2) ^ 3 * (θ ^ 2 + U ^ 2) :=
      le_mul_of_one_le_left (by positivity) hA
    rw [e]; nlinarith [sq_nonneg θ]
  have hkey : U ≤ (1 + U ^ 2) ^ 2 * ρ0 := by
    have hpos : 0 ≤ (1 + U ^ 2) ^ 2 * ρ0 := by positivity
    nlinarith [hX, hpos]
  have hgbound : |(2 * ⟪W, u⟫_ℝ) * (1 - θ ^ 2) / (1 + U ^ 2) ^ 2| ≤ 2 * ρ0 * ‖u‖ := by
    have hi : |⟪W, u⟫_ℝ| ≤ U * ‖u‖ := abs_real_inner_le_norm W u
    have h1t : |1 - θ ^ 2| ≤ 1 := by
      rw [abs_le]; constructor <;> nlinarith
    have hq : U / (1 + U ^ 2) ^ 2 ≤ ρ0 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    rw [abs_div, abs_mul, abs_of_pos (by positivity : (0:ℝ) < (1 + U ^ 2) ^ 2),
      abs_mul, abs_two]
    have h3 : |⟪W, u⟫_ℝ| * |1 - θ ^ 2| ≤ U * ‖u‖ := by
      calc |⟪W, u⟫_ℝ| * |1 - θ ^ 2| ≤ |⟪W, u⟫_ℝ| * 1 :=
            mul_le_mul_of_nonneg_left h1t (abs_nonneg _)
        _ ≤ U * ‖u‖ := by linarith
    have h4 : 2 * (|⟪W, u⟫_ℝ| * |1 - θ ^ 2|) / (1 + U ^ 2) ^ 2 ≤ 2 * ρ0 * ‖u‖ := by
      rw [div_le_iff₀ (by positivity)]
      have : U * ‖u‖ ≤ ρ0 * ‖u‖ * (1 + U ^ 2) ^ 2 := by
        have := mul_le_mul_of_nonneg_right hq (norm_nonneg u)
        have hq' : U ≤ ρ0 * (1 + U ^ 2) ^ 2 := by
          rw [div_le_iff₀ (by positivity)] at hq; linarith
        nlinarith [norm_nonneg u]
      nlinarith
    have h5 : 2 * |⟪W, u⟫_ℝ| * |1 - θ ^ 2| / (1 + U ^ 2) ^ 2 =
        2 * (|⟪W, u⟫_ℝ| * |1 - θ ^ 2|) / (1 + U ^ 2) ^ 2 := by ring
    rw [h5]
    exact h4
  set G := (2 * ⟪W, u⟫_ℝ) * (1 - θ ^ 2) / (1 + U ^ 2) ^ 2 with hGdef
  have hBpos : 0 < B := predictionRadius_pos row hN hl W
  have hrw : ρ0 ^ (-p - 1) = ρ0 ^ (-p) / ρ0 := Real.rpow_sub_one hr0.ne' (-p)
  rw [hrw]
  have key : lval * (G / (2 * ρ0) * (-p) * (ρ0 ^ (-p) / ρ0)) =
      -(p * B * (G / (2 * ρ0 ^ 2))) := by
    rw [hBeq]; field_simp
  rw [key, abs_neg, abs_mul, abs_mul, abs_of_pos hBpos, abs_div, abs_mul, abs_two,
    abs_of_pos (by positivity : (0:ℝ) < ρ0 ^ 2)]
  have hG : |G| / (2 * ρ0 ^ 2) ≤ ‖u‖ / ρ0 := by
    rw [div_le_div_iff₀ (by positivity) hr0]
    nlinarith [hgbound, hr0]
  calc |p| * B * (|G| / (2 * ρ0 ^ 2)) ≤ |p| * B * (‖u‖ / ρ0) :=
        mul_le_mul_of_nonneg_left hG (by positivity)
    _ = |p| * B * ‖u‖ / ρ0 := by ring

/-- The squared norm `‖a + t v‖²` has derivative `2⟪a, v⟫` at `t = 0`. -/
theorem swi_norm_sq_line_deriv (a v : Pos) :
    HasDerivAt (fun t : ℝ => ‖a + t • v‖ ^ 2) (2 * ⟪a, v⟫_ℝ) 0 := by
  have hfun : (fun t : ℝ => ‖a + t • v‖ ^ 2) =
      fun t : ℝ => ‖a‖ ^ 2 + 2 * t * ⟪a, v⟫_ℝ + t ^ 2 * ‖v‖ ^ 2 :=
    funext fun t => swi_norm_add_smul_sq a v t
  rw [hfun]
  have h1 := ((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const ⟪a, v⟫_ℝ
  have h2 := (hasDerivAt_pow 2 (0 : ℝ)).mul_const (‖v‖ ^ 2)
  have h3 : HasDerivAt (fun t : ℝ => ‖a‖ ^ 2 + 2 * t * ⟪a, v⟫_ℝ + t ^ 2 * ‖v‖ ^ 2)
      (0 + 2 * 1 * ⟪a, v⟫_ℝ + ((2 : ℕ) : ℝ) * (0 : ℝ) ^ (2 - 1) * ‖v‖ ^ 2) 0 :=
    ((hasDerivAt_const (0 : ℝ) (‖a‖ ^ 2)).add h1).add h2
  exact h3.congr_deriv (by simp)

/-- The switch minimum is at most the quadratic at any `τ`. -/
theorem swi_minimum_le_quadratic (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) (Y W : Pos) (τ : ℝ) :
    switchMinimum row N Y W ≤ switchQuadratic row N Y W τ :=
  swi_minimiser_le row hN Y W τ

/-- Envelope principle along a velocity line: the derivative of the switch minimum in the
direction `u` is `∂_W G(τ*)(u)`, and it is bounded by
`2|τ*||e||u|/B² + 2|p||e|²|u|/(ρB²)` with `e = Y + τ* W` (TeX 1505–1514). -/
theorem swi_minimum_line_deriv_W (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N)
    (hθ1 : predictionTheta row N (signB row N) ≤ 1) (Y W u : Pos) :
    ∃ D : ℝ, HasDerivAt (fun t : ℝ => switchMinimum row N Y (W + t • u)) D 0 ∧
      |D| ≤ 2 * |switchMinimizer row N Y W| * ‖Y + switchMinimizer row N Y W • W‖ * ‖u‖ /
          predictionRadius row N (signB row N) W ^ 2 +
        2 * |predictionP row| * ‖Y + switchMinimizer row N Y W • W‖ ^ 2 * ‖u‖ /
          (predictionRho row N (signB row N) W * predictionRadius row N (signB row N) W ^ 2) := by
  have hl : 0 < signB row N := swi_signB_pos row hN
  set τ0 := switchMinimizer row N Y W with hτ0
  set e := Y + τ0 • W with he
  obtain ⟨DB, hDB, hDBb⟩ := swi_radius_line_deriv row hN hl hθ1 W u
  set B := predictionRadius row N (signB row N) W with hBdef
  set ρ := predictionRho row N (signB row N) W with hρdef
  have hBpos : 0 < B := predictionRadius_pos row hN hl W
  have hm : 0 < signm row N := lengthScale_pos _ hN
  -- the quadratic with the minimiser frozen
  have hH : HasDerivAt (fun t : ℝ => ‖Y + τ0 • (W + t • u)‖ ^ 2 /
      predictionRadius row N (signB row N) (W + t • u) ^ 2 + τ0 ^ 2 / signm row N ^ 2)
      ((2 * ⟪e, τ0 • u⟫_ℝ * B ^ 2 - ‖e‖ ^ 2 * (2 * B * DB)) / (B ^ 2) ^ 2) 0 := by
    have hn : HasDerivAt (fun t : ℝ => ‖Y + τ0 • (W + t • u)‖ ^ 2) (2 * ⟪e, τ0 • u⟫_ℝ) 0 := by
      have hfun : (fun t : ℝ => ‖Y + τ0 • (W + t • u)‖ ^ 2) =
          fun t : ℝ => ‖e + t • (τ0 • u)‖ ^ 2 := by
        funext t
        congr 2
        rw [he]; module
      rw [hfun]
      exact swi_norm_sq_line_deriv e (τ0 • u)
    have hb : HasDerivAt (fun t : ℝ => predictionRadius row N (signB row N) (W + t • u) ^ 2)
        (2 * B * DB) 0 := by
      have := hDB.pow 2
      convert this using 1
      simp [hBdef]
    have hd := (hn.div hb (by simpa [hBdef] using hBpos.ne')).add_const (τ0 ^ 2 / signm row N ^ 2)
    convert hd using 1
    simp only [zero_smul, add_zero]
    rw [← he]
  have hc := swi_minimum_contDiff row hN
  have hline : HasDerivAt (fun t : ℝ => ((Y, W + t • u) : Pos × Pos)) ((0 : Pos), u) 0 := by
    have h2 : HasDerivAt (fun t : ℝ => W + t • u) u 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add W
    exact (hasDerivAt_const (0 : ℝ) Y).prodMk h2
  have hGd : HasFDerivAt (fun q : Pos × Pos => switchMinimum row N q.1 q.2)
      (fderiv ℝ (fun q : Pos × Pos => switchMinimum row N q.1 q.2) (Y, W))
      (Y, W + (0 : ℝ) • u) := by
    rw [show (Y, W + (0 : ℝ) • u) = (Y, W) by simp]
    exact (hc.differentiable (by simp)) (Y, W) |>.hasFDerivAt
  have hFd := hGd.comp_hasDerivAt 0 hline
  have hle : ∀ t : ℝ, switchMinimum row N Y (W + t • u) ≤
      ‖Y + τ0 • (W + t • u)‖ ^ 2 / predictionRadius row N (signB row N) (W + t • u) ^ 2 +
        τ0 ^ 2 / signm row N ^ 2 :=
    fun t => swi_minimum_le_quadratic row hN Y (W + t • u) τ0
  have h0 : switchMinimum row N Y (W + (0 : ℝ) • u) =
      ‖Y + τ0 • (W + (0 : ℝ) • u)‖ ^ 2 / predictionRadius row N (signB row N) (W + (0 : ℝ) • u) ^ 2 +
        τ0 ^ 2 / signm row N ^ 2 := by
    simp only [zero_smul, add_zero]
    rfl
  have hmax : IsLocalMax (fun t : ℝ => switchMinimum row N Y (W + t • u) -
      (‖Y + τ0 • (W + t • u)‖ ^ 2 / predictionRadius row N (signB row N) (W + t • u) ^ 2 +
        τ0 ^ 2 / signm row N ^ 2)) 0 := by
    refine Filter.Eventually.of_forall (fun t => ?_)
    have := hle t
    simp only
    linarith [h0]
  have hsub := hmax.hasDerivAt_eq_zero (hFd.sub hH)
  have hFD : HasDerivAt (fun t : ℝ => switchMinimum row N Y (W + t • u))
      ((2 * ⟪e, τ0 • u⟫_ℝ * B ^ 2 - ‖e‖ ^ 2 * (2 * B * DB)) / (B ^ 2) ^ 2) 0 :=
    hFd.congr_deriv (by linarith)
  refine ⟨_, hFD, ?_⟩
  have hDform : (2 * ⟪e, τ0 • u⟫_ℝ * B ^ 2 - ‖e‖ ^ 2 * (2 * B * DB)) / (B ^ 2) ^ 2 =
      2 * τ0 * ⟪e, u⟫_ℝ / B ^ 2 - 2 * ‖e‖ ^ 2 * DB / B ^ 3 := by
    rw [real_inner_smul_right]
    field_simp
  rw [hDform]
  have hB2 : (0 : ℝ) < B ^ 2 := by positivity
  have hB3 : (0 : ℝ) < B ^ 3 := by positivity
  have hρpos : 0 < ρ := predictionRho_pos row N _ W (predictionTheta_pos row hN hl)
  have t1 : |2 * τ0 * ⟪e, u⟫_ℝ / B ^ 2| ≤ 2 * |τ0| * ‖e‖ * ‖u‖ / B ^ 2 := by
    calc |2 * τ0 * ⟪e, u⟫_ℝ / B ^ 2| = 2 * |τ0| * |⟪e, u⟫_ℝ| / B ^ 2 := by
          rw [abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_of_pos hB2]
      _ ≤ 2 * |τ0| * (‖e‖ * ‖u‖) / B ^ 2 := by
          gcongr
          exact abs_real_inner_le_norm e u
      _ = 2 * |τ0| * ‖e‖ * ‖u‖ / B ^ 2 := by ring
  have t2 : |2 * ‖e‖ ^ 2 * DB / B ^ 3| ≤ 2 * |predictionP row| * ‖e‖ ^ 2 * ‖u‖ / (ρ * B ^ 2) := by
    calc |2 * ‖e‖ ^ 2 * DB / B ^ 3| = 2 * ‖e‖ ^ 2 * |DB| / B ^ 3 := by
          rw [abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖e‖ ^ 2), abs_of_pos hB3]
      _ ≤ 2 * ‖e‖ ^ 2 * (|predictionP row| * B * ‖u‖ / ρ) / B ^ 3 := by
          gcongr
      _ = 2 * |predictionP row| * ‖e‖ ^ 2 * ‖u‖ / (ρ * B ^ 2) := by
          field_simp
  have hsplit := abs_sub (2 * τ0 * ⟪e, u⟫_ℝ / B ^ 2) (2 * ‖e‖ ^ 2 * DB / B ^ 3)
  linarith [t1, t2, hsplit]

end RieszChaos.ProofsB
