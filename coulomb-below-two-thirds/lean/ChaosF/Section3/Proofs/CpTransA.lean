module

public import ChaosF.Section3.Proofs.CpTest

/-! # Part F, Section 3: transport of one term of the test function (FILE CpTransA, prefix `cp_`)

For one box `e` of one slab, with frozen sources `Xf, Vf : ℝ → Pos`, the term
`cp_term(u,x,v) = be(u,x,v) ⟪G_ε(x − X u), J_U(v − V u)⟫` is differentiated along the
characteristic `τ ↦ (u+τ, x+τ v, v)`. The weight is invariant along it, so
`(∂_u + v·∇_x) be = 0`, and the derivative is
`be · (⟪DG(x−X)(v−X'), J(v−V)⟫ + ⟪G(x−X), DJ(v−V)(−V')⟫)`.
Writing `z = v − V`, `y = x − X`, `e₁ = X' − V`, the first part is bounded below by
`(1/4) ‖z‖² mx_c U z/(ε+‖y‖)` when `16 Lg ‖e₁‖ ≤ ‖z‖`, `Lg = 1 + log(1+‖y‖/ε)`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF MeasureTheory Set Classical Filter Topology

/-- One term of `cp_g` with frozen sources `Xf, Vf` of a box `e` of a slab `(a, w, σ)`. -/
noncomputable def cp_term (ε U a w σ : ℝ) (e : cp_Lat) (Xf Vf : ℝ → Pos) (u : ℝ) (x v : Pos) : ℝ :=
  cp_be a w σ u e x v * inner ℝ (mx_G ε (x - Xf u)) (mx_J U (v - Vf u))

/-- The weight is invariant along the characteristic `(u+τ, x+τ v, v)`: `(∂_u + v·∇_x) be = 0`. -/
lemma cp_be_char (a w σ u τ : ℝ) (e : cp_Lat) (x v : Pos) :
    cp_be a w σ (u + τ) e (x + τ • v) v = cp_be a w σ u e x v := by
  unfold cp_be
  have h : (a * w)⁻¹ • (x + τ • v - (u + τ - σ) • v) = (a * w)⁻¹ • (x - (u - σ) • v) := by
    congr 1
    module
  rw [h]

/-- The derivative of one term along the characteristic. -/
lemma cp_term_char_hasDerivAt {ε U a w σ : ℝ} (hε : 0 < ε) (hU : U ≠ 0) (e : cp_Lat)
    {Xf Vf : ℝ → Pos} {u : ℝ} {Xd Vd : Pos} (hX : HasDerivAt Xf Xd u) (hV : HasDerivAt Vf Vd u)
    (x v : Pos) :
    HasDerivAt (fun τ : ℝ => cp_term ε U a w σ e Xf Vf (u + τ) (x + τ • v) v)
      (cp_be a w σ u e x v * (inner ℝ (mx_G ε (x - Xf u)) (fderiv ℝ (mx_J U) (v - Vf u) (-Vd))
        + inner ℝ (fderiv ℝ (mx_G ε) (x - Xf u) (v - Xd)) (mx_J U (v - Vf u)))) 0 := by
  have hX0 : HasDerivAt Xf Xd (u + 0) := by rwa [add_zero]
  have hV0 : HasDerivAt Vf Vd (u + 0) := by rwa [add_zero]
  have hXt : HasDerivAt (fun τ : ℝ => Xf (u + τ)) Xd 0 := HasDerivAt.comp_const_add u 0 hX0
  have hVt : HasDerivAt (fun τ : ℝ => Vf (u + τ)) Vd 0 := HasDerivAt.comp_const_add u 0 hV0
  have hline : HasDerivAt (fun τ : ℝ => x + τ • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hY : HasDerivAt (fun τ : ℝ => x + τ • v - Xf (u + τ)) (v - Xd) 0 := hline.sub hXt
  have hZ : HasDerivAt (fun τ : ℝ => v - Vf (u + τ)) (0 - Vd) 0 :=
    (hasDerivAt_const (0 : ℝ) v).sub hVt
  have hGd : HasFDerivAt (mx_G ε) (fderiv ℝ (mx_G ε) (x - Xf u))
      (x + (0 : ℝ) • v - Xf (u + 0)) := by
    simp only [zero_smul, add_zero]
    exact (mx_G_differentiableAt hε _).hasFDerivAt
  have hJd : HasFDerivAt (mx_J U) (fderiv ℝ (mx_J U) (v - Vf u)) (v - Vf (u + 0)) := by
    simp only [add_zero]
    exact ((mx_J_contDiff hU).differentiable (by simp)).differentiableAt.hasFDerivAt
  have hA := hGd.comp_hasDerivAt (0 : ℝ) hY
  have hB := hJd.comp_hasDerivAt (0 : ℝ) hZ
  have hin := (HasDerivAt.inner ℝ hA hB).const_mul (cp_be a w σ u e x v)
  have hfun : (fun τ : ℝ => cp_term ε U a w σ e Xf Vf (u + τ) (x + τ • v) v) =
      fun τ : ℝ => cp_be a w σ u e x v * inner ℝ (mx_G ε (x + τ • v - Xf (u + τ)))
        (mx_J U (v - Vf (u + τ))) := by
    funext τ
    unfold cp_term
    rw [cp_be_char]
  rw [hfun]
  refine HasDerivAt.congr_deriv hin ?_
  have e1 : x + (0 : ℝ) • v - Xf (u + 0) = x - Xf u := by simp
  have e2 : v - Vf (u + 0) = v - Vf u := by simp
  dsimp only [Function.comp]
  rw [e1, e2, zero_sub]

/-- Bound on the `DJ` operator: `‖DJ(z) w‖ ≤ 3 c ‖w‖` with `c = mx_c U z`. -/
lemma cp_DJ_bound {U : ℝ} (hU : U ≠ 0) (z w : Pos) :
    ‖fderiv ℝ (mx_J U) z w‖ ≤ 3 * mx_c U z * ‖w‖ := by
  have hc0 : 0 ≤ mx_c U z := by unfold mx_c; positivity
  have hcz : mx_c U z * ‖z‖ ^ 2 ≤ 1 := by
    unfold mx_c
    rw [inv_mul_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg U]
  rw [mx_DJ hU z w]
  refine (norm_sub_le _ _).trans ?_
  have h1 : ‖mx_c U z • w‖ = mx_c U z * ‖w‖ := by
    rw [norm_smul, Real.norm_of_nonneg hc0]
  have h2 : ‖(2 * mx_c U z ^ 2 * inner ℝ z w) • z‖ ≤ 2 * mx_c U z ^ 2 * ‖z‖ * ‖w‖ * ‖z‖ := by
    rw [norm_smul]
    have hi : |inner ℝ z w| ≤ ‖z‖ * ‖w‖ := abs_real_inner_le_norm z w
    have hk : 0 ≤ 2 * mx_c U z ^ 2 := by positivity
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hk]
    nlinarith [norm_nonneg z, norm_nonneg w, mul_le_mul_of_nonneg_left hi hk, hk]
  rw [h1]
  have h3 : 2 * mx_c U z ^ 2 * ‖z‖ * ‖w‖ * ‖z‖ = 2 * (mx_c U z * ‖z‖ ^ 2) * mx_c U z * ‖w‖ := by
    ring
  have h4 : 2 * (mx_c U z * ‖z‖ ^ 2) * mx_c U z * ‖w‖ ≤ 2 * mx_c U z * ‖w‖ := by
    have hw0 : 0 ≤ mx_c U z * ‖w‖ := mul_nonneg hc0 (norm_nonneg w)
    nlinarith [mul_le_mul_of_nonneg_right hcz hw0]
  linarith

/-- The explicit lower bound of `DG` on a vector: `‖z‖²/(2(ε+‖y‖)) ≤ ⟪DG(y) z, z⟫`. -/
lemma cp_DG_lower {ε : ℝ} (hε : 0 < ε) (y z : Pos) :
    ‖z‖ ^ 2 / (2 * (ε + ‖y‖)) ≤ inner ℝ (fderiv ℝ (mx_G ε) y z) z := by
  refine le_trans ?_ (mx_quad hε y z)
  have hρle := mx_rho_le hε y
  have hρ := mx_rho_pos hε y
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  linarith [norm_nonneg y]

/-- Lower bound of the bracket `⟪G(y), DJ(z)(−V')⟫ + ⟪DG(y)(z−e₁), J(z)⟫`, with `Lg = 1 + log(1+|y|/ε)`:
the main term `(1/4)|z|² mx_c U z/(ε+|y|)` minus an error `3 Vb Lg/U²`. -/
lemma cp_bracket_lower {ε U Vb : ℝ} (hε : 0 < ε) (hU : 0 < U) (y z e1 Vd : Pos)
    (hVd : ‖Vd‖ ≤ Vb)
    (hsmall : 16 * (1 + Real.log (1 + ‖y‖ / ε)) * ‖e1‖ ≤ ‖z‖) :
    (1 / 4) * ‖z‖ ^ 2 * mx_c U z / (ε + ‖y‖) - 3 * Vb * (1 + Real.log (1 + ‖y‖ / ε)) / U ^ 2 ≤
      inner ℝ (mx_G ε y) (fderiv ℝ (mx_J U) z (-Vd))
        + inner ℝ (fderiv ℝ (mx_G ε) y (z - e1)) (mx_J U z) := by
  set Lg := 1 + Real.log (1 + ‖y‖ / ε) with hLg
  set D := ε + ‖y‖ with hD
  have hD0 : 0 < D := by positivity
  have hLg0 : 0 ≤ Lg := by
    have h1 : 0 ≤ ‖y‖ / ε := by positivity
    have := Real.log_nonneg (show (1 : ℝ) ≤ 1 + ‖y‖ / ε by linarith)
    linarith
  set c := mx_c U z with hc
  have hc0 : 0 ≤ c := by rw [hc]; unfold mx_c; positivity
  have hcU : c ≤ 1 / U ^ 2 := by
    rw [hc]; unfold mx_c
    rw [div_eq_mul_inv, one_mul]
    apply inv_anti₀ (by positivity)
    nlinarith [norm_nonneg z]
  have hGy : ‖mx_G ε y‖ ≤ Lg := by
    have hρ := mx_rho_pos hε y
    refine (mx_G_norm hε y).trans ?_
    exact mx_log_le hε (norm_nonneg y) hρ.le (mx_rho_le hε y)
  have hDG : ‖fderiv ℝ (mx_G ε) y‖ ≤ 4 * Lg / D := mx_DG_upper_aux hε y
  -- the first part
  have hT1 : inner ℝ (fderiv ℝ (mx_G ε) y (z - e1)) (mx_J U z)
      = c * (inner ℝ (fderiv ℝ (mx_G ε) y z) z - inner ℝ (fderiv ℝ (mx_G ε) y e1) z) := by
    rw [hc]; unfold mx_J
    simp only [map_sub, inner_sub_left, real_inner_smul_right]
    ring
  have hpos : ‖z‖ ^ 2 / (2 * D) ≤ inner ℝ (fderiv ℝ (mx_G ε) y z) z := cp_DG_lower hε y z
  have hE : |inner ℝ (fderiv ℝ (mx_G ε) y e1) z| ≤ ‖z‖ ^ 2 / (4 * D) := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    have h1 : ‖fderiv ℝ (mx_G ε) y e1‖ ≤ 4 * Lg / D * ‖e1‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hDG (norm_nonneg _))
    have h2 : 4 * Lg * ‖e1‖ * ‖z‖ ≤ ‖z‖ ^ 2 / 4 := by
      nlinarith [mul_le_mul_of_nonneg_right hsmall (norm_nonneg z)]
    calc ‖fderiv ℝ (mx_G ε) y e1‖ * ‖z‖ ≤ (4 * Lg / D * ‖e1‖) * ‖z‖ :=
          mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ = (4 * Lg * ‖e1‖ * ‖z‖) / D := by ring
      _ ≤ (‖z‖ ^ 2 / 4) / D := div_le_div_of_nonneg_right h2 hD0.le
      _ = ‖z‖ ^ 2 / (4 * D) := by ring
  have hmain : c * (‖z‖ ^ 2 / (4 * D)) ≤ c * (inner ℝ (fderiv ℝ (mx_G ε) y z) z
      - inner ℝ (fderiv ℝ (mx_G ε) y e1) z) := by
    apply mul_le_mul_of_nonneg_left _ hc0
    have := (abs_le.1 hE).2
    have h3 : ‖z‖ ^ 2 / (2 * D) = 2 * (‖z‖ ^ 2 / (4 * D)) := by field_simp; ring
    linarith
  have hT1' : c * (‖z‖ ^ 2 / (4 * D)) = (1 / 4) * ‖z‖ ^ 2 * c / D := by
    field_simp
  -- the second part
  have hDJ : ‖fderiv ℝ (mx_J U) z (-Vd)‖ ≤ 3 * c * Vb := by
    refine (cp_DJ_bound hU.ne' z (-Vd)).trans ?_
    rw [norm_neg]
    have := mul_le_mul_of_nonneg_left hVd (by positivity : (0:ℝ) ≤ 3 * c)
    linarith
  have hT2 : -(Lg * (3 * c * Vb)) ≤ inner ℝ (mx_G ε y) (fderiv ℝ (mx_J U) z (-Vd)) := by
    have h := abs_real_inner_le_norm (mx_G ε y) (fderiv ℝ (mx_J U) z (-Vd))
    have h' : ‖mx_G ε y‖ * ‖fderiv ℝ (mx_J U) z (-Vd)‖ ≤ Lg * (3 * c * Vb) :=
      mul_le_mul hGy hDJ (norm_nonneg _) hLg0
    linarith [neg_abs_le (inner ℝ (mx_G ε y) (fderiv ℝ (mx_J U) z (-Vd)))]
  have hVb0 : 0 ≤ Vb := (norm_nonneg Vd).trans hVd
  have hT2' : Lg * (3 * c * Vb) ≤ 3 * Vb * Lg / U ^ 2 := by
    have h4 : Lg * (3 * c * Vb) = 3 * Vb * Lg * c := by ring
    rw [h4]
    have h5 : 3 * Vb * Lg * c ≤ 3 * Vb * Lg * (1 / U ^ 2) :=
      mul_le_mul_of_nonneg_left hcU (by positivity)
    have h6 : 3 * Vb * Lg * (1 / U ^ 2) = 3 * Vb * Lg / U ^ 2 := by ring
    linarith
  rw [hT1]
  linarith

/-- **Transport of one term** (general lower bound). With `y = x − X u`, `z = v − V u`,
`Lg = 1 + log(1+|y|/ε)` and `e₁ = X' u − V u`: if `16 Lg |e₁| ≤ |z|` and `|V'| ≤ Vb`, the derivative
along the characteristic satisfies
`be·((1/4)|z|² mx_c U z/(ε+|y|) − 3 Vb Lg/U²) ≤ be·(⟪DG(y)(v−X'), J z⟫ + ⟪G(y), DJ(z)(−V')⟫)`. -/
theorem cp_term_transport_lower {ε U a w σ Vb : ℝ} (hε : 0 < ε) (hU : 0 < U) (e : cp_Lat)
    {Xf Vf : ℝ → Pos} {u : ℝ} {Xd Vd : Pos} (hX : HasDerivAt Xf Xd u) (hV : HasDerivAt Vf Vd u)
    (x v : Pos) (hVd : ‖Vd‖ ≤ Vb)
    (hsmall : 16 * (1 + Real.log (1 + ‖x - Xf u‖ / ε)) * ‖Xd - Vf u‖ ≤ ‖v - Vf u‖) :
    cp_be a w σ u e x v * ((1 / 4) * ‖v - Vf u‖ ^ 2 * mx_c U (v - Vf u) / (ε + ‖x - Xf u‖)
        - 3 * Vb * (1 + Real.log (1 + ‖x - Xf u‖ / ε)) / U ^ 2)
      ≤ cp_be a w σ u e x v * (inner ℝ (mx_G ε (x - Xf u)) (fderiv ℝ (mx_J U) (v - Vf u) (-Vd))
        + inner ℝ (fderiv ℝ (mx_G ε) (x - Xf u) (v - Xd)) (mx_J U (v - Vf u))) := by
  have hz : (v - Vf u) - (Xd - Vf u) = v - Xd := sub_sub_sub_cancel_right _ _ _
  have hb := cp_bracket_lower hε hU (x - Xf u) (v - Vf u) (Xd - Vf u) Vd hVd hsmall
  rw [hz] at hb
  exact mul_le_mul_of_nonneg_left hb (mx_be_pos _).le

/-- **Transport of one term, good regime.** If moreover `U/8 ≤ |v − V u|` and
`1560 Vb Lg (ε+|y|) ≤ U²`, then `be/(520(ε+|y|)) ≤` the derivative. -/
theorem cp_term_transport_good {ε U a w σ Vb : ℝ} (hε : 0 < ε) (hU : 0 < U) (e : cp_Lat)
    {Xf Vf : ℝ → Pos} {u : ℝ} {Xd Vd : Pos} (hX : HasDerivAt Xf Xd u) (hV : HasDerivAt Vf Vd u)
    (x v : Pos) (hVd : ‖Vd‖ ≤ Vb)
    (hsmall : 16 * (1 + Real.log (1 + ‖x - Xf u‖ / ε)) * ‖Xd - Vf u‖ ≤ ‖v - Vf u‖)
    (hz8 : U / 8 ≤ ‖v - Vf u‖)
    (hT : 1560 * Vb * (1 + Real.log (1 + ‖x - Xf u‖ / ε)) * (ε + ‖x - Xf u‖) ≤ U ^ 2) :
    cp_be a w σ u e x v / (520 * (ε + ‖x - Xf u‖)) ≤
      cp_be a w σ u e x v * (inner ℝ (mx_G ε (x - Xf u)) (fderiv ℝ (mx_J U) (v - Vf u) (-Vd))
        + inner ℝ (fderiv ℝ (mx_G ε) (x - Xf u) (v - Xd)) (mx_J U (v - Vf u))) := by
  have hL := cp_term_transport_lower (a := a) (w := w) (σ := σ) hε hU e hX hV x v hVd hsmall
  set z := v - Vf u with hzdef
  set D := ε + ‖x - Xf u‖ with hDdef
  set Lg := 1 + Real.log (1 + ‖x - Xf u‖ / ε) with hLgdef
  have hD0 : 0 < D := by positivity
  have hcz : 1 / 65 ≤ ‖z‖ ^ 2 * mx_c U z := by
    unfold mx_c
    rw [show ‖z‖ ^ 2 * (U ^ 2 + ‖z‖ ^ 2)⁻¹ = ‖z‖ ^ 2 / (U ^ 2 + ‖z‖ ^ 2) by ring,
      le_div_iff₀ (by positivity)]
    nlinarith [norm_nonneg z]
  have hmain : (1 / 4) * (1 / 65) / D ≤ (1 / 4) * ‖z‖ ^ 2 * mx_c U z / D := by
    apply div_le_div_of_nonneg_right _ hD0.le
    nlinarith [hcz]
  have herr : 3 * Vb * Lg / U ^ 2 ≤ 1 / (520 * D) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hT]
  have hkey : 1 / (520 * D) ≤ (1 / 4) * ‖z‖ ^ 2 * mx_c U z / D - 3 * Vb * Lg / U ^ 2 := by
    have e1 : (1 / 4) * (1 / 65) / D = 2 * (1 / (520 * D)) := by field_simp; ring
    linarith
  have hbe : 0 ≤ cp_be a w σ u e x v := by unfold cp_be; exact (mx_be_pos _).le
  calc cp_be a w σ u e x v / (520 * D) = cp_be a w σ u e x v * (1 / (520 * D)) := by ring
    _ ≤ cp_be a w σ u e x v * ((1 / 4) * ‖z‖ ^ 2 * mx_c U z / D - 3 * Vb * Lg / U ^ 2) :=
        mul_le_mul_of_nonneg_left hkey hbe
    _ ≤ _ := hL

end ChaosF.Proofs
