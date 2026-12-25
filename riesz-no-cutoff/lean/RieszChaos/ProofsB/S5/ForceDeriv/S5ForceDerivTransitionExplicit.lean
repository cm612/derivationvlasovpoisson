module

public import RieszChaos.ProofsB.S1.TransitionBound

/-!
# Explicit uniform transition derivative constant

Exposes an N- and `lval`-independent explicit constant for the transition
directional derivative bound `predictionQLineDeriv_norm_le_transition`.
The proof is the same estimate as the production theorem, with the two
cutoff constants chosen once from the `χ`-only existence lemmas; the value
`lineTransitionMajorant` depends only on `α`, `row`, and `χ`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace Matrix BigOperators ContDiff

namespace RieszChaos

/-- Fixed `C¹` bound for `smoothExtend χ`'s derivative (depends only on `χ`). -/
noncomputable def smoothExtendDerivConst {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) : ℝ :=
  Classical.choose (exists_bound_deriv_smoothExtend hχ)

lemma smoothExtendDerivConst_nonneg {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) :
    0 ≤ smoothExtendDerivConst hχ :=
  (Classical.choose_spec (exists_bound_deriv_smoothExtend hχ)).1

lemma smoothExtendDerivConst_bound {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (r : ℝ) :
    |deriv (smoothExtend χ) r| ≤ smoothExtendDerivConst hχ :=
  (Classical.choose_spec (exists_bound_deriv_smoothExtend hχ)).2 r

/-- Fixed `C²` bound for `smoothExtend χ`'s second derivative (depends only on `χ`). -/
noncomputable def smoothExtendDeriv2Const {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) : ℝ :=
  Classical.choose (exists_bound_deriv2_smoothExtend hχ)

lemma smoothExtendDeriv2Const_nonneg {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) :
    0 ≤ smoothExtendDeriv2Const hχ :=
  (Classical.choose_spec (exists_bound_deriv2_smoothExtend hχ)).1

lemma smoothExtendDeriv2Const_bound {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (r : ℝ) :
    |deriv (deriv (smoothExtend χ)) r| ≤ smoothExtendDeriv2Const hχ :=
  (Classical.choose_spec (exists_bound_deriv2_smoothExtend hχ)).2 r

/-- Explicit `N`-independent majorant for the transition directional derivative. -/
noncomputable def lineTransitionMajorant (α : ℝ) (row : ScalesRow) (χ : ℝ → ℝ)
    (hχ : SmoothCutoff χ) : ℝ :=
  1 + smoothExtendDerivConst hχ * (1 + 2 * predictionP row) + (2 + α) +
    (2 * smoothExtendDeriv2Const hχ * predictionP row +
      smoothExtendDerivConst hχ * predictionP row) +
    (4 * smoothExtendDeriv2Const hχ * predictionP row ^ 2 +
      2 * smoothExtendDerivConst hχ * predictionP row ^ 2) +
    smoothExtendDerivConst hχ * predictionP row * (2 + α) +
    (smoothExtendDerivConst hχ * radiusGradDerivConst row +
      smoothExtendDerivConst hχ * predictionP row)

lemma lineTransitionMajorant_nonneg {α : ℝ} (hα : IsRieszExponent α)
    (row : ScalesRow) (hd : (row.d : ℝ) < 1) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) :
    0 ≤ lineTransitionMajorant α row χ hχ := by
  unfold lineTransitionMajorant
  have h1 : 0 ≤ smoothExtendDerivConst hχ := smoothExtendDerivConst_nonneg hχ
  have h2 : 0 ≤ smoothExtendDeriv2Const hχ := smoothExtendDeriv2Const_nonneg hχ
  have hp : 0 < predictionP row := predictionP_pos_s1 hd
  have hg : 0 ≤ radiusGradDerivConst row := radiusGradDerivConst_nonneg row hd
  have ha : 0 ≤ 2 + α := by have := hα.pos; linarith
  positivity

set_option maxHeartbeats 790000 in
lemma predictionQLineDeriv_norm_le_transition_explicit
    {α : ℝ} (hα : IsRieszExponent α)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (row : ScalesRow) (hd : (row.d : ℝ) < 1)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
    (hlh : lval ≤ signH row N) :
    ∀ (Y W v₁ v₂ : Pos),
      predictionRadius row N lval W ≤ ‖Y‖ →
      ‖Y‖ ≤ 2 * predictionRadius row N lval W →
      ‖predictionQLineDeriv α χ row N lval Y W v₁ v₂‖ ≤
        lineTransitionMajorant α row χ hχ *
          predictionRadius row N lval W ^ (-(1 + α)) *
          (‖v₁‖ + predictionRadius row N lval W *
            (predictionRho row N lval W)⁻¹ * ‖v₂‖) := by
  let Cχ : ℝ := smoothExtendDerivConst hχ
  let Cχ2 : ℝ := smoothExtendDeriv2Const hχ
  have hCχ0 : 0 ≤ Cχ := smoothExtendDerivConst_nonneg hχ
  have hCχ20 : 0 ≤ Cχ2 := smoothExtendDeriv2Const_nonneg hχ
  have hCχ : ∀ r : ℝ, |deriv (smoothExtend χ) r| ≤ Cχ := by
    intro r; exact smoothExtendDerivConst_bound hχ r
  have hCχ2 : ∀ r : ℝ, |deriv (deriv (smoothExtend χ)) r| ≤ Cχ2 := by
    intro r; exact smoothExtendDeriv2Const_bound hχ r
  have hp_pos : 0 < predictionP row := predictionP_pos_s1 hd
  have hCgrad0 : 0 ≤ radiusGradDerivConst row := radiusGradDerivConst_nonneg row hd
  let Ck : ℝ := 2 + α
  have hCk0 : 0 ≤ Ck := by have := hα.pos; dsimp [Ck]; linarith
  let p : ℝ := predictionP row
  have hp0 : 0 ≤ p := by dsimp [p]; exact hp_pos.le
  let Cbig : ℝ := lineTransitionMajorant α row χ hχ
  have hCbig_eq : Cbig = 1 + Cχ * (1 + 2 * p) + Ck + (2 * Cχ2 * p + Cχ * p) +
      4 * Cχ2 * p ^ 2 + 2 * Cχ * p ^ 2 + Cχ * p * Ck +
      (Cχ * radiusGradDerivConst row + Cχ * p) := by
    simp [Cbig, lineTransitionMajorant, Cχ, Cχ2, Ck, p]
    ring
  intro Y W v₁ v₂ hBY hY2B
  have hBpos : 0 < predictionRadius row N lval W := predictionRadius_pos row hN hl W
  have hBinvpow1 : predictionRadius row N lval W ^ (-(1 + α)) =
      predictionRadius row N lval W ^ (-α) / predictionRadius row N lval W := by
    rw [show -(1 + α) = -α + (-1 : ℝ) by ring,
      Real.rpow_add hBpos (-α) (-1), Real.rpow_neg_one, div_eq_mul_inv]
  have hBinvpow2 : predictionRadius row N lval W ^ (-(2 + α)) =
      predictionRadius row N lval W ^ (-α) / predictionRadius row N lval W ^ 2 := by
    have h2 : predictionRadius row N lval W ^ (-(2 : ℝ)) =
        (predictionRadius row N lval W ^ 2)⁻¹ := by
      simp
    rw [show -(2 + α) = -α + (-(2 : ℝ)) by ring,
      Real.rpow_add hBpos (-α) (-(2 : ℝ)), h2, div_eq_mul_inv]
  have hθ : 0 < predictionTheta row N lval := predictionTheta_pos row hN hl
  have hρpos : 0 < predictionRho row N lval W := predictionRho_pos row N lval W hθ
  have hnpos : 0 < ‖Y‖ := lt_of_lt_of_le hBpos hBY
  have hYne : Y ≠ 0 := norm_pos_iff.mp hnpos
  have hαpos : 0 < α := hα.pos
  have h1α : 0 < 1 + α := by linarith
  set n : ℝ := ‖Y‖ with hn
  set B : ℝ := predictionRadius row N lval W with hB
  set ρ : ℝ := predictionRho row N lval W with hρ
  set ℓ : Pos := predictionGradRadius row N lval W with hℓ
  set n' : ℝ := n⁻¹ * ⟪Y, v₁⟫_ℝ with hn'
  set b' : ℝ := fderiv ℝ (predictionRadius row N lval) W v₂ with hb'
  set r : ℝ := n / B with hr
  set r' : ℝ := (n' * B - n * b') / B ^ 2 with hr'
  set f' : ℝ := deriv (smoothExtend χ) r with hf'
  set f'' : ℝ := deriv (deriv (smoothExtend χ)) r with hf''
  set u : Pos := rieszKernel α Y with hu
  set u' : Pos := fderiv ℝ (rieszKernel α) Y v₁ with hu'
  set ℓ' : Pos := fderiv ℝ (predictionGradRadius row N lval) W v₂ with hℓ'
  set a' : ℝ := -f' * r' with ha'
  set c' : ℝ := (1 / 2 : ℝ) * (f'' * r' * n / B ^ 2 + f' * n' / B ^ 2 -
    2 * f' * n * b' / B ^ 3) with hc'
  set coef : ℝ := (1 / 2 : ℝ) * f' * n / B ^ 2 with hcoef
  set X : ℝ := B ^ (-(1 + α)) with hX
  set Yfac : ℝ := B / ρ with hYfac
  set Wfac : ℝ := ‖v₁‖ + Yfac * ‖v₂‖ with hWfac
  have hX0 : 0 ≤ X := by rw [hX]; exact Real.rpow_nonneg hBpos.le _
  have hYfac0 : 0 ≤ Yfac := by rw [hYfac]; positivity
  have hWfac0 : 0 ≤ Wfac := by rw [hWfac]; positivity
  have hWfac1 : ‖v₁‖ ≤ Wfac := by rw [hWfac]; linarith [mul_nonneg hYfac0 (norm_nonneg v₂)]
  have hWfac2 : Yfac * ‖v₂‖ ≤ Wfac := by rw [hWfac]; linarith [norm_nonneg v₁]
  -- Basic estimates
  have hnpow_le : n ^ (-α) ≤ B ^ (-α) := by
    rw [hn, hB]
    exact Real.rpow_le_rpow_of_nonpos hBpos hBY (by linarith)
  have hnpow1_le : n ^ (-(1 + α)) ≤ X := by
    rw [hX, hn, hB]
    exact Real.rpow_le_rpow_of_nonpos hBpos hBY (by linarith)
  have hn_ratio_le : n / B ≤ 2 := by
    rw [hn, hB, div_le_iff₀ hBpos]; exact hY2B
  have hn_ratio_ge : 1 ≤ n / B := by
    rw [le_div_iff₀ hBpos]
    simpa using hBY
  have hratio0 : 0 ≤ n / B := by positivity
  have hn'_le : |n'| ≤ ‖v₁‖ := by
    rw [hn', hn, abs_mul, abs_of_pos (inv_pos.mpr hnpos)]
    have hin := abs_real_inner_le_norm Y v₁
    calc ‖Y‖⁻¹ * |⟪Y, v₁⟫_ℝ| ≤ ‖Y‖⁻¹ * (‖Y‖ * ‖v₁‖) := by gcongr
      _ = ‖v₁‖ := by field_simp [hnpos.ne']
  have hb'_le : |b'| ≤ p * B / ρ * ‖v₂‖ := by
    rw [hb', predictionRadius_fderiv_eq_inner row hN hl W v₂]
    have hgrad := predictionGradRadius_norm_le row hd hN hl hlh W
    calc |⟪predictionGradRadius row N lval W, v₂⟫_ℝ|
        ≤ ‖predictionGradRadius row N lval W‖ * ‖v₂‖ := abs_real_inner_le_norm _ _
      _ ≤ (p * B / ρ) * ‖v₂‖ := by
          dsimp [p, B, ρ]
          exact mul_le_mul_of_nonneg_right hgrad (norm_nonneg v₂)
  have hB2pos : 0 < B ^ 2 := pow_pos hBpos 2
  have hr'_le : |r'| ≤ (1 / B) * ‖v₁‖ + (p * (n / B) / ρ) * ‖v₂‖ := by
    rw [hr', abs_div, abs_of_pos hB2pos]
    have hnum : |n' * B - n * b'| ≤ |n'| * B + n * |b'| := by
      calc |n' * B - n * b'| ≤ |n' * B| + |n * b'| := abs_sub _ _
        _ = |n'| * B + n * |b'| := by
            simp only [abs_mul, abs_of_pos hBpos, abs_of_pos hnpos]
    have hterm : (|n'| * B + n * |b'|) / B ^ 2 =
        (1 / B) * |n'| + (n / B ^ 2) * |b'| := by
      field_simp [hBpos.ne']
    calc |n' * B - n * b'| / B ^ 2
        ≤ (|n'| * B + n * |b'|) / B ^ 2 := div_le_div_of_nonneg_right hnum hB2pos.le
      _ = (1 / B) * |n'| + (n / B ^ 2) * |b'| := hterm
      _ ≤ (1 / B) * ‖v₁‖ + (n / B ^ 2) * (p * B / ρ * ‖v₂‖) := by
          have hpos1 : 0 ≤ 1 / B := by positivity
          have hpos2 : 0 ≤ n / B ^ 2 := by positivity
          exact add_le_add (mul_le_mul_of_nonneg_left hn'_le hpos1)
            (mul_le_mul_of_nonneg_left hb'_le hpos2)
      _ = (1 / B) * ‖v₁‖ + (p * (n / B) / ρ) * ‖v₂‖ := by
          field_simp [hBpos.ne', hρpos.ne']
  have hgrad1 : ‖ℓ'‖ ≤ radiusGradDerivConst row * B / ρ ^ 2 * ‖v₂‖ := by
    rw [hℓ']; dsimp [B, ρ]
    exact predictionGradRadius_fderiv_norm_le row hd hN hl hlh W v₂
  have hgrad2 : ‖ℓ'‖ * ‖W‖ ≤ radiusGradDerivConst row * B / ρ * ‖v₂‖ := by
    rw [hℓ']; dsimp [B, ρ]
    exact predictionGradRadius_fderiv_norm_mul_norm_le row hd hN hl hlh W v₂
  have hℓ_le : ‖ℓ‖ ≤ p * B / ρ := by
    rw [hℓ]; dsimp [p, B, ρ]; exact predictionGradRadius_norm_le row hd hN hl hlh W
  have hℓW_le : ‖ℓ‖ * ‖W‖ ≤ p * B := by
    rw [hℓ]; dsimp [p, B]
    exact predictionGradRadius_norm_mul_norm_le row hd hN hl hlh W
  have hu_le : ‖u‖ ≤ B ^ (-α) := by
    rw [hu, norm_rieszKernel α hYne]
    simpa [hn, hB] using hnpow_le
  have hu'_le : ‖u'‖ ≤ Ck * X * ‖v₁‖ := by
    rw [hu']
    rw [show Ck = 2 + α from rfl]
    have hKder := RieszChaos.ProofsB.norm_fderiv_rieszKernel_le hα.one_lt hYne
    have hop := (fderiv ℝ (rieszKernel α) Y).le_opNorm v₁
    calc ‖(fderiv ℝ (rieszKernel α) Y) v₁‖
        ≤ ‖fderiv ℝ (rieszKernel α) Y‖ * ‖v₁‖ := hop
      _ ≤ ((2 + α) * n ^ (-(1 + α))) * ‖v₁‖ := by
          exact mul_le_mul_of_nonneg_right hKder (norm_nonneg v₁)
      _ ≤ ((2 + α) * X) * ‖v₁‖ := by gcongr
      _ = Ck * X * ‖v₁‖ := by dsimp [Ck]
  have hf'le : |f'| ≤ Cχ := by rw [hf']; exact hCχ r
  have hf''le : |f''| ≤ Cχ2 := by rw [hf'']; exact hCχ2 r
  have ha_le : |1 - smoothExtend χ r| ≤ 1 := by
    have hmem := smoothExtend_mem_Icc hχ r
    rw [abs_le]; constructor <;> linarith [hmem.1, hmem.2]
  -- Rewrite `predictionQLineDeriv` in the local notation
  have hD_eq : predictionQLineDeriv α χ row N lval Y W v₁ v₂ =
      a' • u + (1 - smoothExtend χ r) • u' + c' • crossPos ℓ (crossPos u W) +
        coef • (crossPos ℓ' (crossPos u W) + crossPos ℓ (crossPos u' W + crossPos u v₂)) := by
    rfl
  rw [hD_eq]
  -- Piece bounds
  have hT1 : ‖a' • u‖ ≤ Cχ * (1 + 2 * p) * X * Wfac := by
    rw [norm_smul, Real.norm_eq_abs, ha', abs_mul, abs_neg]
    have hstep : |f'| * |r'| ≤ Cχ * ((1 / B) * ‖v₁‖ + (p * (n / B) / ρ) * ‖v₂‖) :=
      mul_le_mul hf'le hr'_le (abs_nonneg _) hCχ0
    have hstep2 : |f'| * |r'| * ‖u‖ ≤
        (Cχ * ((1 / B) * ‖v₁‖ + (p * (n / B) / ρ) * ‖v₂‖)) * B ^ (-α) := by
      have hA : |f'| * |r'| ≤ Cχ * ((1 / B) * ‖v₁‖ + (p * (n / B) / ρ) * ‖v₂‖) := hstep
      have hBnn : 0 ≤ B ^ (-α) := Real.rpow_nonneg hBpos.le _
      calc |f'| * |r'| * ‖u‖ = (|f'| * |r'|) * ‖u‖ := by ring
        _ ≤ (|f'| * |r'|) * B ^ (-α) :=
            mul_le_mul_of_nonneg_left hu_le (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        _ ≤ (Cχ * ((1 / B) * ‖v₁‖ + (p * (n / B) / ρ) * ‖v₂‖)) * B ^ (-α) :=
            mul_le_mul_of_nonneg_right hA hBnn
    have hXdecomp : ((1 / B) * ‖v₁‖ + (p * (n / B) / ρ) * ‖v₂‖) * B ^ (-α) =
        X * ‖v₁‖ + p * (n / B) * (X * (Yfac * ‖v₂‖)) := by
      rw [hX, hYfac]
      rw [show -(1 + α) = -1 + (-α) by ring, Real.rpow_add hBpos (-1) (-α),
        Real.rpow_neg_one]
      field_simp [hBpos.ne', hρpos.ne']
    have hExp : Cχ * ((1 / B) * ‖v₁‖ + (p * (n / B) / ρ) * ‖v₂‖) * B ^ (-α) =
        Cχ * (X * ‖v₁‖ + p * (n / B) * (X * (Yfac * ‖v₂‖))) := by
      rw [← hXdecomp]; ring
    calc |f'| * |r'| * ‖u‖
        ≤ Cχ * ((1 / B) * ‖v₁‖ + (p * (n / B) / ρ) * ‖v₂‖) * B ^ (-α) := hstep2
      _ = Cχ * (X * ‖v₁‖ + p * (n / B) * (X * (Yfac * ‖v₂‖))) := hExp
      _ ≤ Cχ * (1 + 2 * p) * X * Wfac := by
          have hcoef : p * (n / B) ≤ 1 + 2 * p := by
            have h1 := mul_le_mul_of_nonneg_left hn_ratio_le hp0
            linarith [hp0]
          have h1p : (1 : ℝ) ≤ 1 + 2 * p := by linarith [hp0]
          have hv1 := norm_nonneg v₁
          have hYv := mul_nonneg hYfac0 (norm_nonneg v₂)
          have hstepW : ‖v₁‖ + p * (n / B) * (Yfac * ‖v₂‖) ≤
              (1 + 2 * p) * (‖v₁‖ + Yfac * ‖v₂‖) := by
            have hpart1 : ‖v₁‖ ≤ (1 + 2 * p) * ‖v₁‖ := by
              calc ‖v₁‖ = 1 * ‖v₁‖ := by ring
                _ ≤ (1 + 2 * p) * ‖v₁‖ := mul_le_mul_of_nonneg_right h1p hv1
            have hpart2 : p * (n / B) * (Yfac * ‖v₂‖) ≤
                (1 + 2 * p) * (Yfac * ‖v₂‖) :=
              mul_le_mul_of_nonneg_right hcoef hYv
            calc ‖v₁‖ + p * (n / B) * (Yfac * ‖v₂‖)
                ≤ (1 + 2 * p) * ‖v₁‖ + (1 + 2 * p) * (Yfac * ‖v₂‖) :=
                  add_le_add hpart1 hpart2
              _ = (1 + 2 * p) * (‖v₁‖ + Yfac * ‖v₂‖) := by ring
          have hXW : X * (‖v₁‖ + p * (n / B) * (Yfac * ‖v₂‖)) ≤
              X * ((1 + 2 * p) * (‖v₁‖ + Yfac * ‖v₂‖)) :=
            mul_le_mul_of_nonneg_left hstepW hX0
          calc Cχ * (X * ‖v₁‖ + p * (n / B) * (X * (Yfac * ‖v₂‖)))
              = Cχ * (X * (‖v₁‖ + p * (n / B) * (Yfac * ‖v₂‖))) := by ring
            _ ≤ Cχ * (X * ((1 + 2 * p) * (‖v₁‖ + Yfac * ‖v₂‖))) := by
                exact mul_le_mul_of_nonneg_left hXW hCχ0
            _ = Cχ * (1 + 2 * p) * X * Wfac := by rw [hWfac]; ring
  have hT2 : ‖(1 - smoothExtend χ r) • u'‖ ≤ Ck * X * Wfac := by
    rw [norm_smul, Real.norm_eq_abs]
    have h1 : |1 - smoothExtend χ r| * ‖u'‖ ≤ 1 * (Ck * X * ‖v₁‖) :=
      mul_le_mul ha_le hu'_le (norm_nonneg _) (by norm_num)
    calc _ ≤ 1 * (Ck * X * ‖v₁‖) := h1
      _ = Ck * X * ‖v₁‖ := by ring
      _ ≤ Ck * X * Wfac := by
          have hCkX0 : 0 ≤ Ck * X := by positivity
          exact mul_le_mul_of_nonneg_left hWfac1 hCkX0
  -- γ = ℓ × (u × W)
  have hγ : ‖crossPos ℓ (crossPos u W)‖ ≤ p * B * B ^ (-α) := by
    calc ‖crossPos ℓ (crossPos u W)‖
        ≤ ‖ℓ‖ * ‖crossPos u W‖ := norm_crossPos_le _ _
      _ ≤ ‖ℓ‖ * (‖u‖ * ‖W‖) := by gcongr; exact norm_crossPos_le _ _
      _ = (‖ℓ‖ * ‖W‖) * ‖u‖ := by ring
      _ ≤ (p * B) * B ^ (-α) := by
          have hA := mul_le_mul hℓW_le hu_le (norm_nonneg u) (by positivity)
          simpa [mul_assoc] using hA
  have hc'_le : |c'| ≤ (1 / 2) * (Cχ2 * |r'| * n / B ^ 2 +
      Cχ * |n'| / B ^ 2 + 2 * Cχ * n * |b'| / B ^ 3) := by
    rw [hc']
    have hinner : |f'' * r' * n / B ^ 2 + f' * n' / B ^ 2 - 2 * f' * n * b' / B ^ 3| ≤
        Cχ2 * |r'| * n / B ^ 2 + Cχ * |n'| / B ^ 2 + 2 * Cχ * n * |b'| / B ^ 3 := by
      have h1 : |f'' * r' * n / B ^ 2| = |f''| * |r'| * n / B ^ 2 := by
        rw [abs_div, abs_mul, abs_mul, abs_of_pos hnpos, abs_of_pos hB2pos]
      have h2 : |f' * n' / B ^ 2| = |f'| * |n'| / B ^ 2 := by
        rw [abs_div, abs_mul, abs_of_pos hB2pos]
      have h3 : |2 * f' * n * b' / B ^ 3| = 2 * |f'| * n * |b'| / B ^ 3 := by
        have hB3 : 0 < B ^ 3 := pow_pos hBpos 3
        rw [abs_div, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2),
          abs_of_pos hnpos, abs_of_pos hB3]
      have hsub := abs_sub (f'' * r' * n / B ^ 2 + f' * n' / B ^ 2) (2 * f' * n * b' / B ^ 3)
      have hadd := abs_add_le (f'' * r' * n / B ^ 2) (f' * n' / B ^ 2)
      have hposden : 0 ≤ B ^ 2 := by positivity
      have hposden3 : 0 ≤ B ^ 3 := by positivity
      calc |f'' * r' * n / B ^ 2 + f' * n' / B ^ 2 - 2 * f' * n * b' / B ^ 3|
          ≤ |f'' * r' * n / B ^ 2 + f' * n' / B ^ 2| + |2 * f' * n * b' / B ^ 3| := hsub
        _ ≤ |f'' * r' * n / B ^ 2| + |f' * n' / B ^ 2| + |2 * f' * n * b' / B ^ 3| := by
            linarith [hadd]
        _ ≤ Cχ2 * |r'| * n / B ^ 2 + Cχ * |n'| / B ^ 2 + 2 * Cχ * n * |b'| / B ^ 3 := by
            rw [h1, h2, h3]
            have hA : |f''| * |r'| * n / B ^ 2 ≤ Cχ2 * |r'| * n / B ^ 2 := by
              gcongr
            have hB' : |f'| * |n'| / B ^ 2 ≤ Cχ * |n'| / B ^ 2 := by
              gcongr
            have hC' : 2 * |f'| * n * |b'| / B ^ 3 ≤ 2 * Cχ * n * |b'| / B ^ 3 := by
              gcongr
            linarith
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    exact mul_le_mul_of_nonneg_left hinner (by norm_num)
  have hT3 : ‖c' • crossPos ℓ (crossPos u W)‖ ≤
      (2 * Cχ2 * p + Cχ * p + 4 * Cχ2 * p ^ 2 + 2 * Cχ * p ^ 2) * X * Wfac := by
    rw [norm_smul, Real.norm_eq_abs]
    have hmul := mul_le_mul hc'_le hγ (norm_nonneg _)
      (by positivity : 0 ≤ (1 / 2) * (Cχ2 * |r'| * n / B ^ 2 +
        Cχ * |n'| / B ^ 2 + 2 * Cχ * n * |b'| / B ^ 3))
    have hT3a : |c'| * ‖crossPos ℓ (crossPos u W)‖ ≤
        (1 / 2) * (Cχ2 * |r'| * n / B ^ 2 + Cχ * |n'| / B ^ 2 +
          2 * Cχ * n * |b'| / B ^ 3) * (p * B * B ^ (-α)) :=
      mul_le_mul hc'_le hγ (norm_nonneg _)
        (by positivity : 0 ≤ (1 / 2) * (Cχ2 * |r'| * n / B ^ 2 +
          Cχ * |n'| / B ^ 2 + 2 * Cχ * n * |b'| / B ^ 3))
    have hsplit : (1 / 2) * (Cχ2 * |r'| * n / B ^ 2 + Cχ * |n'| / B ^ 2 +
        2 * Cχ * n * |b'| / B ^ 3) * (p * B * B ^ (-α)) =
        (1 / 2) * Cχ2 * |r'| * n / B ^ 2 * (p * B * B ^ (-α)) +
        (1 / 2) * Cχ * |n'| / B ^ 2 * (p * B * B ^ (-α)) +
        Cχ * n * |b'| / B ^ 3 * (p * B * B ^ (-α)) := by ring
    have hbound1 : (1 / 2) * Cχ2 * |r'| * n / B ^ 2 * (p * B * B ^ (-α)) ≤
        (1 / 2) * Cχ2 * p * (n / B) * X * Wfac +
        (1 / 2) * Cχ2 * p ^ 2 * (n / B) ^ 2 * X * (Yfac * ‖v₂‖) := by
      have hrle := hr'_le
      have hfactor : (1 / 2) * Cχ2 * |r'| * n / B ^ 2 * (p * B * B ^ (-α)) =
          (1 / 2) * Cχ2 * p * (n * B ^ (-(1 + α))) * |r'| := by
        rw [hX] at *
        have hpow : B ^ (-(1 + α)) = B ^ (-α) / B := by
          rw [show -(1 + α) = -α + (-1) by ring, Real.rpow_add hBpos (-α) (-1),
            Real.rpow_neg_one, div_eq_mul_inv]
        rw [hpow]
        field_simp [hBpos.ne']
        -- removed extra ring
      rw [hfactor]
      have h1 := mul_le_mul_of_nonneg_left hrle
        (by positivity : 0 ≤ (1 / 2) * Cχ2 * p * (n * B ^ (-(1 + α))))
      have h1' : (1 / 2) * Cχ2 * p * (n * B ^ (-(1 + α))) * |r'| ≤
          (1 / 2) * Cχ2 * p * (n * B ^ (-(1 + α))) *
            ((1 / B) * ‖v₁‖ + (p * (n / B) / ρ) * ‖v₂‖) := h1
      have hBinv : n * B ^ (-(1 + α)) * (1 / B) = (n / B) * X := by
        rw [hX, show -(1 + α) = -1 + (-α) by ring, Real.rpow_add hBpos (-1) (-α),
          Real.rpow_neg_one]
        field_simp [hBpos.ne']
        -- removed extra ring
      have hBinv2 : n * B ^ (-(1 + α)) * (p * (n / B) / ρ) =
          p * (n / B) ^ 2 * X * Yfac := by
        rw [hX, hYfac, show -(1 + α) = -1 + (-α) by ring, Real.rpow_add hBpos (-1) (-α),
          Real.rpow_neg_one]
        field_simp [hBpos.ne', hρpos.ne']
      calc (1 / 2) * Cχ2 * p * (n * B ^ (-(1 + α))) * |r'|
          ≤ (1 / 2) * Cχ2 * p * (n * B ^ (-(1 + α))) *
              ((1 / B) * ‖v₁‖ + (p * (n / B) / ρ) * ‖v₂‖) := h1'
        _ = (1 / 2) * Cχ2 * p * (n / B) * X * ‖v₁‖ +
            (1 / 2) * Cχ2 * p ^ 2 * (n / B) ^ 2 * X * (Yfac * ‖v₂‖) := by
              have hdist : (1 / 2) * Cχ2 * p * (n * B ^ (-(1 + α))) *
                  ((1 / B) * ‖v₁‖ + (p * (n / B) / ρ) * ‖v₂‖) =
                  (1 / 2) * Cχ2 * p * ((n * B ^ (-(1 + α)) * (1 / B)) * ‖v₁‖) +
                  (1 / 2) * Cχ2 * p *
                    ((n * B ^ (-(1 + α)) * (p * (n / B) / ρ)) * ‖v₂‖) := by ring
              rw [hdist, hBinv, hBinv2]
              ring
        _ ≤ (1 / 2) * Cχ2 * p * (n / B) * X * Wfac +
            (1 / 2) * Cχ2 * p ^ 2 * (n / B) ^ 2 * X * (Yfac * ‖v₂‖) := by
              have hfirst_le : (1 / 2) * Cχ2 * p * (n / B) * X * ‖v₁‖ ≤
                  (1 / 2) * Cχ2 * p * (n / B) * X * Wfac := by
                have hcoef : 0 ≤ (1 / 2) * Cχ2 * p * (n / B) * X := by positivity
                exact mul_le_mul_of_nonneg_left hWfac1 hcoef
              linarith
    have hbound2 : (1 / 2) * Cχ * |n'| / B ^ 2 * (p * B * B ^ (-α)) ≤
        Cχ * p * X * Wfac := by
      have hfact : (1 / 2) * Cχ * |n'| / B ^ 2 * (p * B * B ^ (-α)) =
          (1 / 2) * Cχ * p * (X * |n'|) := by
        rw [hX, show -(1 + α) = -α + (-1) by ring, Real.rpow_add hBpos (-α) (-1),
          Real.rpow_neg_one]
        field_simp [hBpos.ne']
      rw [hfact]
      have h1 : (1 / 2) * Cχ * p * (X * |n'|) ≤ (1 / 2) * Cχ * p * (X * ‖v₁‖) := by
        gcongr
      have h2 : (1 / 2) * Cχ * p * (X * ‖v₁‖) ≤ Cχ * p * X * Wfac := by
        have hcoef : 0 ≤ Cχ * p * X := by positivity
        have hhalf : (1 / 2) * Cχ * p * (X * ‖v₁‖) ≤ Cχ * p * X * ‖v₁‖ := by
          have ht : 0 ≤ Cχ * p * X * ‖v₁‖ := by positivity
          calc (1 / 2) * Cχ * p * (X * ‖v₁‖) = (1 / 2) * (Cχ * p * X * ‖v₁‖) := by ring
            _ ≤ Cχ * p * X * ‖v₁‖ := by linarith
        have h3 : Cχ * p * X * ‖v₁‖ ≤ Cχ * p * X * Wfac :=
          mul_le_mul_of_nonneg_left hWfac1 hcoef
        exact le_trans hhalf h3
      exact le_trans h1 h2
    have hbound3 : Cχ * n * |b'| / B ^ 3 * (p * B * B ^ (-α)) ≤
        2 * Cχ * p ^ 2 * X * (Yfac * ‖v₂‖) := by
      have hpow2 : B ^ (-(2 + α)) = B ^ (-α) / B ^ 2 := by
        simpa [hB] using hBinvpow2
      have hfact : Cχ * n * |b'| / B ^ 3 * (p * B * B ^ (-α)) =
          Cχ * p * (n * B ^ (-(2 + α))) * |b'| := by
        rw [hpow2]
        field_simp [hBpos.ne']
      rw [hfact]
      have h1 : |b'| ≤ p * B / ρ * ‖v₂‖ := hb'_le
      have hb1 : Cχ * p * (n * B ^ (-(2 + α))) * |b'| ≤
          Cχ * p * (n * B ^ (-(2 + α))) * (p * B / ρ * ‖v₂‖) := by
        have hcoef : 0 ≤ Cχ * p * (n * B ^ (-(2 + α))) := by positivity
        exact mul_le_mul_of_nonneg_left h1 hcoef
      have hrewrite : Cχ * p * (n * B ^ (-(2 + α))) * (p * B / ρ * ‖v₂‖) =
          Cχ * p ^ 2 * (n / B) * X * (Yfac * ‖v₂‖) := by
        have hpow1 : B ^ (-(1 + α)) = B ^ (-α) / B := hBinvpow1
        rw [hpow2, hX, hYfac, hpow1]
        field_simp [hBpos.ne', hρpos.ne']
      rw [hrewrite] at hb1
      have h2 : Cχ * p ^ 2 * (n / B) * X * (Yfac * ‖v₂‖) ≤
          2 * Cχ * p ^ 2 * X * (Yfac * ‖v₂‖) := by
        have ht : 0 ≤ Cχ * p ^ 2 * X * (Yfac * ‖v₂‖) := by positivity
        calc Cχ * p ^ 2 * (n / B) * X * (Yfac * ‖v₂‖)
            = (n / B) * (Cχ * p ^ 2 * X * (Yfac * ‖v₂‖)) := by ring
          _ ≤ 2 * (Cχ * p ^ 2 * X * (Yfac * ‖v₂‖)) := by
              exact mul_le_mul_of_nonneg_right hn_ratio_le ht
          _ = 2 * Cχ * p ^ 2 * X * (Yfac * ‖v₂‖) := by ring
      exact le_trans hb1 h2
    have hsum3 : (1 / 2) * Cχ2 * |r'| * n / B ^ 2 * (p * B * B ^ (-α)) +
        (1 / 2) * Cχ * |n'| / B ^ 2 * (p * B * B ^ (-α)) +
        Cχ * n * |b'| / B ^ 3 * (p * B * B ^ (-α)) ≤
        (1 / 2) * Cχ2 * p * (n / B) * X * Wfac +
        (1 / 2) * Cχ2 * p ^ 2 * (n / B) ^ 2 * X * (Yfac * ‖v₂‖) +
        Cχ * p * X * Wfac +
        2 * Cχ * p ^ 2 * X * (Yfac * ‖v₂‖) := by
      have hbase := hT3a
      rw [hsplit] at hbase
      linarith [hbase, hbound1, hbound2, hbound3]
    have hcombined : (1 / 2) * Cχ2 * |r'| * n / B ^ 2 * (p * B * B ^ (-α)) +
        (1 / 2) * Cχ * |n'| / B ^ 2 * (p * B * B ^ (-α)) +
        Cχ * n * |b'| / B ^ 3 * (p * B * B ^ (-α)) ≤
        (1 / 2) * Cχ2 * p * (n / B) * X * Wfac +
        (1 / 2) * Cχ2 * p ^ 2 * (n / B) ^ 2 * X * (Yfac * ‖v₂‖) +
        Cχ * p * X * Wfac +
        2 * Cχ * p ^ 2 * X * (Yfac * ‖v₂‖) := by
      linarith [hbound1, hbound2, hbound3]
    have hcoef_bounds : (1 / 2) * Cχ2 * p * (n / B) * X * Wfac +
        (1 / 2) * Cχ2 * p ^ 2 * (n / B) ^ 2 * X * (Yfac * ‖v₂‖) +
        Cχ * p * X * Wfac +
        2 * Cχ * p ^ 2 * X * (Yfac * ‖v₂‖) ≤
        (2 * Cχ2 * p + Cχ * p + 4 * Cχ2 * p ^ 2 + 2 * Cχ * p ^ 2) * X * Wfac := by
      have hA0 : 0 ≤ Cχ2 * p := by positivity
      have hB0 : 0 ≤ Cχ * p := by positivity
      have hA20 : 0 ≤ Cχ2 * p ^ 2 := by positivity
      have hB20 : 0 ≤ Cχ * p ^ 2 := by positivity
      have hXW : 0 ≤ X * Wfac := mul_nonneg hX0 hWfac0
      have hXY : 0 ≤ X * (Yfac * ‖v₂‖) :=
        mul_nonneg hX0 (mul_nonneg hYfac0 (norm_nonneg v₂))
      have ha : (1 / 2) * Cχ2 * p * (n / B) ≤ Cχ2 * p := by
        have hhalf : (1 / 2) * (n / B) ≤ 1 := by linarith [hratio0, hn_ratio_le]
        calc (1 / 2) * Cχ2 * p * (n / B) = (Cχ2 * p) * ((1 / 2) * (n / B)) := by ring
          _ ≤ (Cχ2 * p) * 1 := mul_le_mul_of_nonneg_left hhalf hA0
          _ = Cχ2 * p := by ring
      have hb : (1 / 2) * Cχ2 * p ^ 2 * (n / B) ^ 2 ≤ 2 * Cχ2 * p ^ 2 := by
        have hsq : (n / B) ^ 2 ≤ 4 := by
          calc (n / B) ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ hratio0 hn_ratio_le 2
            _ = 4 := by norm_num
        have hhalf : (1 / 2) * (n / B) ^ 2 ≤ 2 := by linarith
        calc (1 / 2) * Cχ2 * p ^ 2 * (n / B) ^ 2 =
              (Cχ2 * p ^ 2) * ((1 / 2) * (n / B) ^ 2) := by ring
          _ ≤ (Cχ2 * p ^ 2) * 2 := mul_le_mul_of_nonneg_left hhalf hA20
          _ = 2 * Cχ2 * p ^ 2 := by ring
      have h1 : (1 / 2) * Cχ2 * p * (n / B) * X * Wfac ≤ Cχ2 * p * X * Wfac := by
        have h := mul_le_mul_of_nonneg_right ha hXW
        calc (1 / 2) * Cχ2 * p * (n / B) * X * Wfac =
              ((1 / 2) * Cχ2 * p * (n / B)) * (X * Wfac) := by ring
          _ ≤ (Cχ2 * p) * (X * Wfac) := h
          _ = Cχ2 * p * X * Wfac := by ring
      have h2 : (1 / 2) * Cχ2 * p ^ 2 * (n / B) ^ 2 * X * (Yfac * ‖v₂‖) ≤
          2 * Cχ2 * p ^ 2 * X * Wfac := by
        have h := mul_le_mul_of_nonneg_right hb hXY
        have hW2 : X * (Yfac * ‖v₂‖) ≤ X * Wfac := mul_le_mul_of_nonneg_left hWfac2 hX0
        have hc := mul_le_mul_of_nonneg_left hW2 (by positivity : 0 ≤ 2 * Cχ2 * p ^ 2)
        calc (1 / 2) * Cχ2 * p ^ 2 * (n / B) ^ 2 * X * (Yfac * ‖v₂‖) =
              ((1 / 2) * Cχ2 * p ^ 2 * (n / B) ^ 2) * (X * (Yfac * ‖v₂‖)) := by ring
          _ ≤ (2 * Cχ2 * p ^ 2) * (X * (Yfac * ‖v₂‖)) := h
          _ ≤ (2 * Cχ2 * p ^ 2) * (X * Wfac) := hc
          _ = 2 * Cχ2 * p ^ 2 * X * Wfac := by ring
      have h2b : 2 * Cχ2 * p ^ 2 * X * Wfac ≤ 4 * Cχ2 * p ^ 2 * X * Wfac := by
        have h0 : 0 ≤ 2 * Cχ2 * p ^ 2 * X * Wfac := by positivity
        linarith
      have h4 : 2 * Cχ * p ^ 2 * X * (Yfac * ‖v₂‖) ≤ 2 * Cχ * p ^ 2 * X * Wfac := by
        have hW2 : X * (Yfac * ‖v₂‖) ≤ X * Wfac := mul_le_mul_of_nonneg_left hWfac2 hX0
        have hc := mul_le_mul_of_nonneg_left hW2 (by positivity : 0 ≤ 2 * Cχ * p ^ 2)
        calc 2 * Cχ * p ^ 2 * X * (Yfac * ‖v₂‖) =
              (2 * Cχ * p ^ 2) * (X * (Yfac * ‖v₂‖)) := by ring
          _ ≤ (2 * Cχ * p ^ 2) * (X * Wfac) := hc
          _ = 2 * Cχ * p ^ 2 * X * Wfac := by ring
      have hXW0 : 0 ≤ X * Wfac := hXW
      have hA2 : 0 ≤ Cχ2 * p ^ 2 * X * Wfac := by positivity
      have hA1 : 0 ≤ Cχ2 * p * X * Wfac := by positivity
      have hR : (2 * Cχ2 * p + Cχ * p + 4 * Cχ2 * p ^ 2 + 2 * Cχ * p ^ 2) * X * Wfac =
          2 * (Cχ2 * p * X * Wfac) + Cχ * p * X * Wfac +
            4 * (Cχ2 * p ^ 2 * X * Wfac) + 2 * Cχ * p ^ 2 * X * Wfac := by ring
      rw [hR]
      linarith [h1, h2, h2b, h4, hA2, hA1, mul_nonneg hB20 hXW]
    have hleft : |c'| * ‖crossPos ℓ (crossPos u W)‖ ≤
        (1 / 2) * Cχ2 * |r'| * n / B ^ 2 * (p * B * B ^ (-α)) +
          (1 / 2) * Cχ * |n'| / B ^ 2 * (p * B * B ^ (-α)) +
          Cχ * n * |b'| / B ^ 3 * (p * B * B ^ (-α)) := by
      have hleft0 := hT3a
      rw [hsplit] at hleft0
      exact hleft0
    exact le_trans (le_trans hleft hcombined) hcoef_bounds
  -- T4
  have hcoef_abs : |coef| ≤ Cχ / B := by
    have hcoef_val : coef = (1 / 2) * f' * r / B := by
      rw [hcoef, hr]
      field_simp [hBpos.ne']
    rw [hcoef_val]
    have hr0 : 0 ≤ r := by rw [hr]; exact hratio0
    simp only [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      abs_of_pos hBpos, abs_of_nonneg hr0]
    have hrle : r ≤ 2 := hn_ratio_le
    have hf' := hf'le
    have hnum : (1 / 2) * |f'| * r ≤ (1 / 2) * Cχ * 2 := by
      have hstep : (1 / 2) * |f'| ≤ (1 / 2) * Cχ :=
        mul_le_mul_of_nonneg_left hf' (by norm_num)
      have hc2 : 0 ≤ (1 / 2) * Cχ := mul_nonneg (by norm_num) hCχ0
      calc (1 / 2) * |f'| * r ≤ ((1 / 2) * Cχ) * r :=
            mul_le_mul_of_nonneg_right hstep hr0
        _ ≤ ((1 / 2) * Cχ) * 2 := mul_le_mul_of_nonneg_left hrle hc2
        _ = (1 / 2) * Cχ * 2 := by ring
    have hcalc : (1 / 2) * Cχ * 2 / B = Cχ / B := by field_simp [hBpos.ne']
    rw [← hcalc]
    exact div_le_div_of_nonneg_right hnum hBpos.le
  have hT4a : ‖coef • crossPos ℓ' (crossPos u W)‖ ≤
      Cχ * radiusGradDerivConst row * X * Wfac := by
    rw [norm_smul, Real.norm_eq_abs]
    have hcross : ‖crossPos ℓ' (crossPos u W)‖ ≤ ‖ℓ'‖ * (‖u‖ * ‖W‖) := by
      calc _ ≤ ‖ℓ'‖ * ‖crossPos u W‖ := norm_crossPos_le _ _
        _ ≤ ‖ℓ'‖ * (‖u‖ * ‖W‖) := by gcongr; exact norm_crossPos_le _ _
    have hmul := mul_le_mul hcoef_abs hcross (norm_nonneg _)
      (div_nonneg hCχ0 hBpos.le)
    have hstep : |coef| * ‖crossPos ℓ' (crossPos u W)‖ ≤
        (Cχ / B) * ((radiusGradDerivConst row * B / ρ * ‖v₂‖) * B ^ (-α)) := by
      have hcross2 : ‖crossPos ℓ' (crossPos u W)‖ ≤
          (radiusGradDerivConst row * B / ρ * ‖v₂‖) * B ^ (-α) := by
        have hg2 := hgrad2
        calc ‖crossPos ℓ' (crossPos u W)‖
            ≤ ‖ℓ'‖ * (‖u‖ * ‖W‖) := hcross
          _ = (‖ℓ'‖ * ‖W‖) * ‖u‖ := by ring
          _ ≤ (radiusGradDerivConst row * B / ρ * ‖v₂‖) * B ^ (-α) := by
              have hA := mul_le_mul hg2 hu_le (norm_nonneg _)
                (by positivity : 0 ≤ radiusGradDerivConst row * B / ρ * ‖v₂‖)
              simpa [mul_assoc] using hA
      exact mul_le_mul hcoef_abs hcross2 (norm_nonneg _) (div_nonneg hCχ0 hBpos.le)
    calc |coef| * ‖crossPos ℓ' (crossPos u W)‖
        ≤ (Cχ / B) * ((radiusGradDerivConst row * B / ρ * ‖v₂‖) * B ^ (-α)) := hstep
      _ = Cχ * radiusGradDerivConst row * X * (Yfac * ‖v₂‖) := by
          have hpow1 : B ^ (-(1 + α)) = B ^ (-α) / B := hBinvpow1
          rw [hX, hYfac, hpow1]
          field_simp [hBpos.ne', hρpos.ne']
      _ ≤ Cχ * radiusGradDerivConst row * X * Wfac := by
          have hcoef2 : 0 ≤ Cχ * radiusGradDerivConst row * X := by positivity
          exact mul_le_mul_of_nonneg_left hWfac2 hcoef2
  have hT4b : ‖coef • crossPos ℓ (crossPos u' W)‖ ≤ Cχ * p * Ck * X * Wfac := by
    rw [norm_smul, Real.norm_eq_abs]
    have hcross : ‖crossPos ℓ (crossPos u' W)‖ ≤ (p * B) * (Ck * X * ‖v₁‖) := by
      calc ‖crossPos ℓ (crossPos u' W)‖ ≤ ‖ℓ‖ * ‖crossPos u' W‖ := norm_crossPos_le _ _
        _ ≤ ‖ℓ‖ * (‖u'‖ * ‖W‖) := by gcongr; exact norm_crossPos_le _ _
        _ = (‖ℓ‖ * ‖W‖) * ‖u'‖ := by ring
        _ ≤ (p * B) * (Ck * X * ‖v₁‖) :=
            mul_le_mul hℓW_le hu'_le (norm_nonneg _) (by positivity)
    have hmul := mul_le_mul hcoef_abs hcross (norm_nonneg _) (div_nonneg hCχ0 hBpos.le)
    have hstep : |coef| * ‖crossPos ℓ (crossPos u' W)‖ ≤
        (Cχ / B) * ((p * B) * (Ck * X * ‖v₁‖)) := hmul
    calc |coef| * ‖crossPos ℓ (crossPos u' W)‖
        ≤ (Cχ / B) * ((p * B) * (Ck * X * ‖v₁‖)) := hstep
      _ = Cχ * p * Ck * X * ‖v₁‖ := by
          field_simp [hBpos.ne']
      _ ≤ Cχ * p * Ck * X * Wfac := by
          have hcoef2 : 0 ≤ Cχ * p * Ck * X := by positivity
          exact mul_le_mul_of_nonneg_left hWfac1 hcoef2
  have hT4c : ‖coef • crossPos ℓ (crossPos u v₂)‖ ≤
      Cχ * p * X * (Yfac * ‖v₂‖) := by
    rw [norm_smul, Real.norm_eq_abs]
    have hcross : ‖crossPos ℓ (crossPos u v₂)‖ ≤ (p * B / ρ) * (B ^ (-α) * ‖v₂‖) := by
      calc ‖crossPos ℓ (crossPos u v₂)‖ ≤ ‖ℓ‖ * ‖crossPos u v₂‖ := norm_crossPos_le _ _
        _ ≤ ‖ℓ‖ * (‖u‖ * ‖v₂‖) := by gcongr; exact norm_crossPos_le _ _
        _ = ‖ℓ‖ * (‖u‖ * ‖v₂‖) := rfl
        _ ≤ (p * B / ρ) * (B ^ (-α) * ‖v₂‖) := by
            have hA := mul_le_mul hℓ_le hu_le (by positivity : 0 ≤ ‖u‖) (by positivity)
            have hB1 := mul_le_mul hℓ_le (mul_le_mul hu_le le_rfl (norm_nonneg _) (by positivity))
              (by positivity) (by positivity)
            -- do direct refine
            have hL : ‖ℓ‖ ≤ p * B / ρ := hℓ_le
            have hU : ‖u‖ ≤ B ^ (-α) := hu_le
            have hstep : ‖ℓ‖ * (‖u‖ * ‖v₂‖) =
                (‖ℓ‖ * ‖u‖) * ‖v₂‖ := by ring
            rw [hstep]
            have hprod : ‖ℓ‖ * ‖u‖ ≤ (p * B / ρ) * B ^ (-α) :=
              mul_le_mul hL hU (norm_nonneg _) (by positivity)
            calc (‖ℓ‖ * ‖u‖) * ‖v₂‖
                ≤ ((p * B / ρ) * B ^ (-α)) * ‖v₂‖ :=
                  mul_le_mul_of_nonneg_right hprod (norm_nonneg v₂)
              _ = (p * B / ρ) * (B ^ (-α) * ‖v₂‖) := by ring
    have hmul := mul_le_mul hcoef_abs hcross (norm_nonneg _) (div_nonneg hCχ0 hBpos.le)
    calc |coef| * ‖crossPos ℓ (crossPos u v₂)‖
        ≤ (Cχ / B) * ((p * B / ρ) * (B ^ (-α) * ‖v₂‖)) := hmul
      _ = Cχ * p * X * (Yfac * ‖v₂‖) := by
          have hpow1 : B ^ (-(1 + α)) = B ^ (-α) / B := hBinvpow1
          rw [hX, hYfac, hpow1]
          field_simp [hBpos.ne', hρpos.ne']
  have hT4 : ‖coef • (crossPos ℓ' (crossPos u W) +
        crossPos ℓ (crossPos u' W + crossPos u v₂))‖ ≤
      (Cχ * p * Ck + (Cχ * radiusGradDerivConst row + Cχ * p)) * X * Wfac := by
    have hb2 : ‖coef • crossPos ℓ (crossPos u' W + crossPos u v₂)‖ ≤
        Cχ * p * Ck * X * Wfac + Cχ * p * X * (Yfac * ‖v₂‖) := by
      have hlin : crossPos ℓ (crossPos u' W + crossPos u v₂) =
          crossPos ℓ (crossPos u' W) + crossPos ℓ (crossPos u v₂) :=
        (crossPosLeftL ℓ).map_add _ _
      rw [hlin, smul_add]
      have htri := norm_add_le
        (coef • crossPos ℓ (crossPos u' W))
        (coef • crossPos ℓ (crossPos u v₂))
      exact le_trans htri (add_le_add hT4b hT4c)
    have hb2' : ‖coef • crossPos ℓ (crossPos u' W + crossPos u v₂)‖ ≤
        (Cχ * p * Ck + Cχ * p) * X * Wfac := by
      have hlast : Cχ * p * X * (Yfac * ‖v₂‖) ≤ Cχ * p * X * Wfac := by
        have hcoef2 : 0 ≤ Cχ * p * X := by positivity
        exact mul_le_mul_of_nonneg_left hWfac2 hcoef2
      have h1 := hb2
      have hsumle : Cχ * p * Ck * X * Wfac + Cχ * p * X * (Yfac * ‖v₂‖) ≤
          Cχ * p * Ck * X * Wfac + Cχ * p * X * Wfac := by linarith
      exact le_trans h1 (le_trans hsumle (le_of_eq (by ring)))
    rw [smul_add]
    have htri := norm_add_le
      (coef • crossPos ℓ' (crossPos u W))
      (coef • crossPos ℓ (crossPos u' W + crossPos u v₂))
    calc ‖coef • crossPos ℓ' (crossPos u W) +
          coef • crossPos ℓ (crossPos u' W + crossPos u v₂)‖
        ≤ ‖coef • crossPos ℓ' (crossPos u W)‖ +
            ‖coef • crossPos ℓ (crossPos u' W + crossPos u v₂)‖ := htri
      _ ≤ Cχ * radiusGradDerivConst row * X * Wfac +
            (Cχ * p * Ck + Cχ * p) * X * Wfac := add_le_add hT4a hb2'
      _ = (Cχ * p * Ck + (Cχ * radiusGradDerivConst row + Cχ * p)) * X * Wfac := by ring
  -- combine T1..T4
  have htri1 := norm_add_le (a' • u) ((1 - smoothExtend χ r) • u')
  have htri2 := norm_add_le (a' • u + (1 - smoothExtend χ r) • u')
    (c' • crossPos ℓ (crossPos u W))
  have htri3 := norm_add_le
    (a' • u + (1 - smoothExtend χ r) • u' + c' • crossPos ℓ (crossPos u W))
    (coef • (crossPos ℓ' (crossPos u W) +
      crossPos ℓ (crossPos u' W + crossPos u v₂)))
  have hD_le : ‖a' • u + (1 - smoothExtend χ r) • u' +
        c' • crossPos ℓ (crossPos u W) +
        coef • (crossPos ℓ' (crossPos u W) +
          crossPos ℓ (crossPos u' W + crossPos u v₂))‖ ≤
      ‖a' • u‖ + ‖(1 - smoothExtend χ r) • u'‖ +
        ‖c' • crossPos ℓ (crossPos u W)‖ +
        ‖coef • (crossPos ℓ' (crossPos u W) +
          crossPos ℓ (crossPos u' W + crossPos u v₂))‖ := by
    calc _ ≤ ‖a' • u + (1 - smoothExtend χ r) • u' +
            c' • crossPos ℓ (crossPos u W)‖ + _ := htri3
      _ ≤ (‖a' • u + (1 - smoothExtend χ r) • u'‖ +
            ‖c' • crossPos ℓ (crossPos u W)‖) + _ := by gcongr
      _ ≤ ((‖a' • u‖ + ‖(1 - smoothExtend χ r) • u'‖) +
            ‖c' • crossPos ℓ (crossPos u W)‖) + _ := by gcongr
      _ = _ := by ring
  have hsum_bound : ‖a' • u‖ + ‖(1 - smoothExtend χ r) • u'‖ +
      ‖c' • crossPos ℓ (crossPos u W)‖ +
      ‖coef • (crossPos ℓ' (crossPos u W) +
        crossPos ℓ (crossPos u' W + crossPos u v₂))‖ ≤
      (Cχ * (1 + 2 * p) + Ck + (2 * Cχ2 * p + Cχ * p) +
        (4 * Cχ2 * p ^ 2 + 2 * Cχ * p ^ 2) + Cχ * p * Ck +
        (Cχ * radiusGradDerivConst row + Cχ * p)) * X * Wfac := by
    have hR2 : (Cχ * (1 + 2 * p) + Ck + (2 * Cχ2 * p + Cχ * p) +
        (4 * Cχ2 * p ^ 2 + 2 * Cχ * p ^ 2) + Cχ * p * Ck +
        (Cχ * radiusGradDerivConst row + Cχ * p)) * X * Wfac =
        Cχ * (1 + 2 * p) * X * Wfac + Ck * X * Wfac +
          (2 * Cχ2 * p + Cχ * p + 4 * Cχ2 * p ^ 2 + 2 * Cχ * p ^ 2) * X * Wfac +
          (Cχ * p * Ck + (Cχ * radiusGradDerivConst row + Cχ * p)) * X * Wfac := by ring
    rw [hR2]
    linarith [hT1, hT2, hT3, hT4]
  have hmain := le_trans hD_le hsum_bound
  -- absorb the `1` in Cbig
  have hsum_le_Cbig : Cχ * (1 + 2 * p) + Ck + (2 * Cχ2 * p + Cχ * p) +
        (4 * Cχ2 * p ^ 2 + 2 * Cχ * p ^ 2) + Cχ * p * Ck +
        (Cχ * radiusGradDerivConst row + Cχ * p) ≤ Cbig := by
    rw [hCbig_eq]
    linarith [mul_nonneg hX0 hWfac0]
  calc ‖predictionQLineDeriv α χ row N lval Y W v₁ v₂‖
      ≤ (Cχ * (1 + 2 * p) + Ck + (2 * Cχ2 * p + Cχ * p) +
        (4 * Cχ2 * p ^ 2 + 2 * Cχ * p ^ 2) + Cχ * p * Ck +
        (Cχ * radiusGradDerivConst row + Cχ * p)) * X * Wfac := hmain
    _ ≤ Cbig * X * Wfac := by
        have h0 : 0 ≤ X * Wfac := mul_nonneg hX0 hWfac0
        simpa [mul_assoc] using mul_le_mul_of_nonneg_right hsum_le_Cbig h0
    _ = Cbig * B ^ (-(1 + α)) * (‖v₁‖ + B * ρ⁻¹ * ‖v₂‖) := by
        rw [hX, hWfac, hYfac]
        field_simp [hρpos.ne']

end RieszChaos
