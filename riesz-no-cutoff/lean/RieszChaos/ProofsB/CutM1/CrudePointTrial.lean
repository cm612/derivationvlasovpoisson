module

public import RieszChaos.ProofsB.CutM1.CrudeVarTrial
public import RieszChaos.ProofsB.CutM1.WeightDefs
public import RieszChaos.ProofsB.CutM1.Phi

/-!
# Pointwise deterministic crude bound for `cut_LT` (general symbol)

All constants are made explicit in `cutCrudeSeq`, so the main theorem can
prove their polynomial dependence in `N` by `PolyBounded` combinators.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology InnerProductSpace

namespace RieszChaos.ProofsB.CutM1

open RieszChaos
open RieszChaos.ProofsB
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S11

lemma m1_jb_pow_le_cutCrudeWeight (exp : ℕ) {N : ℕ} (hN : 1 ≤ N) (Z : Config N)
    (l : Fin N) :
    japaneseBracket (Z l) ^ exp ≤ cutCrudeWeight exp Z := by
  unfold cutCrudeWeight
  have hnn : ∀ k ∈ (Finset.univ : Finset (Fin N)), 0 ≤ japaneseBracket (Z k) ^ exp :=
    fun k _ => pow_nonneg (by linarith [RieszChaos.Proofs.pr_jb_one_le (Z k)]) _
  have h := Finset.single_le_sum (f := fun k : Fin N => japaneseBracket (Z k) ^ exp)
    hnn (Finset.mem_univ l)
  linarith

lemma m1_truncKernel_le_signA_power
    {row : ScalesRow} (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N)
    {l : ℕ} (hl2 : 2 ≤ l) (hl3 : l ≤ 3) (Y : Pos) :
    truncKernel row N (l : ℝ) Y ≤
      (signA row N) ^ (-(3 - (row.d : ℝ))) := by
  have ha : 0 < signA row N := lengthScale_pos (row.a : ℝ) hN
  have ha1 : signA row N ≤ 1 := by
    unfold signA lengthScale
    have haexp : 0 ≤ (row.a : ℝ) := by
      rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN) (by linarith)
  have hd1 : (row.d : ℝ) < 1 := predictionRow_d_lt_one row hrow
  have hl2' : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl2
  have hpow : (signA row N + ‖Y‖) ^ (-((l : ℝ) - (row.d : ℝ))) ≤
      (signA row N) ^ (-((l : ℝ) - (row.d : ℝ))) := by
    refine Real.rpow_le_rpow_of_nonpos ha (le_add_of_nonneg_right (norm_nonneg Y)) ?_
    linarith
  have hpow' : (signA row N) ^ (-((l : ℝ) - (row.d : ℝ))) ≤
      (signA row N) ^ (-(3 - (row.d : ℝ))) := by
    refine Real.rpow_le_rpow_of_exponent_ge ha ha1 ?_
    have hl' : (l : ℝ) ≤ 3 := by exact_mod_cast hl3
    linarith
  unfold truncKernel
  rw [show -((l : ℝ)) + (row.d : ℝ) = -((l : ℝ) - (row.d : ℝ)) by ring]
  split_ifs with h
  · rw [mul_one]
    exact hpow.trans hpow'
  · rw [mul_zero]
    exact Real.rpow_nonneg ha.le _

lemma m1_velocity_sub_norm_le (d1 d2 : Phase) :
    ‖velocity d1 - velocity d2‖ ≤ ‖d1‖ + ‖d2‖ := by
  calc ‖velocity d1 - velocity d2‖
      ≤ ‖velocity d1‖ + ‖velocity d2‖ := norm_sub_le _ _
    _ ≤ ‖d1‖ + ‖d2‖ := add_le_add
        (by rw [Prod.norm_def]; exact le_max_right _ _)
        (by rw [Prod.norm_def]; exact le_max_right _ _)

lemma m1_position_sub_norm_le (d1 d2 : Phase) :
    ‖position d1 - position d2‖ ≤ ‖d1‖ + ‖d2‖ := by
  calc ‖position d1 - position d2‖
      ≤ ‖position d1‖ + ‖position d2‖ := norm_sub_le _ _
    _ ≤ ‖d1‖ + ‖d2‖ := add_le_add
        (by rw [Prod.norm_def]; exact le_max_left _ _)
        (by rw [Prod.norm_def]; exact le_max_left _ _)

lemma m1_norm_fderiv_cutV_le_signW
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {Cχ : ℝ} (hCχ0 : 0 ≤ Cχ)
    (hCχ : ∀ r : ℝ, 0 < r → |deriv χ r| ≤ Cχ) {w : ℝ} (hw : 0 < w) (W : Pos) :
    ‖fderiv ℝ (fun W' : Pos => 1 - χ (‖W'‖ / w)) W‖ ≤ Cχ / w := by
  have hcut := RieszChaos.N2.norm_fderiv_cutV_le (χ := χ) hχ hCχ0 hCχ hw W
  by_cases hW : ‖W‖ ≤ 2 * w
  · rw [if_pos hW] at hcut; exact hcut
  · rw [if_neg hW] at hcut
    have hnn : 0 ≤ Cχ / w := by positivity
    linarith

/-- Explicit sequence bounding the pointwise crude constant. -/
noncomputable def m1_cutCrudeSeq (α : ℝ) (row : ScalesRow) (χ : ℝ → ℝ)
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ)
    (M Ca Ka Cχ Cvar Kvar : ℝ) (exp : ℕ)
    (fieldBound : ℝ) (N : ℕ) : ℝ :=
  let Cmax := max fieldBound (qValBound α hα hχ row N)
  let Cp := 5 * (1 + Cmax)
  let Cd := 2 * Cvar * (N : ℝ) ^ Kvar
  let CC := (3 : ℝ) ^ (3 - (row.d : ℝ)) * (4 * (2 + α) + 6 * Cχ)
  Ca * (N : ℝ) ^ Ka * Cp ^ exp * Cd *
    (signA row N) ^ (-(3 - (row.d : ℝ))) *
    (2 * CC + 4 + 8 * (Cχ / signW row N))

theorem m1_cut_LT_crude_pointwise
    (D : CutTrial) (n : ℕ) {N : ℕ} (hN : 1 ≤ N)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) D.T) (i j : Fin N) (hij : i ≠ j)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) (signH D.row N)) (Z : Config N)
    (hsmall : signA D.row N + 2 * signRstar D.row N ≤ 1)
    (h2R : 2 * signRstar D.row N ≤ 1 / 2)
    (hRw : signRstar D.row N ≤ signW D.row N)
    {Cχ : ℝ} (hCχ0 : 0 ≤ Cχ) (hCχ : ∀ r : ℝ, 0 < r → |deriv D.χ r| ≤ Cχ)
    (exp : ℕ) {Ca Ka : ℝ} (hCa0 : 0 ≤ Ca)
    (ha_val : ∀ t ∈ profileTimeInterval D.T, ∀ z : Phase,
      ‖D.a N t z‖ ≤ Ca * (N : ℝ) ^ Ka * japaneseBracket z ^ exp)
    (ha_der : ∀ t ∈ profileTimeInterval D.T, ∀ z : Phase,
      ‖fderiv ℝ (D.a N t) z‖ ≤ Ca * (N : ℝ) ^ Ka * japaneseBracket z ^ exp)
    (ha_diff : ∀ t ∈ profileTimeInterval D.T, Differentiable ℝ (D.a N t))
    {CE M Cvar Kvar : ℝ} (hCE0 : 0 ≤ CE) (hM0 : 0 ≤ M) (hCvar0 : 0 ≤ Cvar)
    (hfield : ContinuousOn (fun p : ℝ × Pos => rieszField D.α D.g p.1 p.2)
      (profileTimeInterval D.T ×ˢ (Set.univ : Set Pos)))
    (hCEbound : ∀ t ∈ profileTimeInterval D.T, ∀ x : Pos,
      ‖rieszField D.α D.g t x‖ ≤ CE)
    (hMs : ∀ r ∈ profileTimeInterval D.T, ∀ z z' : Phase,
      dist (D.flow.Φ r s z) (D.flow.Φ r s z') ≤ M * dist z z')
    (hvar : ∀ (start : Fin N), ∀ u' ∈ Set.Icc (0 : ℝ) (signH D.row N),
      ∀ Z' : Config N,
        ‖S10Corrected.testedVariationTs D.α D.T D.χ D.row D.flow.Φ n s N i j start n u' Z'‖ ≤
          Cvar * (N : ℝ) ^ Kvar * crudeH D.α Z') :
    |cut_LT D.flow (D.a N) D.χ D.row n s i j u Z| ≤
      m1_cutCrudeSeq D.α D.row D.χ D.hα D.hχ M Ca Ka Cχ Cvar Kvar exp CE N *
        cutCrudeWeight exp Z * crudeH D.α Z := by

  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hN)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hw : 0 < signW D.row N := lengthScale_pos (D.row.w : ℝ) hN
  have ha_pos : 0 < signA D.row N := lengthScale_pos (D.row.a : ℝ) hN
  have hsignH1 : signH D.row N ≤ 1 := signH_le_one'' D.row D.hrow hN
  have hu1 : u ≤ 1 := le_trans hu.2 hsignH1
  have htime : s + u ∈ profileTimeInterval D.T :=
    ⟨by linarith [hs.1, hu.1], by linarith [hs.2, hu1]⟩
  have huIcc : u ∈ Set.Icc (0 : ℝ) (signH D.row N) := hu
  -- Uniform coordinate-Lipschitz constants (needed only for `Tconst`'s
  -- nonnegativity; not used in the final bound).
  let Lq : ℝ := qLipConst D.α D.row D.χ D.hχ N
  have hLqSpec := predictionQ_lipschitz_lval_const (α := D.α) (χ := D.χ) (row := D.row)
    D.hα D.hχ D.hrow hN
  have hLq0 : 0 ≤ Lq := hLqSpec.1
  let B : ℝ := bgLip Lq M n
  have hB0 : 0 ≤ B := bgLip_nonneg hLq0 hM0 n
  let Tconst : ℝ := bgAdj Lq B M n
  have hT0 : 0 ≤ Tconst := bgAdj_nonneg hLq0 hB0 hM0 n
  let Cmax : ℝ := max (CE) (qValBound D.α D.hα D.hχ D.row N)
  have hCmax0 : 0 ≤ Cmax := by
    dsimp [Cmax]
    exact le_trans (hCE0) (le_max_left _ _)
  let CpN : ℝ := 5 * (1 + Cmax)
  have hCpN0 : 0 ≤ CpN := by dsimp [CpN]; positivity
  let H : ℝ := crudeH D.α Z
  have hH1 : 1 ≤ H := m1_one_le_crudeH Z
  have hH0 : 0 ≤ H := le_trans zero_le_one hH1
  -- Bounds for the two tested variations.
  have hVi := hvar i u hu Z
  have hVj := hvar j u hu Z
  let CdN : ℝ := 2 * Cvar * (N : ℝ) ^ Kvar
  have hCdN0 : 0 ≤ CdN := by
    dsimp [CdN]; exact mul_nonneg (mul_nonneg (by norm_num) hCvar0)
      (Real.rpow_nonneg hNpos.le _)
  have hVsum : ‖S10Corrected.testedVariationTs D.α D.T D.χ D.row D.flow.Φ n s N i j i n u Z‖ +
      ‖S10Corrected.testedVariationTs D.α D.T D.χ D.row D.flow.Φ n s N i j j n u Z‖ ≤
      CdN * H := by
    calc ‖S10Corrected.testedVariationTs D.α D.T D.χ D.row D.flow.Φ n s N i j i n u Z‖ +
          ‖S10Corrected.testedVariationTs D.α D.T D.χ D.row D.flow.Φ n s N i j j n u Z‖
        ≤ Cvar * (N : ℝ) ^ Kvar * H + Cvar * (N : ℝ) ^ Kvar * H := by
          simpa [H] using add_le_add hVi hVj
      _ = CdN * H := by dsimp [CdN]; ring
  -- Japanese-bracket bounds for the two predicted paths.
  let p1 : Phase := predictedPath D.α D.χ D.row D.flow.Φ n s N i j i u Z
  let p2 : Phase := predictedPath D.α D.χ D.row D.flow.Φ n s N i j j u Z
  let d1 : Phase := S10Corrected.testedVariationTs D.α D.T D.χ D.row D.flow.Φ n s N i j i n u Z
  let d2 : Phase := S10Corrected.testedVariationTs D.α D.T D.χ D.row D.flow.Φ n s N i j j n u Z
  let jb1 : ℝ := japaneseBracket (Z i)
  let jb2 : ℝ := japaneseBracket (Z j)
  have hjb10 : 0 ≤ jb1 := by linarith [RieszChaos.Proofs.pr_jb_one_le (Z i)]
  have hjb20 : 0 ≤ jb2 := by linarith [RieszChaos.Proofs.pr_jb_one_le (Z j)]
  have hp1 : japaneseBracket p1 ≤ CpN * jb1 := by
    have h := m1_japaneseBracket_testedPath_le (α := D.α) (T := D.T) (f := D.g) (χ := D.χ)
      (row := D.row) D.hα D.hχ D.hrow hfield D.hT CE hCE0 hCEbound D.flow.characteristic hN hs n i j i n huIcc Z
    have heq : p1 = testedPath D.α D.χ D.row D.flow.Φ n s N i j i n u Z :=
      predictedPath_left_eq_testedPath D.flow hij u Z
    simpa [p1, CpN, Cmax, jb1, heq] using h
  have hp2 : japaneseBracket p2 ≤ CpN * jb2 := by
    have h := m1_japaneseBracket_testedPath_le (α := D.α) (T := D.T) (f := D.g) (χ := D.χ)
      (row := D.row) D.hα D.hχ D.hrow hfield D.hT CE hCE0 hCEbound D.flow.characteristic hN hs n i j j n huIcc Z
    have heq : p2 = testedPath D.α D.χ D.row D.flow.Φ n s N i j j n u Z :=
      predictedPath_right_eq_testedPath D.flow hij u Z
    simpa [p2, CpN, Cmax, jb2, heq] using h
  let W : ℝ := cutCrudeWeight exp Z
  have hW1 : 1 ≤ W := one_le_cutCrudeWeight exp Z
  have hW0 : 0 ≤ W := le_trans zero_le_one hW1
  have hp1pow : japaneseBracket p1 ^ exp ≤ CpN ^ exp * W := by
    have hpow : japaneseBracket p1 ^ exp ≤ (CpN * jb1) ^ exp :=
      pow_le_pow_left₀ (by linarith [RieszChaos.Proofs.pr_jb_one_le p1]) hp1 exp
    have hjbp : jb1 ^ exp ≤ W := by
      simpa [W, jb1] using m1_jb_pow_le_cutCrudeWeight exp hN Z i
    calc japaneseBracket p1 ^ exp ≤ (CpN * jb1) ^ exp := hpow
      _ = CpN ^ exp * jb1 ^ exp := by rw [mul_pow]
      _ ≤ CpN ^ exp * W := mul_le_mul_of_nonneg_left hjbp (pow_nonneg hCpN0 _)
  have hp2pow : japaneseBracket p2 ^ exp ≤ CpN ^ exp * W := by
    have hpow : japaneseBracket p2 ^ exp ≤ (CpN * jb2) ^ exp :=
      pow_le_pow_left₀ (by linarith [RieszChaos.Proofs.pr_jb_one_le p2]) hp2 exp
    have hjbp : jb2 ^ exp ≤ W := by
      simpa [W, jb2] using m1_jb_pow_le_cutCrudeWeight exp hN Z j
    calc japaneseBracket p2 ^ exp ≤ (CpN * jb2) ^ exp := hpow
      _ = CpN ^ exp * jb2 ^ exp := by rw [mul_pow]
      _ ≤ CpN ^ exp * W := mul_le_mul_of_nonneg_left hjbp (pow_nonneg hCpN0 _)
  -- Symbol bounds at `s + u`.
  have hCaN0 : 0 ≤ Ca * (N : ℝ) ^ Ka :=
    mul_nonneg hCa0 (Real.rpow_nonneg hNpos.le _)
  have hCpow : Ca * (N : ℝ) ^ Ka * CpN ^ exp * W =
      Ca * (N : ℝ) ^ Ka * (CpN ^ exp * W) := by ring
  have hAb : ‖D.a N (s + u) p1 - D.a N (s + u) p2‖ ≤
      2 * (Ca * (N : ℝ) ^ Ka * CpN ^ exp * W) := by
    have h1 := ha_val (s + u) htime p1
    have h2 := ha_val (s + u) htime p2
    calc ‖D.a N (s + u) p1 - D.a N (s + u) p2‖
        ≤ ‖D.a N (s + u) p1‖ + ‖D.a N (s + u) p2‖ := norm_sub_le _ _
      _ ≤ Ca * (N : ℝ) ^ Ka * japaneseBracket p1 ^ exp +
            Ca * (N : ℝ) ^ Ka * japaneseBracket p2 ^ exp := add_le_add h1 h2
      _ ≤ Ca * (N : ℝ) ^ Ka * (CpN ^ exp * W) +
            Ca * (N : ℝ) ^ Ka * (CpN ^ exp * W) := by
          refine add_le_add ?_ ?_
          · exact mul_le_mul_of_nonneg_left hp1pow hCaN0
          · exact mul_le_mul_of_nonneg_left hp2pow hCaN0
      _ = 2 * (Ca * (N : ℝ) ^ Ka * CpN ^ exp * W) := by ring
  have hAd : ‖fderiv ℝ (D.a N (s + u)) p1 d1 - fderiv ℝ (D.a N (s + u)) p2 d2‖ ≤
      Ca * (N : ℝ) ^ Ka * CpN ^ exp * W * (CdN * H) := by
    have h1 := ha_der (s + u) htime p1
    have h2 := ha_der (s + u) htime p2
    have hnorm1 : ‖fderiv ℝ (D.a N (s + u)) p1 d1‖ ≤
        Ca * (N : ℝ) ^ Ka * CpN ^ exp * W * ‖d1‖ := by
      calc _ ≤ ‖fderiv ℝ (D.a N (s + u)) p1‖ * ‖d1‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (Ca * (N : ℝ) ^ Ka * japaneseBracket p1 ^ exp) * ‖d1‖ :=
            mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
        _ ≤ (Ca * (N : ℝ) ^ Ka * (CpN ^ exp * W)) * ‖d1‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp1pow hCaN0)
              (norm_nonneg _)
        _ = Ca * (N : ℝ) ^ Ka * CpN ^ exp * W * ‖d1‖ := by ring
    have hnorm2 : ‖fderiv ℝ (D.a N (s + u)) p2 d2‖ ≤
        Ca * (N : ℝ) ^ Ka * CpN ^ exp * W * ‖d2‖ := by
      calc _ ≤ ‖fderiv ℝ (D.a N (s + u)) p2‖ * ‖d2‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (Ca * (N : ℝ) ^ Ka * japaneseBracket p2 ^ exp) * ‖d2‖ :=
            mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
        _ ≤ (Ca * (N : ℝ) ^ Ka * (CpN ^ exp * W)) * ‖d2‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp2pow hCaN0)
              (norm_nonneg _)
        _ = Ca * (N : ℝ) ^ Ka * CpN ^ exp * W * ‖d2‖ := by ring
    have hcoef0 : 0 ≤ Ca * (N : ℝ) ^ Ka * CpN ^ exp * W := by
      have h1 : 0 ≤ Ca * (N : ℝ) ^ Ka * CpN ^ exp := mul_nonneg hCaN0 (pow_nonneg hCpN0 exp)
      exact mul_nonneg h1 hW0
    calc ‖fderiv ℝ (D.a N (s + u)) p1 d1 - fderiv ℝ (D.a N (s + u)) p2 d2‖
        ≤ ‖fderiv ℝ (D.a N (s + u)) p1 d1‖ + ‖fderiv ℝ (D.a N (s + u)) p2 d2‖ :=
          norm_sub_le _ _
      _ ≤ Ca * (N : ℝ) ^ Ka * CpN ^ exp * W * ‖d1‖ +
            Ca * (N : ℝ) ^ Ka * CpN ^ exp * W * ‖d2‖ := add_le_add hnorm1 hnorm2
      _ = Ca * (N : ℝ) ^ Ka * CpN ^ exp * W * (‖d1‖ + ‖d2‖) := by ring
      _ ≤ Ca * (N : ℝ) ^ Ka * CpN ^ exp * W * (CdN * H) :=
          mul_le_mul_of_nonneg_left (by simpa [d1, d2] using hVsum) hcoef0
  -- Force and cutoff scalar bounds.
  let Y : Pos := position p1 - position p2
  let k2 : ℝ := truncKernel D.row N 2 Y
  let k3 : ℝ := truncKernel D.row N 3 Y
  have hk20 : 0 ≤ k2 := by
    dsimp [k2]; unfold truncKernel; split_ifs <;> positivity
  have hk30 : 0 ≤ k3 := by
    dsimp [k3]; unfold truncKernel; split_ifs <;> positivity
  let CC : ℝ := (3 : ℝ) ^ (3 - (D.row.d : ℝ)) * (4 * (2 + D.α) + 6 * Cχ)
  have hCC0 : 0 ≤ CC := by
    dsimp [CC]
    refine mul_nonneg (Real.rpow_nonneg (by norm_num) _) ?_
    linarith [D.hα.1, hCχ0]
  have hFb : ‖predictionForce D.α D.χ D.row N Y‖ ≤ 4 * k2 := by
    simpa [Y, k2] using norm_predictionForce_le_k2 (α := D.α) D.hα D.hχ D.hrow D.hd hN hsmall Y
  have hDFnorm : ‖fderiv ℝ (predictionForce D.α D.χ D.row N) Y‖ ≤ CC * k3 := by
    simpa [CC, k3, Y] using
      norm_fderiv_predictionForce_le_k3 (α := D.α) D.hα D.hχ D.hrow D.hd hN h2R hCχ0 hCχ Y
  have hFd : ‖fderiv ℝ (predictionForce D.α D.χ D.row N) Y (position d1 - position d2)‖ ≤
      CC * k3 * (CdN * H) := by
    have hposle : ‖position d1 - position d2‖ ≤ ‖d1‖ + ‖d2‖ := m1_position_sub_norm_le d1 d2
    calc _ ≤ ‖fderiv ℝ (predictionForce D.α D.χ D.row N) Y‖ * ‖position d1 - position d2‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (CC * k3) * (‖d1‖ + ‖d2‖) :=
          mul_le_mul hDFnorm hposle (norm_nonneg _) (mul_nonneg hCC0 hk30)
      _ ≤ (CC * k3) * (CdN * H) := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hCC0 hk30)
          simpa [d1, d2] using hVsum
  have hGp : |1 - D.χ (‖velocity p1 - velocity p2‖ / signW D.row N)| ≤ 1 := by
    have hmem := D.hχ.mem_Icc (div_nonneg (norm_nonneg (velocity p1 - velocity p2)) hw.le)
    rw [abs_le]
    constructor <;> linarith [hmem.1, hmem.2]
  have hGd : |fderiv ℝ (fun W' : Pos => 1 - D.χ (‖W'‖ / signW D.row N))
      (velocity p1 - velocity p2) (velocity d1 - velocity d2)| ≤
      (Cχ / signW D.row N) * (CdN * H) := by
    have hcut' := m1_norm_fderiv_cutV_le_signW (χ := D.χ) D.hχ hCχ0 hCχ hw
      (velocity p1 - velocity p2)
    have hvel_d : ‖velocity d1 - velocity d2‖ ≤ ‖d1‖ + ‖d2‖ := m1_velocity_sub_norm_le d1 d2
    have h1 : ‖fderiv ℝ (fun W' : Pos => 1 - D.χ (‖W'‖ / signW D.row N))
        (velocity p1 - velocity p2) (velocity d1 - velocity d2)‖ ≤
        (Cχ / signW D.row N) * (CdN * H) := by
      calc _ ≤ ‖fderiv ℝ (fun W' : Pos => 1 - D.χ (‖W'‖ / signW D.row N))
            (velocity p1 - velocity p2)‖ * ‖velocity d1 - velocity d2‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (Cχ / signW D.row N) * (‖d1‖ + ‖d2‖) :=
            mul_le_mul hcut' hvel_d (norm_nonneg _) (by positivity)
        _ ≤ (Cχ / signW D.row N) * (CdN * H) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            simpa [d1, d2] using hVsum
    exact (Real.norm_eq_abs _).symm.trans_le h1
  -- Scalar assembly and simplification.
  let S : ℝ := (signA D.row N) ^ (-(3 - (D.row.d : ℝ)))
  have hS0 : 0 ≤ S := Real.rpow_nonneg ha_pos.le _
  have hk2S : k2 ≤ S := by
    simpa [k2, Y, S] using m1_truncKernel_le_signA_power (row := D.row) D.hrow hN
      (l := 2) (by norm_num) (by norm_num) Y
  have hk3S : k3 ≤ S := by
    simpa [k3, Y, S] using m1_truncKernel_le_signA_power (row := D.row) D.hrow hN
      (l := 3) (by norm_num) (by norm_num) Y
  have hdiff_au : DifferentiableAt ℝ (D.a N (s + u)) p1 :=
    (ha_diff (s + u) htime).differentiableAt
  have hdiff_au2 : DifferentiableAt ℝ (D.a N (s + u)) p2 :=
    (ha_diff (s + u) htime).differentiableAt
  have hscalar := fderiv_cutPhi_scalar_bound (α := D.α) D.hχ hN D.hrow
    (a := fun t z => D.a N t z) (s := s) (u := u) (p := (p1, p2)) (d := (d1, d2))
    hdiff_au hdiff_au2
    (Ab := 2 * (Ca * (N : ℝ) ^ Ka * CpN ^ exp * W))
    (Ad := Ca * (N : ℝ) ^ Ka * CpN ^ exp * W * (CdN * H))
    (Fb := 4 * k2) (Fd := CC * k3 * (CdN * H))
    (Gd := (Cχ / signW D.row N) * (CdN * H))
    hAb hAd hFb hFd hGp hGd
  have hcut := cut_LT_eq_fderiv_cutPhi D.flow (D.a N) D.χ D.row n s i j u Z
  have heqfun : (fun t z => D.a N t z) = D.a N := rfl
  rw [heqfun, ← hcut] at hscalar
  refine hscalar.trans ?_
  -- Collect the three terms.
  have hCaN0 : 0 ≤ Ca * (N : ℝ) ^ Ka :=
    mul_nonneg hCa0 (Real.rpow_nonneg hNpos.le _)
  have hCpow0 : 0 ≤ CpN ^ exp := pow_nonneg hCpN0 exp
  have hA0 : 0 ≤ Ca * (N : ℝ) ^ Ka * CpN ^ exp * W := by
    have h1 : 0 ≤ Ca * (N : ℝ) ^ Ka * CpN ^ exp := mul_nonneg hCaN0 hCpow0
    exact mul_nonneg h1 hW0
  have hD0 : 0 ≤ CdN * H := mul_nonneg hCdN0 hH0
  have hCchi0 : 0 ≤ Cχ / signW D.row N := by positivity
  let A0 : ℝ := Ca * (N : ℝ) ^ Ka * CpN ^ exp * W
  let D0 : ℝ := CdN * H
  have hA0' : 0 ≤ A0 := hA0
  have hD0' : 0 ≤ D0 := hD0
  have hT1 : (2 * A0) * (CC * k3 * D0) ≤ (2 * CC * S) * (A0 * D0) := by
    have hk : CC * k3 * D0 ≤ CC * S * D0 := by
      have h1 : CC * k3 ≤ CC * S := mul_le_mul_of_nonneg_left hk3S hCC0
      exact mul_le_mul_of_nonneg_right h1 hD0'
    have h2 : (2 * A0) * (CC * k3 * D0) ≤ (2 * A0) * (CC * S * D0) :=
      mul_le_mul_of_nonneg_left hk (by positivity)
    calc (2 * A0) * (CC * k3 * D0) ≤ (2 * A0) * (CC * S * D0) := h2
      _ = (2 * CC * S) * (A0 * D0) := by ring
  have hT2 : (A0 * D0) * (4 * k2) ≤ (4 * S) * (A0 * D0) := by
    have h := mul_le_mul_of_nonneg_left hk2S (by positivity : (0 : ℝ) ≤ 4)
    have h' : (4 * k2) ≤ 4 * S := by linarith
    calc (A0 * D0) * (4 * k2) ≤ (A0 * D0) * (4 * S) :=
          mul_le_mul_of_nonneg_left h' (mul_nonneg hA0' hD0')
      _ = (4 * S) * (A0 * D0) := by ring
  have hT3 : (2 * A0) * (4 * k2) * ((Cχ / signW D.row N) * D0) ≤
      (8 * (Cχ / signW D.row N)) * S * (A0 * D0) := by
    have h1 : (2 * A0) * (4 * k2) ≤ (2 * A0) * (4 * S) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : (2 * A0) * (4 * k2) * ((Cχ / signW D.row N) * D0) ≤
        (2 * A0) * (4 * S) * ((Cχ / signW D.row N) * D0) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    calc (2 * A0) * (4 * k2) * ((Cχ / signW D.row N) * D0)
        ≤ (2 * A0) * (4 * S) * ((Cχ / signW D.row N) * D0) := h2
      _ = (8 * (Cχ / signW D.row N)) * S * (A0 * D0) := by ring
  have hsum : (2 * A0) * (CC * k3 * D0) + (A0 * D0) * (4 * k2) +
      (2 * A0) * (4 * k2) * ((Cχ / signW D.row N) * D0) ≤
      (2 * CC + 4 + 8 * (Cχ / signW D.row N)) * S * (A0 * D0) := by
    have h12 := add_le_add hT1 hT2
    have h123 := add_le_add h12 hT3
    calc _ ≤ (2 * CC * S) * (A0 * D0) + (4 * S) * (A0 * D0) +
          (8 * (Cχ / signW D.row N)) * S * (A0 * D0) := h123
      _ = (2 * CC + 4 + 8 * (Cχ / signW D.row N)) * S * (A0 * D0) := by ring
  have hrewrite : (2 * A0) * (CC * k3 * D0) + (A0 * D0) * (4 * k2) +
      (2 * A0) * (4 * k2) * ((Cχ / signW D.row N) * D0) =
      2 * (Ca * (N : ℝ) ^ Ka * CpN ^ exp * W) * (CC * k3 * (CdN * H)) +
        Ca * (N : ℝ) ^ Ka * CpN ^ exp * W * (CdN * H) * (4 * k2) +
        2 * (Ca * (N : ℝ) ^ Ka * CpN ^ exp * W) * (4 * k2) *
          ((Cχ / signW D.row N) * (CdN * H)) := by
    dsimp [A0, D0]
  have hfin := hrewrite ▸ hsum
  have hseqeq : m1_cutCrudeSeq D.α D.row D.χ D.hα D.hχ M Ca Ka Cχ Cvar Kvar exp
      CE N * W * H =
      (2 * CC + 4 + 8 * (Cχ / signW D.row N)) * S * (A0 * D0) := by
    dsimp [m1_cutCrudeSeq, Cmax, CpN, CdN, CC, S, A0, D0, W, H]
    rw [show (3 : ℝ) ^ (3 - (D.row.d : ℝ)) * (4 * (2 + D.α) + 6 * Cχ) = CC from rfl]
    ring_nf
  rw [hseqeq]
  exact hfin

end RieszChaos.ProofsB.CutM1
