module

public import RieszChaos.ProofsB.CutBIII.CrudePoint
public import RieszChaos.ProofsB.S11.GoodComplement.CrudePoly

/-!
# General-D deterministic crude majorant for `cut_LT`

Uniform-in-`s` polynomial-in-`N` bound
`|cut_LT| ≤ C N^K * cutCrudeWeight exp Z * crudeH α Z`.
The only new analytic input is `CutTsDerivativeBound`; all other flow
estimates are the closed S5/S11 ones.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology InnerProductSpace

namespace RieszChaos.ProofsB.CutBIII

open RieszChaos
open RieszChaos.ProofsB
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S11

lemma cut_inv_signW_poly {row : ScalesRow} :
    PolyBounded (fun N : ℕ => (signW row N)⁻¹) := by
  refine PolyBounded.of_bound (PolyBounded.rpow (row.w : ℝ)) ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hpow_nn : 0 ≤ (N : ℝ) ^ (row.w : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg N) _
  rw [inv_signW_eq hN, abs_of_nonneg hpow_nn]

lemma cut_signA_power_poly (row : ScalesRow) (d : ℝ) :
    PolyBounded (fun N : ℕ => (signA row N) ^ (-d)) := by
  refine PolyBounded.of_bound (PolyBounded.rpow ((row.a : ℝ) * d)) ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hpow_nn : 0 ≤ (N : ℝ) ^ ((row.a : ℝ) * d) :=
    Real.rpow_nonneg (Nat.cast_nonneg N) _
  rw [signA_rpow_neg hN d, abs_of_nonneg hpow_nn]

/-- **General-D deterministic crude majorant from a direct crude bound on
`testedVariationTs`, uniform in `s ∈ [0,T]`.** -/
theorem cut_LT_crude_poly_uniform_of_var
    {α T : ℝ} {g : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T g} (n : ℕ) {a : ℕ → ℝ → Phase → Pos}
    (hbase : BaseProfile α T g) (hχ : SmoothCutoff χ) (hα : IsRieszExponent α)
    (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) ≤ 2 - α)
    (hSym : CutSymbolGrowth T a)
    (hvar : ∃ Cvar Kvar : ℝ, 0 ≤ Cvar ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (i j : Fin N), i ≠ j →
        ∀ (start : Fin N), ∀ u ∈ Set.Ioo (0 : ℝ) (signH row N), ∀ Z : Config N,
          ‖S10Corrected.testedVariationTs α T χ row flow.Φ n s N i j start n u Z‖ ≤
            Cvar * (N : ℝ) ^ Kvar * crudeH α Z) :
    ∃ C K : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (i j : Fin N), i ≠ j →
        ∀ u ∈ Set.Ioo (0 : ℝ) (signH row N), ∀ Z : Config N,
          |cut_LT flow (a N) χ row n s i j u Z| ≤
            C * (N : ℝ) ^ K * cutCrudeWeight hSym.exp Z * crudeH α Z := by
  obtain ⟨Cvar, Kvar, hCvar0, hvarEv⟩ := hvar
  obtain ⟨M, hM0, hMunif⟩ := cut_shifted_lipschitz_uniform hbase flow.characteristic
  obtain ⟨Cχ, hCχ0, hCχ⟩ := RieszChaos.N2.smoothCutoff_exists_deriv_bound hχ
  obtain ⟨Ca, Ka, hCa0, hSymEv⟩ := hSym.bound
  let CmaxF : ℕ → ℝ := fun N =>
    max (profileFieldBound hbase) (qValBound α hα hχ row N)
  have hCmaxF_poly : PolyBounded CmaxF := by
    have hsum := (PolyBounded.const (profileFieldBound hbase)).add
      (qValBound_poly α hα hχ (row := row))
    refine PolyBounded.of_bound hsum ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have h1 : 0 ≤ profileFieldBound hbase := profileFieldBound_nonneg hbase
    have h2 : 0 ≤ qValBound α hα hχ row N := qValBound_nonneg α hα hχ row N
    rw [abs_of_nonneg (le_trans h1 (le_max_left _ _)), abs_of_nonneg (add_nonneg h1 h2)]
    exact max_le (le_add_of_nonneg_right h2) (le_add_of_nonneg_left h1)
  have hCpF_poly : PolyBounded (fun N : ℕ => 5 * (1 + CmaxF N)) := by
    have h := (PolyBounded.const 5).mul ((PolyBounded.const 1).add hCmaxF_poly)
    simpa using h
  have hCpPow_poly : PolyBounded (fun N : ℕ => (5 * (1 + CmaxF N)) ^ hSym.exp) :=
    hCpF_poly.pow hSym.exp
  have hCaN_poly : PolyBounded (fun N : ℕ => Ca * (N : ℝ) ^ Ka) :=
    (PolyBounded.rpow Ka).const_mul Ca
  have hCdN_poly : PolyBounded (fun N : ℕ => 2 * Cvar * (N : ℝ) ^ Kvar) :=
    (PolyBounded.rpow Kvar).const_mul (2 * Cvar)
  have hS_poly : PolyBounded (fun N : ℕ =>
      (signA row N) ^ (-(3 - (row.d : ℝ)))) :=
    cut_signA_power_poly row (3 - (row.d : ℝ))
  have hCchi_poly : PolyBounded (fun N : ℕ => Cχ / signW row N) := by
    have h := (cut_inv_signW_poly (row := row)).const_mul Cχ
    refine PolyBounded.of_bound h ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [div_eq_mul_inv]
  let CC : ℝ := (3 : ℝ) ^ (3 - (row.d : ℝ)) * (4 * (2 + α) + 6 * Cχ)
  have hCC0 : 0 ≤ CC := by
    dsimp [CC]
    refine mul_nonneg (Real.rpow_nonneg (by norm_num) _) ?_
    linarith [hα.1, hCχ0]
  have hbr_poly : PolyBounded (fun N : ℕ =>
      2 * CC + 4 + 8 * (Cχ / signW row N)) :=
    ((PolyBounded.const (2 * CC)).add (PolyBounded.const 4)).add
      (hCchi_poly.const_mul 8)
  have hBig_poly : PolyBounded (fun N : ℕ =>
      Ca * (N : ℝ) ^ Ka * (5 * (1 + CmaxF N)) ^ hSym.exp *
        (2 * Cvar * (N : ℝ) ^ Kvar) *
        (signA row N) ^ (-(3 - (row.d : ℝ))) *
        (2 * CC + 4 + 8 * (Cχ / signW row N))) :=
    ((((hCaN_poly.mul hCpPow_poly).mul hCdN_poly).mul hS_poly).mul hbr_poly)
  have hSeq_poly : PolyBounded (fun N : ℕ =>
      cutCrudeSeq α row χ hα hχ M Ca Ka Cχ Cvar Kvar hSym.exp
        (profileFieldBound hbase) N) := by
    refine PolyBounded.of_bound hBig_poly ?_
    filter_upwards with N
    show |cutCrudeSeq α row χ hα hχ M Ca Ka Cχ Cvar Kvar hSym.exp
      (profileFieldBound hbase) N| ≤
      |Ca * (N : ℝ) ^ Ka * (5 * (1 + CmaxF N)) ^ hSym.exp *
        (2 * Cvar * (N : ℝ) ^ Kvar) *
        (signA row N) ^ (-(3 - (row.d : ℝ))) *
        (2 * CC + 4 + 8 * (Cχ / signW row N))|
    rw [show cutCrudeSeq α row χ hα hχ M Ca Ka Cχ Cvar Kvar hSym.exp
        (profileFieldBound hbase) N =
        Ca * (N : ℝ) ^ Ka * (5 * (1 + CmaxF N)) ^ hSym.exp *
          (2 * Cvar * (N : ℝ) ^ Kvar) *
          (signA row N) ^ (-(3 - (row.d : ℝ))) *
          (2 * CC + 4 + 8 * (Cχ / signW row N)) by
        simp only [cutCrudeSeq, CmaxF, CC]]
  obtain ⟨C, K, hC0, hCseqEv⟩ := hSeq_poly
  refine ⟨C, K, hC0, ?_⟩
  filter_upwards [eventually_ge_atTop 1, hSymEv, hvarEv, hCseqEv,
    eventually_scale_small row hrow, eventually_signRstar_le_signW row hrow]
    with N hN hSymN hvarN hCseqN hscale hRw
  intro s hs i j hij u hu Z
  have hCseq_nn : 0 ≤ cutCrudeSeq α row χ hα hχ M Ca Ka Cχ Cvar Kvar hSym.exp
      (profileFieldBound hbase) N := by
    have ha_pos : 0 < signA row N := lengthScale_pos (row.a : ℝ) hN
    have hw_pos : 0 < signW row N := lengthScale_pos (row.w : ℝ) hN
    have hCmax0 : 0 ≤ CmaxF N := by
      dsimp [CmaxF]
      exact le_trans (profileFieldBound_nonneg hbase) (le_max_left _ _)
    have hCp0 : 0 ≤ 5 * (1 + CmaxF N) := by positivity
    have hCd0 : 0 ≤ 2 * Cvar * (N : ℝ) ^ Kvar := by
      exact mul_nonneg (mul_nonneg (by norm_num) hCvar0)
        (Real.rpow_nonneg (Nat.cast_nonneg N) _)
    have hCpow0 : 0 ≤ (5 * (1 + CmaxF N)) ^ hSym.exp := pow_nonneg hCp0 _
    have hS0 : 0 ≤ (signA row N) ^ (-(3 - (row.d : ℝ))) :=
      Real.rpow_nonneg ha_pos.le _
    have hchi0 : 0 ≤ Cχ / signW row N := div_nonneg hCχ0 hw_pos.le
    have hCaN0 : 0 ≤ Ca * (N : ℝ) ^ Ka :=
      mul_nonneg hCa0 (Real.rpow_nonneg (Nat.cast_nonneg N) _)
    have hbr0 : 0 ≤ 2 * ((3 : ℝ) ^ (3 - (row.d : ℝ)) *
        (4 * (2 + α) + 6 * Cχ)) + 4 + 8 * (Cχ / signW row N) := by
      have hcc : 0 ≤ (3 : ℝ) ^ (3 - (row.d : ℝ)) * (4 * (2 + α) + 6 * Cχ) := by
        simpa [CC] using hCC0
      nlinarith [hcc, hchi0]
    simp only [cutCrudeSeq]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCaN0 hCpow0) hCd0) hS0) hbr0
  have hCseq_le : cutCrudeSeq α row χ hα hχ M Ca Ka Cχ Cvar Kvar hSym.exp
      (profileFieldBound hbase) N ≤ C * (N : ℝ) ^ K := by
    have h := hCseqN
    rwa [abs_of_nonneg hCseq_nn] at h
  have hmain := cut_LT_crude_pointwise (n := n) hα hχ hrow hd hbase hN
    hs i j hij hu Z hscale.1 hscale.2 hRw hCχ0 hCχ hSym.exp hCa0
    (fun t ht z => (hSymN t ht z).1)
    (fun t ht z => (hSymN t ht z).2)
    (hSym.differentiable N hN)
    hM0 hCvar0
    (fun r hr z z' => hMunif r hr s hs z z')
    (fun start u' hu' Z' => hvarN s hs i j hij start u' hu' Z')
  have hW1 : 1 ≤ cutCrudeWeight hSym.exp Z := one_le_cutCrudeWeight _ Z
  have hH1 : 1 ≤ crudeH α Z := one_le_crudeH Z
  have hW0 : 0 ≤ cutCrudeWeight hSym.exp Z := le_trans zero_le_one hW1
  have hH0 : 0 ≤ crudeH α Z := le_trans zero_le_one hH1
  calc |cut_LT flow (a N) χ row n s i j u Z|
      ≤ cutCrudeSeq α row χ hα hχ M Ca Ka Cχ Cvar Kvar hSym.exp
          (profileFieldBound hbase) N * cutCrudeWeight hSym.exp Z * crudeH α Z := hmain
    _ ≤ (C * (N : ℝ) ^ K) * cutCrudeWeight hSym.exp Z * crudeH α Z := by
        refine mul_le_mul_of_nonneg_right ?_ hH0
        exact mul_le_mul_of_nonneg_right hCseq_le hW0
    _ = C * (N : ℝ) ^ K * cutCrudeWeight hSym.exp Z * crudeH α Z := by ring

/-- **General-D deterministic crude majorant, uniform in `s ∈ [0,T]`.** -/
theorem cut_LT_crude_poly_uniform
    {α T : ℝ} {g : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T g} (n : ℕ) {a : ℕ → ℝ → Phase → Pos}
    (hbase : BaseProfile α T g) (hχ : SmoothCutoff χ) (hα : IsRieszExponent α)
    (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) ≤ 2 - α)
    (hSym : CutSymbolGrowth T a)
    (hTs : CutTsDerivativeBound α T g χ row flow n) :
    ∃ C K : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (i j : Fin N), i ≠ j →
        ∀ u ∈ Set.Ioo (0 : ℝ) (signH row N), ∀ Z : Config N,
          |cut_LT flow (a N) χ row n s i j u Z| ≤
            C * (N : ℝ) ^ K * cutCrudeWeight hSym.exp Z * crudeH α Z :=
  cut_LT_crude_poly_uniform_of_var (n := n) hbase hχ hα hrow hd hSym
    (exists_testedVariationTs_bound (n := n) hα hχ hrow hd hbase hTs)

/-- Single-`s` form, matching the shape of `eventually_predictionLT_crude_poly`. -/
theorem cut_LT_crude_poly
    {α T : ℝ} {g : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T g} (n : ℕ) {a : ℕ → ℝ → Phase → Pos}
    (hbase : BaseProfile α T g) (hχ : SmoothCutoff χ) (hα : IsRieszExponent α)
    (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) ≤ 2 - α)
    (hSym : CutSymbolGrowth T a)
    (hTs : CutTsDerivativeBound α T g χ row flow n)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) :
    ∃ C K : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (i j : Fin N), i ≠ j →
        ∀ u ∈ Set.Ioo (0 : ℝ) (signH row N), ∀ Z : Config N,
          |cut_LT flow (a N) χ row n s i j u Z| ≤
            C * (N : ℝ) ^ K * cutCrudeWeight hSym.exp Z * crudeH α Z := by
  obtain ⟨C, K, hC0, hU⟩ := cut_LT_crude_poly_uniform (n := n)
    hbase hχ hα hrow hd hSym hTs
  refine ⟨C, K, hC0, ?_⟩
  filter_upwards [hU] with N hN
  intro i j hij u hu Z
  exact hN s hs i j hij u hu Z

end RieszChaos.ProofsB.CutBIII
