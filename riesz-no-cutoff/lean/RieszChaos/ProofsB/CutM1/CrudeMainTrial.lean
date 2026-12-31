module

public import RieszChaos.ProofsB.CutM1.CrudePointTrial
public import RieszChaos.ProofsB.CutM1.CrudeVarTrial
public import RieszChaos.ProofsB.S11.GoodComplement.CrudePoly

/-!
# General-trial deterministic crude majorant for `cut_LT`

Uniform-in-`s` polynomial-in-`N` bound
`|cut_LT| ≤ C N^K * cutCrudeWeight exp Z * crudeH α Z`,
valid for every `CutTrial` on the closed offset interval `[0, signH]`.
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

lemma m1_cut_inv_signW_poly {row : ScalesRow} :
    PolyBounded (fun N : ℕ => (signW row N)⁻¹) := by
  refine PolyBounded.of_bound (PolyBounded.rpow (row.w : ℝ)) ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hpow_nn : 0 ≤ (N : ℝ) ^ (row.w : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg N) _
  rw [inv_signW_eq hN, abs_of_nonneg hpow_nn]

lemma m1_cut_signA_power_poly (row : ScalesRow) (d : ℝ) :
    PolyBounded (fun N : ℕ => (signA row N) ^ (-d)) := by
  refine PolyBounded.of_bound (PolyBounded.rpow ((row.a : ℝ) * d)) ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hpow_nn : 0 ≤ (N : ℝ) ^ ((row.a : ℝ) * d) :=
    Real.rpow_nonneg (Nat.cast_nonneg N) _
  rw [signA_rpow_neg hN d, abs_of_nonneg hpow_nn]

theorem m1_cut_LT_crude_poly_trial (D : CutTrial) (n : ℕ) :
    ∃ (exp : ℕ) (C K : ℝ), 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) D.T, ∀ (i j : Fin N), i ≠ j →
        ∀ u ∈ Set.Icc (0 : ℝ) (signH D.row N), ∀ Z : Config N,
          |cut_LT D.flow (D.a N) D.χ D.row n s i j u Z| ≤
            C * (N : ℝ) ^ K * cutCrudeWeight exp Z * crudeH D.α Z := by
  obtain ⟨exp, Ca, Ka, hCa0, hDiff, hSymEv⟩ := symbolGrowth_trial D
  obtain ⟨Cvar, Kvar, hCvar0, hvarEv⟩ := m1_norm_testedVariationTs_le_trial D n
  obtain ⟨hT, hfield, ⟨CE, hCE0, hCEbound⟩, ⟨M, hM0, hMprof⟩⟩ := profileCore_of_trial D
  obtain ⟨Cχ, hCχ0, hCχ⟩ := RieszChaos.N2.smoothCutoff_exists_deriv_bound D.hχ
  let CmaxF : ℕ → ℝ := fun N => max CE (qValBound D.α D.hα D.hχ D.row N)
  have hCmaxF_poly : PolyBounded CmaxF := by
    have hsum := (PolyBounded.const CE).add (qValBound_poly D.α D.hα D.hχ (row := D.row))
    refine PolyBounded.of_bound hsum ?_
    filter_upwards [eventually_ge_atTop 1] with N _
    have h1 : 0 ≤ CE := hCE0
    have h2 : 0 ≤ qValBound D.α D.hα D.hχ D.row N :=
      qValBound_nonneg D.α D.hα D.hχ D.row N
    have hmax : 0 ≤ CmaxF N := le_trans h1 (le_max_left _ _)
    rw [abs_of_nonneg hmax, abs_of_nonneg (add_nonneg h1 h2)]
    exact max_le (le_add_of_nonneg_right h2) (le_add_of_nonneg_left h1)
  have hCpF_poly : PolyBounded (fun N : ℕ => 5 * (1 + CmaxF N)) := by
    have h := (PolyBounded.const 5).mul ((PolyBounded.const 1).add hCmaxF_poly)
    simpa using h
  have hCpPow_poly : PolyBounded (fun N : ℕ => (5 * (1 + CmaxF N)) ^ exp) :=
    hCpF_poly.pow exp
  have hCaN_poly : PolyBounded (fun N : ℕ => Ca * (N : ℝ) ^ Ka) :=
    (PolyBounded.rpow Ka).const_mul Ca
  have hCdN_poly : PolyBounded (fun N : ℕ => 2 * Cvar * (N : ℝ) ^ Kvar) :=
    (PolyBounded.rpow Kvar).const_mul (2 * Cvar)
  have hS_poly : PolyBounded (fun N : ℕ =>
      (signA D.row N) ^ (-(3 - (D.row.d : ℝ)))) :=
    m1_cut_signA_power_poly D.row (3 - (D.row.d : ℝ))
  have hCchi_poly : PolyBounded (fun N : ℕ => Cχ / signW D.row N) := by
    have h := (m1_cut_inv_signW_poly (row := D.row)).const_mul Cχ
    refine PolyBounded.of_bound h ?_
    filter_upwards [eventually_ge_atTop 1] with N _
    rw [div_eq_mul_inv]
  let CC : ℝ := (3 : ℝ) ^ (3 - (D.row.d : ℝ)) * (4 * (2 + D.α) + 6 * Cχ)
  have hCC0 : 0 ≤ CC := by
    dsimp [CC]
    refine mul_nonneg (Real.rpow_nonneg (by norm_num) _) ?_
    linarith [D.hα.1, hCχ0]
  have hbr_poly : PolyBounded (fun N : ℕ =>
      2 * CC + 4 + 8 * (Cχ / signW D.row N)) :=
    ((PolyBounded.const (2 * CC)).add (PolyBounded.const 4)).add
      (hCchi_poly.const_mul 8)
  have hBig_poly : PolyBounded (fun N : ℕ =>
      Ca * (N : ℝ) ^ Ka * (5 * (1 + CmaxF N)) ^ exp *
        (2 * Cvar * (N : ℝ) ^ Kvar) *
        (signA D.row N) ^ (-(3 - (D.row.d : ℝ))) *
        (2 * CC + 4 + 8 * (Cχ / signW D.row N))) :=
    ((((hCaN_poly.mul hCpPow_poly).mul hCdN_poly).mul hS_poly).mul hbr_poly)
  have hSeq_poly : PolyBounded (fun N : ℕ =>
      m1_cutCrudeSeq D.α D.row D.χ D.hα D.hχ M Ca Ka Cχ Cvar Kvar exp CE N) := by
    refine PolyBounded.of_bound hBig_poly ?_
    filter_upwards with N
    show |m1_cutCrudeSeq D.α D.row D.χ D.hα D.hχ M Ca Ka Cχ Cvar Kvar exp CE N| ≤
      |Ca * (N : ℝ) ^ Ka * (5 * (1 + CmaxF N)) ^ exp *
        (2 * Cvar * (N : ℝ) ^ Kvar) *
        (signA D.row N) ^ (-(3 - (D.row.d : ℝ))) *
        (2 * CC + 4 + 8 * (Cχ / signW D.row N))|
    rw [show m1_cutCrudeSeq D.α D.row D.χ D.hα D.hχ M Ca Ka Cχ Cvar Kvar exp CE N =
        Ca * (N : ℝ) ^ Ka * (5 * (1 + CmaxF N)) ^ exp *
          (2 * Cvar * (N : ℝ) ^ Kvar) *
          (signA D.row N) ^ (-(3 - (D.row.d : ℝ))) *
          (2 * CC + 4 + 8 * (Cχ / signW D.row N)) by
        simp only [m1_cutCrudeSeq, CmaxF, CC]]
  obtain ⟨C, K, hC0, hCseqEv⟩ := hSeq_poly
  refine ⟨exp, C, K, hC0, ?_⟩
  filter_upwards [eventually_ge_atTop 1, hSymEv, hvarEv, hCseqEv,
    eventually_scale_small D.row D.hrow, eventually_signRstar_le_signW D.row D.hrow]
    with N hN hSymN hvarN hCseqN hscale hRw
  intro s hs i j hij u hu Z
  have hCseq_nn : 0 ≤ m1_cutCrudeSeq D.α D.row D.χ D.hα D.hχ M Ca Ka Cχ Cvar Kvar
      exp CE N := by
    have ha_pos : 0 < signA D.row N := lengthScale_pos (D.row.a : ℝ) hN
    have hw_pos : 0 < signW D.row N := lengthScale_pos (D.row.w : ℝ) hN
    have hCmax0 : 0 ≤ CmaxF N := by
      dsimp [CmaxF]
      exact le_trans hCE0 (le_max_left _ _)
    have hCp0 : 0 ≤ 5 * (1 + CmaxF N) := by positivity
    have hCd0 : 0 ≤ 2 * Cvar * (N : ℝ) ^ Kvar :=
      mul_nonneg (mul_nonneg (by norm_num) hCvar0)
        (Real.rpow_nonneg (Nat.cast_nonneg N) _)
    have hCpow0 : 0 ≤ (5 * (1 + CmaxF N)) ^ exp := pow_nonneg hCp0 _
    have hS0 : 0 ≤ (signA D.row N) ^ (-(3 - (D.row.d : ℝ))) :=
      Real.rpow_nonneg ha_pos.le _
    have hchi0 : 0 ≤ Cχ / signW D.row N := div_nonneg hCχ0 hw_pos.le
    have hCaN0 : 0 ≤ Ca * (N : ℝ) ^ Ka :=
      mul_nonneg hCa0 (Real.rpow_nonneg (Nat.cast_nonneg N) _)
    have hbr0 : 0 ≤ 2 * ((3 : ℝ) ^ (3 - (D.row.d : ℝ)) *
        (4 * (2 + D.α) + 6 * Cχ)) + 4 + 8 * (Cχ / signW D.row N) := by
      have hcc : 0 ≤ (3 : ℝ) ^ (3 - (D.row.d : ℝ)) *
          (4 * (2 + D.α) + 6 * Cχ) := by
        simpa [CC] using hCC0
      nlinarith [hcc, hchi0]
    simp only [m1_cutCrudeSeq]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCaN0 hCpow0) hCd0) hS0) hbr0
  have hCseq_le : m1_cutCrudeSeq D.α D.row D.χ D.hα D.hχ M Ca Ka Cχ Cvar Kvar
      exp CE N ≤ C * (N : ℝ) ^ K := by
    have h := hCseqN
    rwa [abs_of_nonneg hCseq_nn] at h
  have hmain := m1_cut_LT_crude_pointwise (D := D) (n := n) (N := N) hN hs i j hij hu Z
    hscale.1 hscale.2 hRw hCχ0 hCχ exp hCa0
    (fun t ht z => (hSymN t ht z).1)
    (fun t ht z => (hSymN t ht z).2)
    (hDiff N hN)
    hCE0 hM0 hCvar0 hfield hCEbound
    (fun r hr z z' => hMprof r hr s (profileTimeInterval_subset hs) z z')
    (fun start u' hu' Z' => hvarN s hs i j hij start u' hu' Z')
  have hW1 : 1 ≤ cutCrudeWeight exp Z := one_le_cutCrudeWeight exp Z
  have hH1 : 1 ≤ crudeH D.α Z := m1_one_le_crudeH Z
  have hW0 : 0 ≤ cutCrudeWeight exp Z := le_trans zero_le_one hW1
  have hH0 : 0 ≤ crudeH D.α Z := le_trans zero_le_one hH1
  calc |cut_LT D.flow (D.a N) D.χ D.row n s i j u Z|
      ≤ m1_cutCrudeSeq D.α D.row D.χ D.hα D.hχ M Ca Ka Cχ Cvar Kvar exp CE N *
          cutCrudeWeight exp Z * crudeH D.α Z := hmain
    _ ≤ (C * (N : ℝ) ^ K) * cutCrudeWeight exp Z * crudeH D.α Z := by
        refine mul_le_mul_of_nonneg_right ?_ hH0
        exact mul_le_mul_of_nonneg_right hCseq_le hW0
    _ = C * (N : ℝ) ^ K * cutCrudeWeight exp Z * crudeH D.α Z := by ring

end RieszChaos.ProofsB.CutM1
