module

public import RieszChaos.ProofsB.CutBIII.CrudeMainGen
public import RieszChaos.ProofsB.CutBIII.TrialCrude
public import RieszChaos.ProofsB.CutBIII.PB.TrialVar

/-!
# General-D deterministic crude majorant for `cut_LT` (arbitrary trial)

Adapted from the rejected `CutM4/CrudeMainGen`: `BaseProfile` is replaced by
explicit field continuity/bound and the shifted-flow Lipschitz constant.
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

theorem cut_LT_crude_poly_uniform_of_var_trial
    {α T : ℝ} {g : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T g} (n : ℕ) {a : ℕ → ℝ → Phase → Pos}
    (hT : 0 < T)
    (hfield : ContinuousOn (fun p : ℝ × Pos => rieszField α g p.1 p.2)
      (profileTimeInterval T ×ˢ (Set.univ : Set Pos)))
    (CE : ℝ) (hCE0 : 0 ≤ CE)
    (hCE : ∀ t ∈ profileTimeInterval T, ∀ x : Pos, ‖rieszField α g t x‖ ≤ CE)
    (M : ℝ) (hM0 : 0 ≤ M)
    (hMuni : ∀ r ∈ profileTimeInterval T, ∀ s ∈ profileTimeInterval T,
      ∀ z z' : Phase, dist (flow.Φ r s z) (flow.Φ r s z') ≤ M * dist z z')
    (hχ : SmoothCutoff χ) (hα : IsRieszExponent α)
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
  obtain ⟨Cχ, hCχ0, hCχ⟩ := RieszChaos.N2.smoothCutoff_exists_deriv_bound hχ
  obtain ⟨Ca, Ka, hCa0, hSymEv⟩ := hSym.bound
  let CmaxF : ℕ → ℝ := fun N =>
    max (CE) (qValBound α hα hχ row N)
  have hCmaxF_poly : PolyBounded CmaxF := by
    have hsum := (PolyBounded.const (CE)).add
      (qValBound_poly α hα hχ (row := row))
    refine PolyBounded.of_bound hsum ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have h1 : 0 ≤ CE := hCE0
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
        (CE) N) := by
    refine PolyBounded.of_bound hBig_poly ?_
    filter_upwards with N
    show |cutCrudeSeq α row χ hα hχ M Ca Ka Cχ Cvar Kvar hSym.exp
      (CE) N| ≤
      |Ca * (N : ℝ) ^ Ka * (5 * (1 + CmaxF N)) ^ hSym.exp *
        (2 * Cvar * (N : ℝ) ^ Kvar) *
        (signA row N) ^ (-(3 - (row.d : ℝ))) *
        (2 * CC + 4 + 8 * (Cχ / signW row N))|
    rw [show cutCrudeSeq α row χ hα hχ M Ca Ka Cχ Cvar Kvar hSym.exp
        (CE) N =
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
      (CE) N := by
    have ha_pos : 0 < signA row N := lengthScale_pos (row.a : ℝ) hN
    have hw_pos : 0 < signW row N := lengthScale_pos (row.w : ℝ) hN
    have hCmax0 : 0 ≤ CmaxF N := by
      dsimp [CmaxF]
      exact le_trans (hCE0) (le_max_left _ _)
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
      (CE) N ≤ C * (N : ℝ) ^ K := by
    have h := hCseqN
    rwa [abs_of_nonneg hCseq_nn] at h
  have hsProfile : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have hmain := cut_LT_crude_pointwise_trial (n := n) hα hχ hrow hd hT hfield
    CE hCE0 hCE hN
    hs i j hij hu Z hscale.1 hscale.2 hRw hCχ0 hCχ hSym.exp hCa0
    (fun t ht z => (hSymN t ht z).1)
    (fun t ht z => (hSymN t ht z).2)
    (hSym.differentiable N hN)
    hM0 hCvar0
    (fun r hr z z' => hMuni r hr s hsProfile z z')
    (fun start u' hu' Z' => hvarN s hs i j hij start u' hu' Z')
  have hW1 : 1 ≤ cutCrudeWeight hSym.exp Z := one_le_cutCrudeWeight _ Z
  have hH1 : 1 ≤ crudeH α Z := one_le_crudeH Z
  have hW0 : 0 ≤ cutCrudeWeight hSym.exp Z := le_trans zero_le_one hW1
  have hH0 : 0 ≤ crudeH α Z := le_trans zero_le_one hH1
  calc |cut_LT flow (a N) χ row n s i j u Z|
      ≤ cutCrudeSeq α row χ hα hχ M Ca Ka Cχ Cvar Kvar hSym.exp
          (CE) N * cutCrudeWeight hSym.exp Z * crudeH α Z := hmain
    _ ≤ (C * (N : ℝ) ^ K) * cutCrudeWeight hSym.exp Z * crudeH α Z := by
        refine mul_le_mul_of_nonneg_right ?_ hH0
        exact mul_le_mul_of_nonneg_right hCseq_le hW0
    _ = C * (N : ℝ) ^ K * cutCrudeWeight hSym.exp Z * crudeH α Z := by ring


/-- **General-D deterministic crude majorant** for `CutTrial` with an arbitrary
symbol growth `CutSymbolGrowth D.T D.a`, unconditional on the profile
`BaseProfile` assumption. -/
theorem cut_LT_crude_poly_uniform_trial (D : CutTrial) (n : ℕ)
    (hSym : CutSymbolGrowth D.T D.a) :
    ∃ C K : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) D.T, ∀ (i j : Fin N), i ≠ j →
        ∀ u ∈ Set.Ioo (0 : ℝ) (signH D.row N), ∀ Z : Config N,
          |cut_LT D.flow (D.a N) D.χ D.row n s i j u Z| ≤
            C * (N : ℝ) ^ K * cutCrudeWeight hSym.exp Z * crudeH D.α Z := by
  have hT : 0 < D.T := (PB.trialCore D).hT
  have hfield : ContinuousOn (fun p : ℝ × Pos => rieszField D.α D.g p.1 p.2)
      (profileTimeInterval D.T ×ˢ (Set.univ : Set Pos)) :=
    (PB.trialCore D).riesz_cont
  have hCEspec := PB.trialCE_spec D
  have hMspec := PB.trialM_spec D
  exact cut_LT_crude_poly_uniform_of_var_trial (n := n)
    (flow := D.flow) hT hfield (PB.trialCE D) hCEspec.1 hCEspec.2
    (PB.trialM D) hMspec.1 hMspec.2 D.hχ D.hα D.hrow D.hd hSym
    (PB.exists_testedVariationTs_bound_trial D n)

end RieszChaos.ProofsB.CutBIII
