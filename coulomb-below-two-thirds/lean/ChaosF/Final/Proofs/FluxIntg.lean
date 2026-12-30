module

public import ChaosF.Final.Proofs.FluxDefs
public import ChaosF.Gen.EnvGood
public import ChaosF.Final.Proofs.FluxIntgA

/-! # Part F, flux correction, `flx_Int` (prefix `fli_`, file FluxIntg): `paths:integrated`.

The bad event `C N D < ∫_0^T ∑_i |F_i - E_t(X_i)| dt` has probability `<= C e^{-cp}`: the far and near tested
families of `main_trajectories_of` (at confidence `A`, with `Tested.and`) and the transfer `trt_transfer` give the
probability, and on the good set `fli_gap_le` gives the bound `C N D`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Filter Classical
open scoped ENNReal

/-- **`flx_Int`** (`paths:integrated`): the time integral of the particle gap exceeds `C N D` with probability `<= C e^{-cp}`. -/
theorem fli_int (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (T pad C₀ c₀ : ℝ)
    (hT : 0 < T) (hpad : 0 < pad) (hC : 0 < C₀) (hc : 0 < c₀)
    (hstop : fin_stop_prop)
    (hnear : ∀ T pad Cf cf a : ℝ, 0 < a → trt_NearZ ζ T pad Cf cf a)
    (hfar : ∀ T pad Cf cf a : ℝ, 0 < a → TrjFarStmt T pad Cf cf a) :
    flx_Int ζ β T pad C₀ c₀ := by
  obtain ⟨Kz, hKz, hKzb⟩ := Cutoff.exists_bound hζ
  have hCb : CutoffBound (max (envPotC T pad C₀ c₀) Kz) ζ := hKzb.mono (le_max_right _ _)
  have hCf0 : C₀ ≤ max (envPotC T pad C₀ c₀) Kz := (le_envPotC _ _ _ _).trans (le_max_left _ _)
  obtain ⟨A, Ct, ct, hA, hCt, hct, htr⟩ :=
    trt_transfer hstop ζ hζ β hβ T pad (max (envPotC T pad C₀ c₀) Kz) c₀ hT hpad hCb
  obtain ⟨Cnr, hCnr, mtN, N0N, hN'⟩ := hnear T pad (max (envPotC T pad C₀ c₀) Kz) c₀ (A + 1) (by linarith)
  obtain ⟨Cfr, hCfr, mtF, N0F, hF⟩ := hfar T pad (max (envPotC T pad C₀ c₀) Kz) c₀ (A + 1) (by linarith)
  obtain ⟨N₀t, hT0⟩ := htr (max mtN mtF + 1)
  obtain ⟨NN, hNNdef⟩ : ∃ NN : ℕ, NN = max (max N0N N0F) N₀t := ⟨_, rfl⟩
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = max (Cfr + Cnr) (max Ct (Real.exp (ct * likelihoodScale NN))) :=
    ⟨_, rfl⟩
  have hCfn : Cfr + Cnr ≤ C := by
    rw [hCdef]; exact le_max_left _ _
  have hCt' : Ct ≤ C := by
    rw [hCdef]; exact (le_max_left _ _).trans (le_max_right _ _)
  have hCpos : 0 < C := lt_of_lt_of_le hCt hCt'
  have hexp : Real.exp (ct * likelihoodScale NN) ≤ C := by
    rw [hCdef]; exact (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C, ct, hCpos, hct, fun f hf N hN2 => ?_⟩
  have hfC : ChaosData T pad (max (envPotC T pad C₀ c₀) Kz) c₀ f := trt_chaosData_mono hf hCf0
  obtain ⟨φ, hφ, -⟩ := RepulsiveChaos.referenceFlow_exists hfC.toRepulsive
  have hE : ({ f := f, φ := φ, ζ := ζ, β := β, T := T } : Env).Good pad (max (envPotC T pad C₀ c₀) Kz) c₀ :=
    env_good_of_chaos hf (le_max_left _ _) hφ hζ hβ hCb
  by_cases hNN : NN ≤ N
  · have hN1 : 1 ≤ N := by omega
    have hpar := hNN
    rw [hNNdef] at hpar
    simp only [max_le_iff] at hpar
    obtain ⟨⟨h1, h2⟩, h3⟩ := hpar
    have hp1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    have hpN : 1 ≤ likelihoodScale N := by
      unfold likelihoodScale
      exact Real.one_le_rpow hp1 (by unfold eta; norm_num)
    have hNf := hN' { f := f, φ := φ, ζ := ζ, β := β, T := T } hE rfl rfl N h1 hN2
    have hFf := hF { f := f, φ := φ, ζ := ζ, β := β, T := T } hE rfl N h2 hN2
    have hall := tested_and_proof hN2 (by linarith : A + 1 ≤ A + 1) hNf hFf hpN
    obtain ⟨hnull, hbound⟩ := hT0 f φ hfC hφ N h3 hN2 _ hall
    refine le_trans (fli_meas (productLaw f 0 N) _ _ _ (ChaosF.goodInitial ζ β) ?_ hnull) (hbound.trans ?_)
    · intro Z hg hQ
      obtain ⟨hq1, hq2⟩ := hQ
      have hgap := fli_gap_le ζ hζ.smooth.continuousOn β T pad (max (envPotC T pad C₀ c₀) Kz) c₀ hT f hfC.toBaseData N hN1 Z hg Cfr Cnr hq2 hq1
      refine hgap.trans (ENNReal.ofReal_le_ofReal ?_)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCfn (Nat.cast_nonneg N))
        (Real.rpow_nonneg (Nat.cast_nonneg N) _)
    · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCt' (Real.exp_nonneg _))
  · have hNlt : N < NN := not_le.1 hNN
    have hpm : likelihoodScale N ≤ likelihoodScale NN := by
      unfold likelihoodScale
      exact Real.rpow_le_rpow (Nat.cast_nonneg N) (by exact_mod_cast hNlt.le) (by unfold eta; norm_num)
    have h1 : Real.exp (ct * likelihoodScale N) ≤ C :=
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hpm hct.le)).trans hexp
    have h2 : 1 ≤ C * Real.exp (-ct * likelihoodScale N) := by
      have hpos2 := Real.exp_pos (-ct * likelihoodScale N)
      have hprod : Real.exp (-ct * likelihoodScale N) * Real.exp (ct * likelihoodScale N) = 1 := by
        rw [← Real.exp_add]
        simp
      nlinarith [mul_le_mul_of_nonneg_right h1 hpos2.le]
    have : IsProbabilityMeasure (productLaw f 0 N) := by
      have hmem0 : (0 : ℝ) ∈ paddedWindow T pad := ⟨by linarith [hf.pad_pos], by linarith [hf.pad_pos, hf.T_pos]⟩
      exact fin_prod_prob (fin_dens_chaos hf.toBaseData hmem0) N
    refine le_trans prob_le_one ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal h2

end ChaosF.Proofs
