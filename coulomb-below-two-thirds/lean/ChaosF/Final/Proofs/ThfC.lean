module

public import ChaosF.Final.Proofs.TrjTop
public import ChaosF.Final.Proofs.ThfLarge
public import ChaosF.Final.Proofs.GclInt
public import ChaosF.Final.Proofs.GclFar
public import ChaosF.Final.Proofs.GclTrans
public import ChaosF.Final.Proofs.GclStop

/-! # Trajectories for a class (prefix `trt_`, `gcl_`): `trt_main_ofG`.

The class forms of the trajectory inputs: `gcl_SmallStmt ζ β T Cls a` (`TrjSmallStmt` with `E.Good` replaced by `Cls E.f`,
`E.ζ = ζ`, `E.β = β`, `E.T = T`), `gcl_NearStmt` and `gcl_FarStmt` (GclInt), `gcl_LargeStmt` (ThfLarge).  The stop is
`gcl_StopProp` and the transfer is `gcl_transfer`; the deterministic part is `trt_gron_det_cut` (BaseData) as in
`main_trajectories_of`, which keeps the statement with `ChaosData` and `fin_stop_prop`.

`trt_main_ofG`: the conclusion `TrajectoryConclusion` for every `f ∈ Cls` with the constants of the base data `C₀ c₀`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Filter Classical
open scoped ENNReal

/-- The small-scale estimate for a class (general form of `TrjSmallStmt`). -/
def gcl_SmallStmt (ζ : ℝ → ℝ) (β T : ℝ) (Cls : (ℝ → Phase → ℝ) → Prop) (a : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ mt N₀ : ℕ, ∀ E : Env, Cls E.f → E.ζ = ζ → E.β = β → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    Tested (N := N) E a mt fun Z te => ∀ r : ℝ, E.ε N ≤ r → r ≤ 2 * (N : ℝ) ^ (-(1 / 2 : ℝ)) →
      ∑ j ∈ Finset.range (nSteps (innerLen T N) te),
        (trjPairCount Z (startOf (innerLen T N) j) (endOf (innerLen T N) te j) r : ℝ) ≤
        C * (N : ℝ) ^ 2 * r ^ 2

/-- `trt_good_of_Q` for `BaseData` (the deterministic core, the datum enters only through `trt_gron_det_cut`). -/
theorem trt_good_ofB (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (T pad Cf cf : ℝ) (hT : 0 < T)
    (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (hf : BaseData T pad Cf cf f) (hφ : ReferenceFlow T pad f φ)
    (N : ℕ) (hN : 1 ≤ N) (Z : Config N) (hZ : Z ∈ goodInitial ζ β) (hl : 0 < innerLen T N)
    (C Cs Cl Cfr Cnr : ℝ)
    (hC1 : Real.exp ((1 + Cf) * T) * (Cfr + Cnr) ≤ C) (hC2 : max Cs (max Cl 1) ≤ C)
    (hS1 : ∀ r : ℝ, coreRadius β N ≤ r → r ≤ 2 * (N : ℝ) ^ (-(1 / 2 : ℝ)) →
      ∑ j ∈ Finset.range (nSteps (innerLen T N) T),
        (trjPairCount (fun u => particleFlow ζ β u Z) (startOf (innerLen T N) j) (endOf (innerLen T N) T j) r : ℝ)
        ≤ Cs * (N : ℝ) ^ 2 * r ^ 2)
    (hL1 : ∀ r : ℝ, (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ r → r ≤ 2 →
      (trjPairCount (fun u => particleFlow ζ β u Z) 0 T r : ℝ) ≤ Cl * (N : ℝ) ^ 2 * r ^ 2)
    (hNq : intervalIntegral (fun u : ℝ => ∑ i : Fin N,
      ∑ j ∈ (Finset.univ.erase i).filter (fun j => ‖(particleFlow ζ β u Z i).1 - (particleFlow ζ β u Z j).1‖ < (N : ℝ) ^ (-(31 / 50 : ℝ))),
        charge N * ‖coreForce ζ (coreRadius β N) ((particleFlow ζ β u Z i).1 - (particleFlow ζ β u Z j).1)‖) 0 T volume
      ≤ Cnr * (N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ)))
    (hFq : intervalIntegral (fun u : ℝ => ∑ i : Fin N,
      ‖∑ j ∈ (Finset.univ.erase i).filter (fun j => (N : ℝ) ^ (-(31 / 50 : ℝ)) ≤ ‖(particleFlow ζ β u Z i).1 - (particleFlow ζ β u Z j).1‖),
          charge N • coreForce ζ (coreRadius β N) ((particleFlow ζ β u Z i).1 - (particleFlow ζ β u Z j).1)
        - ChaosF.E f u (particleFlow ζ β u Z i).1‖) 0 T volume ≤ Cfr * (N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ))) :
    TrajectoryGood ζ β T C φ Z := by
  obtain ⟨s, hsb, hsum⟩ := trt_gron_det_cut ζ hζ.smooth.continuousOn β T pad Cf cf hT f φ hf hφ N hN Z hZ Cfr Cnr hFq hNq
  refine ⟨⟨s, hsb, ?_⟩, ?_⟩
  · exact hsum.trans (mul_le_mul_of_nonneg_right hC1 (Real.rpow_nonneg (Nat.cast_nonneg N) _))
  · intro r hr
    have key := trt_enc_det hN β hβ T (innerLen T N) hT hl (fun u => particleFlow ζ β u Z) Cs Cl hS1 hL1 r hr
    have hcard : (encounterPairs ζ β T r Z).card = trjPairCount (fun u => particleFlow ζ β u Z) 0 T r := rfl
    rw [hcard]
    have hN2 : (0 : ℝ) ≤ (N : ℝ) ^ 2 := by positivity
    calc (trjPairCount (fun u => particleFlow ζ β u Z) 0 T r : ℝ)
        ≤ max Cs (max Cl 1) * (N : ℝ) ^ 2 * (max r (coreRadius β N)) ^ 2 := key
      _ ≤ C * (N : ℝ) ^ 2 * (max r (coreRadius β N)) ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC2 hN2) (sq_nonneg _)

/-- **trt_main_ofG**: `main_trajectories` for a class `Cls` of densities, from the likelihood stop `gcl_StopProp` and the
class forms of the small and near estimates; the far and large estimates are `gcl_far` and `trj_largeG`. -/
theorem trt_main_ofG (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (T pad C₀ c₀ : ℝ)
    (hT : 0 < T) (hpad : 0 < pad) (hC : 0 < C₀) (hc : 0 < c₀)
    (Cls : (ℝ → Phase → ℝ) → Prop) (hCls : ∀ f, Cls f → BaseData T pad C₀ c₀ f)
    (hstop : gcl_StopProp ζ T Cls)
    (hsmall : ∀ a : ℝ, 0 < a → gcl_SmallStmt ζ β T Cls a)
    (hnear : ∀ a : ℝ, 0 < a → gcl_NearStmt ζ β T Cls a) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ f : ℝ → Phase → ℝ, Cls f →
      ∀ N : ℕ, 2 ≤ N → TrajectoryConclusion ζ β T pad C c f N := by
  obtain ⟨A, Ct, ct, hA, hCt, hct, htr⟩ := gcl_transfer ζ hζ β hβ T pad C₀ c₀ Cls hCls hstop
  have hA2 : 0 < A + 2 := by linarith
  obtain ⟨Cs, hCs, mtS, N0S, hS⟩ := hsmall (A + 2) hA2
  obtain ⟨Cnr, hCnr, mtN, N0N, hN'⟩ := hnear (A + 2) hA2
  obtain ⟨Cl, hCl, mtL, N0L, hL⟩ := trj_largeG ζ hζ β hβ T pad C₀ c₀ (A + 2) hA2 hT Cls hCls
  obtain ⟨Cfr, hCfr, mtF, N0F, hF⟩ := gcl_far ζ hζ β hβ T pad C₀ c₀ Cls hCls (A + 2) hA2
  obtain ⟨N₀p, hpart⟩ := partition_lengths_proof T hT
  obtain ⟨N₀t, hT0⟩ := htr (max (max mtS mtN + 1) (max mtL mtF + 1) + 1)
  obtain ⟨NN, hNNdef⟩ : ∃ NN : ℕ, NN = max (max N0S N0N) (max (max N0L N0F) (max N₀p N₀t)) := ⟨_, rfl⟩
  obtain ⟨CC, hCCdef⟩ : ∃ CC : ℝ, CC = max (Real.exp ((1 + C₀) * T) * (Cfr + Cnr)) (max Cs (max Cl 1)) :=
    ⟨_, rfl⟩
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = max CC (max Ct (Real.exp (ct * likelihoodScale NN))) := ⟨_, rfl⟩
  have hC1 : Real.exp ((1 + C₀) * T) * (Cfr + Cnr) ≤ C := by
    rw [hCdef, hCCdef]
    exact (le_max_left _ _).trans (le_max_left _ _)
  have hC2 : max Cs (max Cl 1) ≤ C := by
    rw [hCdef, hCCdef]
    exact (le_max_right _ _).trans (le_max_left _ _)
  have hCt' : Ct ≤ C := by
    rw [hCdef]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have hCpos : 0 < C := lt_of_lt_of_le hCt hCt'
  have hexp : Real.exp (ct * likelihoodScale NN) ≤ C := by
    rw [hCdef]
    exact (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C, ct, hCpos, hct, fun f hf N hN2 => ?_⟩
  unfold ChaosF.TrajectoryConclusion
  intro φ hφ
  have hB : BaseData T pad C₀ c₀ f := hCls f hf
  by_cases hNN : NN ≤ N
  · have hN1 : 1 ≤ N := by omega
    have hpar := hNN
    rw [hNNdef] at hpar
    simp only [max_le_iff] at hpar
    obtain ⟨⟨h1, h2⟩, ⟨⟨h3, h4⟩, h5, h6⟩⟩ := hpar
    have hp1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    have hpN : 1 ≤ likelihoodScale N := by
      unfold likelihoodScale
      exact Real.one_le_rpow hp1 (by unfold eta; norm_num)
    have hSf := hS { f := f, φ := φ, ζ := ζ, β := β, T := T } hf rfl rfl rfl N h1 hN2
    have hNf := hN' { f := f, φ := φ, ζ := ζ, β := β, T := T } hf rfl rfl rfl N h2 hN2
    have hLf := hL { f := f, φ := φ, ζ := ζ, β := β, T := T } hf rfl rfl rfl N h3 hN2
    have hFf := hF { f := f, φ := φ, ζ := ζ, β := β, T := T } hf rfl rfl rfl N h4 hN2
    have hSN := tested_and_proof hN2 (by linarith : A + 1 + 1 ≤ A + 2) hSf hNf hpN
    have hLF := tested_and_proof hN2 (by linarith : A + 1 + 1 ≤ A + 2) hLf hFf hpN
    have hall := tested_and_proof hN2 (by linarith : A + 1 ≤ A + 1) hSN hLF hpN
    obtain ⟨hnull, hbound⟩ := hT0 f φ hf N h6 hN2 _ hall
    have hl : 0 < innerLen T N :=
      lt_of_lt_of_le (half_pos (trt_scH_pos N hN1)) ((hpart N h5).2.2.2.2.2.1.1)
    refine (trt_measure_le (productLaw f 0 N) (fun Z => TrajectoryGood ζ β T C φ Z) _
      (ChaosF.goodInitial ζ β) ?_ hnull).trans
      (hbound.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCt' (Real.exp_nonneg _))))
    intro Z hg hB'
    have hQ := not_not.1 hB'
    exact trt_good_ofB ζ hζ β hβ T pad C₀ c₀ hT f φ hB hφ N hN1 Z hg hl C Cs Cl Cfr Cnr hC1 hC2
      hQ.1.1 hQ.2.1 hQ.1.2 hQ.2.2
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
      have hmem0 : (0 : ℝ) ∈ paddedWindow T pad := ⟨by linarith [hB.pad_pos], by linarith [hB.pad_pos, hB.T_pos]⟩
      exact fin_prod_prob (fin_dens_chaos hB hmem0) N
    calc productLaw f 0 N {Z : Config N | ¬ TrajectoryGood ζ β T C φ Z}
        ≤ 1 := prob_le_one
      _ ≤ ENNReal.ofReal (C * Real.exp (-ct * likelihoodScale N)) := by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal h2

end ChaosF.Proofs
