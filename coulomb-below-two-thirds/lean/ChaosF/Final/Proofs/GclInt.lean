module
public import ChaosF.Final.Proofs.GclStop
public import ChaosF.Final.Proofs.FluxIntgA
public import ChaosF.Final.Proofs.TagCore
public import ChaosF.Section4.Proofs.TestedAnd

/-! # GCL part (5): `flx_Int` for a class `Cls` (general form of `fli_int`).

The near and far estimates are taken for a class: `gcl_NearStmt ζ β T Cls a` and `gcl_FarStmt ζ β T Cls a` quantify over every
environment `E` with `Cls E.f` (any reference flow `E.φ`), with constants uniform over the class.  They are the statements
`trt_NearZ` and `TrjFarStmt` with `E.Good` replaced by `Cls E.f`; the data `BaseData` are derived from `Cls` by `hCls`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Filter Classical
open scoped ENNReal

/-- The near estimate for a class (general form of `trt_NearZ`, uniform over the environments with `Cls E.f`). -/
def gcl_NearStmt (ζ : ℝ → ℝ) (β T : ℝ) (Cls : (ℝ → Phase → ℝ) → Prop) (a : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ mt N₀ : ℕ, ∀ E : Env, Cls E.f → E.ζ = ζ → E.β = β → E.T = T →
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    Tested (N := N) E a mt fun Z te =>
      ∫ u in (0 : ℝ)..te, ∑ i : Fin N,
        ∑ j ∈ (Finset.univ.erase i).filter (fun j => ‖(Z u i).1 - (Z u j).1‖ < (N : ℝ) ^ (-(31 / 50 : ℝ))),
          charge N * ‖E.K N ((Z u i).1 - (Z u j).1)‖ ≤ C * (N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ))

/-- The far estimate for a class (general form of `TrjFarStmt`, uniform over the environments with `Cls E.f`). -/
def gcl_FarStmt (ζ : ℝ → ℝ) (β T : ℝ) (Cls : (ℝ → Phase → ℝ) → Prop) (a : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ mt N₀ : ℕ, ∀ E : Env, Cls E.f → E.ζ = ζ → E.β = β → E.T = T →
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    Tested (N := N) E a mt fun Z te =>
      ∫ u in (0 : ℝ)..te, ∑ i : Fin N,
        ‖∑ j ∈ (Finset.univ.erase i).filter (fun j => (N : ℝ) ^ (-(31 / 50 : ℝ)) ≤ ‖(Z u i).1 - (Z u j).1‖),
            charge N • E.K N ((Z u i).1 - (Z u j).1) - ChaosF.E E.f u (Z u i).1‖ ≤
          C * (N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ))

/-- **gcl_int**: the general form of `fli_int`: the time integral of the particle gap exceeds `C N D` with probability
`≤ C e^{-cp}`, for every density of the class. -/
theorem gcl_int (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (T pad C₀ c₀ : ℝ) (hT : 0 < T)
    (Cls : (ℝ → Phase → ℝ) → Prop) (hCls : ∀ f, Cls f → BaseData T pad C₀ c₀ f)
    (hstop : gcl_StopProp ζ T Cls)
    (hnear : ∀ a : ℝ, 0 < a → gcl_NearStmt ζ β T Cls a)
    (hfar : ∀ a : ℝ, 0 < a → gcl_FarStmt ζ β T Cls a) :
    flx_IntG ζ β T Cls := by
  unfold flx_IntG
  obtain ⟨A, Ct, ct, hA, hCt, hct, htr⟩ := gcl_transfer ζ hζ β hβ T pad C₀ c₀ Cls hCls hstop
  obtain ⟨Cnr, hCnr, mtN, N0N, hN'⟩ := hnear (A + 1) (by linarith)
  obtain ⟨Cfr, hCfr, mtF, N0F, hF⟩ := hfar (A + 1) (by linarith)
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
  have hfB : BaseData T pad C₀ c₀ f := hCls f hf
  let E : Env := { f := f, φ := fun _ _ z => z, ζ := ζ, β := β, T := T }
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
    have hNf := hN' E hf rfl rfl rfl N h1 hN2
    have hFf := hF E hf rfl rfl rfl N h2 hN2
    have hall := tested_and_proof hN2 (by linarith : A + 1 ≤ A + 1) hNf hFf hpN
    obtain ⟨hnull, hbound⟩ := hT0 f (fun _ _ z => z) hf N h3 hN2 _ hall
    refine le_trans (fli_meas (productLaw f 0 N) _ _ _ (ChaosF.goodInitial ζ β) ?_ hnull) (hbound.trans ?_)
    · intro Z hg hQ
      obtain ⟨hq1, hq2⟩ := hQ
      have hgap := fli_gap_le ζ hζ.smooth.continuousOn β T pad C₀ c₀ hT f hfB N hN1 Z hg Cfr Cnr hq2 hq1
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
    have : IsProbabilityMeasure (productLaw f 0 N) := tag_productLaw_probB hfB N
    refine le_trans prob_le_one ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal h2

end ChaosF.Proofs
