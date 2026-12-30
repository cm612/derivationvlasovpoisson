module

public import RieszChaos.ProofsB.S10.OneRow.M1GoodRowAux
public import RieszChaos.ProofsB.S10.OneRow.M1MomentDefs

/-!
# S10 one-row `all_r_mean` estimate with a single bad-event exponent

This is the one-row, single-exponent form of `all_r_mean_field`: the good
event is `PredictionGoodRow` for the fixed row (no both-row `PredictionGood`), and
the bad-event probability enters at the single exponent
`(allRBadExp row * (n - 1) + |η| + 3) * (p / (p - 1))` actually used by the
proof.  The pointwise good-event row sum is supplied by
`predictionRowSum_J_le_good_row`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal

namespace RieszChaos.ProofsB.S10.M1

open RieszChaos
open RieszChaos.ProofsB
open RieszChaos.ProofsB.S10

theorem all_r_mean_field_row_probD
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {η C0 Cg Cm p : ℝ}
    (hμ : IsProbabilityMeasure (productLaw f s N))
    (hframe : IsVlasovFrame α T f flow.Φ)
    (hrow : IsSignScaleRow row) (hN : 1 ≤ N) (hn : 2 ≤ n)
    (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hC0 : 0 ≤ C0) (hCg : 0 < Cg)
    (hGmeas : MeasurableSet {Z : Config N | PredictionGoodRow Cg α T f χ row flow s N Z})
    (hgoodprob : (productLaw f s N).real
        {Z : Config N | ¬ PredictionGoodRow Cg α T f χ row flow s N Z} ≤
        (N : ℝ) ^ (-((allRBadExp row * ((n - 1 : ℕ) : ℝ) + |η| + 3) * (p / (p - 1)))))
    (hB0_int : Integrable (allRB0WMean α χ row N flow s i j) (productLaw f s N))
    (hB0 : (∫ Z, allRB0WMean α χ row N flow s i j Z ∂(productLaw f s N)) ≤
      C0 * (N : ℝ) ^ η *
        ((signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹))
    (hp1 : 1 < p) (hCm : 0 ≤ Cm)
    (hWb_memLp : MemLp (allRWbMean α χ row N flow s i j)
        (ENNReal.ofReal p) (productLaw f s N))
    (hWb_moment : (∫ Z, (allRWbMean α χ row N flow s i j Z) ^ p
        ∂(productLaw f s N)) ≤ Cm)
    (hscalar : allRScalarSmall row N n Cg η Cm p) :
    ∀ r : ℕ, 2 ≤ r → r ≤ n - 2 →
      (∫ Z, allRPowMean α χ row N flow s i j r Z ∂(productLaw f s N)) ≤
      (C0 + 1) * (N : ℝ) ^ η *
        ((signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹) := by
  classical
  intro r hr2 hrn
  let μ := productLaw f s N
  let I := predictionIndexSet i j
  let J0 : Config N → Fin N → Fin N → ℝ :=
    fun Z => predictionJMatrix row N (signB row N) flow.Φ s Z
  let J1 : Config N → Fin N → Fin N → ℝ :=
    fun Z => predictionJMatrix row N (signBPrime row N) flow.Φ s Z
  let Wb : Config N → Fin N → ℝ :=
    fun Z p => predictionWNoJ α χ row N (signB row N) i j p Z
  let Gset : Set (Config N) := {Z | PredictionGoodRow Cg α T f χ row flow s N Z}
  let Base : ℝ := (signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hN)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hBase_nonneg : 0 ≤ Base := by
    dsimp [Base]
    have h1 : 0 ≤ (signH row N) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ (signB row N) ^ (1 + (row.d : ℝ)) :=
      Real.rpow_nonneg (signB_pos' row hN).le _
    positivity
  have hTarget_nonneg : 0 ≤ (C0 + 1) * (N : ℝ) ^ η * Base := by
    have hη := Real.rpow_nonneg hNpos.le η
    have hC0' : 0 ≤ C0 + 1 := by linarith
    positivity
  -- integrability of the coarse source mean row from its `L^p` membership
  have hp_ge : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    have h := ENNReal.ofReal_le_ofReal hp1.le
    simpa using h
  have hWb_int : Integrable (allRWbMean α χ row N flow s i j) μ :=
    hWb_memLp.integrable hp_ge
  by_cases hExpr : Integrable (allRPowMean α χ row N flow s i j r) μ
  · -- pointwise bound on the good event
    have hgood_le : ∀ Z, Z ∈ Gset →
        allRPowMean α χ row N flow s i j r Z ≤ allRB0WMean α χ row N flow s i j Z := by
      intro Z hZ
      have hrow0 : ∀ k ∈ I,
          predictionRowSum (J0 Z) I k ≤ 65 * (Cg * predictionTarget row N 0) := by
        intro k hk
        have hKH : ∀ k' p' : Fin N,
            predictionJ row N (predictionRadii row N (0 : Fin 2)) flow.Φ s k' p' Z ≤
              65 * predictionH row N (predictionRadii row N (0 : Fin 2)) flow.Φ s k' p' Z := by
          intro k' p'
          rw [predictionRadii_zero]
          exact predictionJ_le_predictionH_65 (Z := Z) hframe hrow hN hs (Or.inl rfl) k' p'
        have h := predictionRowSum_J_le_good_row (Cg := Cg) (K := 65)
          (by norm_num : (0 : ℝ) ≤ 65) hZ hrow hN (0 : Fin 2) hKH i j
        have h' := h k hk
        simpa [I, J0, predictionRadii_zero] using h'
      have hrow1 : ∀ k ∈ I,
          predictionRowSum (J1 Z) I k ≤ 65 * (Cg * predictionTarget row N 1) := by
        intro k hk
        have hKH : ∀ k' p' : Fin N,
            predictionJ row N (predictionRadii row N (1 : Fin 2)) flow.Φ s k' p' Z ≤
              65 * predictionH row N (predictionRadii row N (1 : Fin 2)) flow.Φ s k' p' Z := by
          intro k' p'
          rw [predictionRadii_one]
          exact predictionJ_le_predictionH_65 (Z := Z) hframe hrow hN hs (Or.inr rfl) k' p'
        have h := predictionRowSum_J_le_good_row (Cg := Cg) (K := 65)
          (by norm_num : (0 : ℝ) ≤ 65) hZ hrow hN (1 : Fin 2) hKH i j
        have h' := h k hk
        simpa [I, J1, predictionRadii_one] using h'
      have hrho0 : 0 ≤ 65 * (Cg * predictionTarget row N 0) := by
        have hpos := predictionTarget_pos row hrow hN 0
        positivity
      have hrho1 : 0 ≤ 65 * (Cg * predictionTarget row N 1) := by
        have hpos := predictionTarget_pos row hrow hN 1
        positivity
      obtain ⟨h2rho0, hprod, -⟩ := hscalar
      have hgood := allRPowMean_le_good (r := r) χ row hrow hN hr2 hrho0 hrho1
        (by simpa [I, J0] using hrow0) (by simpa [I, J1] using hrow1) h2rho0 hprod
      simpa [Gset] using hgood
    -- pointwise deterministic bound on the whole space
    have hdet_le : ∀ Z, allRPowMean α χ row N flow s i j r Z ≤
        ((1 + 4 * 65 : ℝ) ^ (n - 1) *
          (N : ℝ) ^ (allRBadExp row * ((n - 1 : ℕ) : ℝ))) *
          allRWbMean α χ row N flow s i j Z := by
      intro Z
      have hdet0 : ∀ k ∈ I,
          predictionRowSum (J0 Z) I k ≤
            65 * (signH row N) ^ 2 * (1 + (signB row N) ^ (-3 + (row.d : ℝ))) := by
        intro k hk
        exact predictionRowSum_J_le_det hrow hN (by norm_num : (0 : ℝ) ≤ 65)
          (signB_pos' row hN) (signB_le_signH row hrow hN)
          (fun k' p' => predictionJ_le_predictionH_65 (Z := Z) hframe hrow hN hs (Or.inl rfl) k' p')
          I k
      have hdet1 : ∀ k ∈ I,
          predictionRowSum (J1 Z) I k ≤
            65 * (signH row N) ^ 2 * (1 + (signBPrime row N) ^ (-3 + (row.d : ℝ))) := by
        intro k hk
        exact predictionRowSum_J_le_det hrow hN (by norm_num : (0 : ℝ) ≤ 65)
          (signBPrime_pos' row hN) (signBPrime_le_signH row hrow hN)
          (fun k' p' => predictionJ_le_predictionH_65 (Z := Z) hframe hrow hN hs (Or.inr rfl) k' p')
          I k
      have h := allRPowMean_le_bad (r := r) (n := n) χ row hrow hN hn hr2 hrn
        (by norm_num : (0 : ℝ) ≤ 65) (by simpa [I, J0] using hdet0)
        (by simpa [I, J1] using hdet1)
      simpa [I, J0, J1] using h
    -- good-event contribution
    have hG_le : (∫ Z in Gset, allRPowMean α χ row N flow s i j r Z ∂μ) ≤
        C0 * (N : ℝ) ^ η * Base := by
      have hmono : (∫ Z in Gset, allRPowMean α χ row N flow s i j r Z ∂μ) ≤
          ∫ Z in Gset, allRB0WMean α χ row N flow s i j Z ∂μ := by
        refine setIntegral_mono_on hExpr.integrableOn hB0_int.integrableOn hGmeas ?_
        intro Z hZ
        exact hgood_le Z hZ
      have hle_all : (∫ Z in Gset, allRB0WMean α χ row N flow s i j Z ∂μ) ≤
          ∫ Z, allRB0WMean α χ row N flow s i j Z ∂μ :=
        setIntegral_le_integral hB0_int
          (Eventually.of_forall fun Z => allRB0WMean_nonneg χ row flow s i j Z hrow hN)
      exact le_trans (le_trans hmono hle_all) (by simpa [μ, Base] using hB0)
    -- bad-event contribution
    have hbad_le : (∫ Z in Gsetᶜ, allRPowMean α χ row N flow s i j r Z ∂μ) ≤
        (N : ℝ) ^ η * Base := by
      let Cbad : ℝ := (1 + 4 * 65 : ℝ) ^ (n - 1) * (N : ℝ) ^ (allRBadExp row * ((n - 1 : ℕ) : ℝ))
      have hCbad0 : 0 ≤ Cbad := by
        dsimp [Cbad]
        have := Real.rpow_nonneg hNpos.le (allRBadExp row * ((n - 1 : ℕ) : ℝ))
        positivity
      have hCbad_int : Integrable (fun Z => Cbad * allRWbMean α χ row N flow s i j Z) μ :=
        hWb_int.const_mul Cbad
      have hmono : (∫ Z in Gsetᶜ, allRPowMean α χ row N flow s i j r Z ∂μ) ≤
          ∫ Z in Gsetᶜ, Cbad * allRWbMean α χ row N flow s i j Z ∂μ := by
        refine setIntegral_mono_on hExpr.integrableOn hCbad_int.integrableOn hGmeas.compl ?_
        intro Z _
        simpa [Cbad, μ, I, J0, J1] using hdet_le Z
      have hCbad_nonneg : 0 ≤ Cbad := hCbad0
      have hHolder_le : (∫ Z in Gsetᶜ, allRWbMean α χ row N flow s i j Z ∂μ) ≤
          Cm ^ (1 / p) * (N : ℝ) ^ (-(allRBadExp row * ((n - 1 : ℕ) : ℝ) + |η| + 3)) := by
        let q : ℝ := p / (p - 1)
        have hp_pos : 0 < p := by linarith
        have hp_sub : 0 < p - 1 := by linarith
        have hq0 : 0 < q := by dsimp [q]; exact div_pos hp_pos hp_sub
        have hpq : p.HolderConjugate q := by
          rw [Real.holderConjugate_iff]
          refine ⟨hp1, ?_⟩
          dsimp [q]
          field_simp [hp_pos.ne', hp_sub.ne']
          ring
        have hHolder := setIntegral_le_moment_rpow hp1 hq0 hpq hWb_memLp
          (fun Z => allRWbMean_nonneg χ row flow s i j Z) hGmeas.compl hWb_moment
        -- exponent choice
        let Kbad : ℝ := allRBadExp row * ((n - 1 : ℕ) : ℝ)
        let D : ℝ := (Kbad + |η| + 3) * q
        have hGcompl : Gsetᶜ = {Z : Config N | ¬ PredictionGoodRow Cg α T f χ row flow s N Z} := by
          ext Z
          simp [Gset]
        have hprobD : μ.real Gsetᶜ ≤ (N : ℝ) ^ (-D) := by
          rw [hGcompl]
          have hDeq : D = (allRBadExp row * ((n - 1 : ℕ) : ℝ) + |η| + 3) * (p / (p - 1)) := by
            dsimp [D, Kbad, q]
          rw [hDeq]
          simpa [μ] using hgoodprob
        have hreal_nn : 0 ≤ (μ.real Gsetᶜ) := measureReal_nonneg
        have hN_D_nn : 0 ≤ (N : ℝ) ^ (-D) := Real.rpow_nonneg hNpos.le _
        have hpinv_q : 0 ≤ 1 / q := by positivity
        have hpow_le := Real.rpow_le_rpow hreal_nn hprobD hpinv_q
        have hpow_eq : ((N : ℝ) ^ (-D)) ^ (1 / q) =
            (N : ℝ) ^ (-(Kbad + |η| + 3)) := by
          rw [← Real.rpow_mul hNpos.le]
          congr 1
          dsimp [D]
          field_simp [hq0.ne']
        have hKbad : Kbad + |η| + 3 = Kbad + |η| + 3 := rfl
        have hpow_le' : (μ.real Gsetᶜ) ^ (1 / q) ≤
            (N : ℝ) ^ (-(Kbad + |η| + 3)) := by
          rw [hpow_eq] at hpow_le
          exact hpow_le
        have hmul_le : Cm ^ (1 / p) * (μ.real Gsetᶜ) ^ (1 / q) ≤
            Cm ^ (1 / p) * (N : ℝ) ^ (-(Kbad + |η| + 3)) :=
          mul_le_mul_of_nonneg_left hpow_le' (Real.rpow_nonneg hCm _)
        exact le_trans hHolder hmul_le
      have hbad_final : (∫ Z in Gsetᶜ, Cbad * allRWbMean α χ row N flow s i j Z ∂μ) ≤
          (N : ℝ) ^ η * Base := by
        rw [integral_const_mul]
        have hEq : Cbad * (∫ Z in Gsetᶜ, allRWbMean α χ row N flow s i j Z ∂μ) ≤
            Cbad * (Cm ^ (1 / p) *
              (N : ℝ) ^ (-(allRBadExp row * ((n - 1 : ℕ) : ℝ) + |η| + 3))) :=
          mul_le_mul_of_nonneg_left hHolder_le hCbad0
        have hcombine : Cbad * (Cm ^ (1 / p) *
              (N : ℝ) ^ (-(allRBadExp row * ((n - 1 : ℕ) : ℝ) + |η| + 3))) =
            ((1 + 4 * 65 : ℝ) ^ (n - 1) * Cm ^ (1 / p)) *
              (N : ℝ) ^ (-|η| - 3) := by
          dsimp [Cbad]
          have hexp : allRBadExp row * ((n - 1 : ℕ) : ℝ) +
              (-(allRBadExp row * ((n - 1 : ℕ) : ℝ) + |η| + 3)) = -|η| - 3 := by ring
          calc (1 + 4 * 65 : ℝ) ^ (n - 1) * (N : ℝ) ^ (allRBadExp row * ((n - 1 : ℕ) : ℝ)) *
                (Cm ^ (1 / p) * (N : ℝ) ^ (-(allRBadExp row * ((n - 1 : ℕ) : ℝ) + |η| + 3)))
              = ((1 + 4 * 65 : ℝ) ^ (n - 1) * Cm ^ (1 / p)) *
                  ((N : ℝ) ^ (allRBadExp row * ((n - 1 : ℕ) : ℝ)) *
                    (N : ℝ) ^ (-(allRBadExp row * ((n - 1 : ℕ) : ℝ) + |η| + 3))) := by ring
            _ = ((1 + 4 * 65 : ℝ) ^ (n - 1) * Cm ^ (1 / p)) *
                  (N : ℝ) ^ (-|η| - 3) := by
                rw [← Real.rpow_add hNpos, hexp]
        have hscalar3 : ((1 + 4 * 65 : ℝ) ^ (n - 1) * Cm ^ (1 / p)) *
            (N : ℝ) ^ (-|η| - 3) ≤ (N : ℝ) ^ (η - 2) := by
          have h := hscalar.2.2
          linarith
        have hle_exp : (N : ℝ) ^ (η - 2) ≤ (N : ℝ) ^ η * Base := by
          have hpow : (N : ℝ) ^ (η - 2) ≤ (N : ℝ) ^ η * (N : ℝ)⁻¹ := by
            have hηle : η - 2 ≤ η + (-1) := by linarith
            calc (N : ℝ) ^ (η - 2) ≤ (N : ℝ) ^ (η + (-1)) :=
                  Real.rpow_le_rpow_of_exponent_le hN1 hηle
              _ = (N : ℝ) ^ η * (N : ℝ) ^ (-1 : ℝ) := Real.rpow_add hNpos η (-1)
              _ = (N : ℝ) ^ η * (N : ℝ)⁻¹ := by rw [Real.rpow_neg_one]
          have hBase : (N : ℝ)⁻¹ ≤ Base := by
            dsimp [Base]
            have h1 : 0 ≤ (signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) := by
              have h2 := Real.rpow_nonneg (signB_pos' row hN).le (1 + (row.d : ℝ))
              positivity
            linarith
          have hη := Real.rpow_nonneg hNpos.le η
          calc (N : ℝ) ^ (η - 2) ≤ (N : ℝ) ^ η * (N : ℝ)⁻¹ := hpow
            _ ≤ (N : ℝ) ^ η * Base := mul_le_mul_of_nonneg_left hBase hη
        calc Cbad * (∫ Z in Gsetᶜ, allRWbMean α χ row N flow s i j Z ∂μ)
            ≤ Cbad * (Cm ^ (1 / p) *
                (N : ℝ) ^ (-(allRBadExp row * ((n - 1 : ℕ) : ℝ) + |η| + 3))) := hEq
          _ = ((1 + 4 * 65 : ℝ) ^ (n - 1) * Cm ^ (1 / p)) *
                (N : ℝ) ^ (-|η| - 3) := hcombine
          _ ≤ (N : ℝ) ^ (η - 2) := hscalar3
          _ ≤ (N : ℝ) ^ η * Base := hle_exp
      exact le_trans hmono hbad_final
    -- split the integral
    have hsplit := integral_add_compl (μ := μ) (f := allRPowMean α χ row N flow s i j r)
      hGmeas hExpr
    calc (∫ Z, allRPowMean α χ row N flow s i j r Z ∂μ)
        = (∫ Z in Gset, allRPowMean α χ row N flow s i j r Z ∂μ) +
            (∫ Z in Gsetᶜ, allRPowMean α χ row N flow s i j r Z ∂μ) := hsplit.symm
      _ ≤ C0 * (N : ℝ) ^ η * Base + (N : ℝ) ^ η * Base := add_le_add hG_le hbad_le
      _ = (C0 + 1) * (N : ℝ) ^ η * Base := by ring
      _ = (C0 + 1) * (N : ℝ) ^ η *
            ((signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹) := rfl
  · -- non-integrable case: the Bochner integral is zero
    rw [integral_undef hExpr]
    exact hTarget_nonneg

end RieszChaos.ProofsB.S10.M1
