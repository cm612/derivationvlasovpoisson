module

public import RieszChaos.ProofsB.S10.AllR.S10AllRCore
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# S10: the `r ≥ 2` background-row estimate `all_r_mean` (TeX 1640--1673)

We prove the `all_r_mean` field of `S10RowInputs` for `r ≥ 2` from the
deterministic operator bound `predictionBStar_B1_B0pow_row_bound` of
`S10Recurrence.lean`, the good-event row bounds (`PredictionGood` and the
S9 deterministic comparison `J^l ≤ 65 H^l`) and the `r = 0` mean-row bound
`B0W_mean` (the calculation using `eq:J`, owned by the `r = 0` component).

The complement of the good event is controlled through the probability
`μ(Gᶜ) ≤ N^{-D}` and an `L^p` moment bound (`1 < p`) on the mean row of
`W^{b,-j}`; both are stated as explicit hypotheses below.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal

namespace RieszChaos.ProofsB.S10

open RieszChaos

/-- Hölder bound on a measurable set: for `f ≥ 0` with a finite `L^p`
moment (`1 < p`), the integral over `B` is at most
`(∫ f^p)^{1/p} (μ B)^{1/q}`. -/
lemma setIntegral_le_moment_rpow
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {p q : ℝ} (hp1 : 1 < p) (hq0 : 0 < q) (hpq : p.HolderConjugate q)
    {f : α → ℝ} (hf : MemLp f (ENNReal.ofReal p) μ) (hnn : ∀ x, 0 ≤ f x)
    {B : Set α} (hB : MeasurableSet B) {Cm : ℝ}
    (hfm : (∫ x, (f x) ^ p ∂μ) ≤ Cm) :
    ∫ x in B, f x ∂μ ≤ Cm ^ (1 / p) * (μ.real B) ^ (1 / q) := by
  have hp0 : 0 < p := by linarith
  let g : α → ℝ := B.indicator (fun _ => (1 : ℝ))
  have hg_nonneg : ∀ x, 0 ≤ g x := by
    intro x
    by_cases hx : x ∈ B <;> simp [g, hx]
  have hg_mem : MemLp g (ENNReal.ofReal q) μ := by
    refine memLp_indicator_const (ENNReal.ofReal q) hB.nullMeasurableSet 1 (Or.inr ?_)
    exact measure_ne_top μ B
  have hnonneg_ae : 0 ≤ᵐ[μ] f := Eventually.of_forall hnn
  have hg_ae : 0 ≤ᵐ[μ] g := Eventually.of_forall hg_nonneg
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg hpq hnonneg_ae hg_ae hf hg_mem
  have hprod : (fun x => f x * g x) = B.indicator f := by
    funext x
    by_cases hx : x ∈ B <;> simp [g, Set.indicator, hx]
  have hleft : ∫ x in B, f x ∂μ = ∫ x, f x * g x ∂μ := by
    rw [hprod, integral_indicator hB]
  have hgq : ∫ x, g x ^ q ∂μ = μ.real B := by
    have hEq : (fun x => g x ^ q) = B.indicator (fun _ : α => (1 : ℝ)) := by
      funext x
      by_cases hx : x ∈ B <;> simp [g, Set.indicator, hx, Real.zero_rpow hq0.ne']
    rw [hEq]
    change ∫ x : α, B.indicator (1 : α → ℝ) x ∂μ = μ.real B
    exact integral_indicator_one hB
  have hfp_nonneg : 0 ≤ ∫ x, (f x) ^ p ∂μ :=
    integral_nonneg fun x => Real.rpow_nonneg (hnn x) p
  have hbase_le : (∫ x, (f x) ^ p ∂μ) ^ (1 / p) ≤ Cm ^ (1 / p) := by
    have hpinv : 0 ≤ 1 / p := by positivity
    exact Real.rpow_le_rpow hfp_nonneg hfm hpinv
  have hholder' : ∫ x, f x * g x ∂μ ≤
      (∫ x, (f x) ^ p ∂μ) ^ (1 / p) * (μ.real B) ^ (1 / q) := by
    simpa [hgq] using hholder
  rw [hleft]
  calc ∫ x, f x * g x ∂μ
      ≤ (∫ x, (f x) ^ p ∂μ) ^ (1 / p) * (μ.real B) ^ (1 / q) := hholder'
    _ ≤ Cm ^ (1 / p) * (μ.real B) ^ (1 / q) :=
        mul_le_mul_of_nonneg_right hbase_le (Real.rpow_nonneg (measureReal_nonneg) _)

/-- Exact `all_r_mean` field for `r ≥ 2`, conditional on the explicit
good-event probability/measurability, the `r = 0` mean-row bound
`B0W_mean`, its integrability, and an `L^p` moment bound for the mean row
of `W^{b,-j}`. -/
theorem all_r_mean_field
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {η C0 Cg Cm p : ℝ}
    (hμ : IsProbabilityMeasure (productLaw f s N))
    (hframe : IsVlasovFrame α T f flow.Φ)
    (hrow : IsSignScaleRow row) (hN : 1 ≤ N) (hn : 2 ≤ n)
    (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hC0 : 0 ≤ C0) (hCg : 0 < Cg)
    (hGmeas : MeasurableSet {Z : Config N | PredictionGood Cg α T f χ flow s N Z})
    (hgoodprob : ∀ D : ℝ, (productLaw f s N).real
        {Z : Config N | ¬ PredictionGood Cg α T f χ flow s N Z} ≤ (N : ℝ) ^ (-D))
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
  let Gset : Set (Config N) := {Z | PredictionGood Cg α T f χ flow s N Z}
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
        have hex : ∃ rrow : Fin 2, row = signRowOf rrow := by
          rcases hrow with h | h
          · exact ⟨0, by rw [h, signRowOf_zero]⟩
          · exact ⟨1, by rw [h, signRowOf_one]⟩
        obtain ⟨rrow, hrrow⟩ := hex
        have hKH : ∀ k' p' : Fin N,
            predictionJ row N (predictionRadii row N (0 : Fin 2)) flow.Φ s k' p' Z ≤
              65 * predictionH row N (predictionRadii row N (0 : Fin 2)) flow.Φ s k' p' Z := by
          intro k' p'
          rw [predictionRadii_zero]
          exact predictionJ_le_predictionH_65 (Z := Z) hframe hrow hN hs (Or.inl rfl) k' p'
        have h := predictionRowSum_J_le_good (Cg := Cg) (K := 65) hCg.le
          (by norm_num : (0 : ℝ) ≤ 65) hZ hrow hN hrrow (0 : Fin 2) hKH i j
        have h' := h k hk
        simpa [I, J0, predictionRadii_zero] using h'
      have hrow1 : ∀ k ∈ I,
          predictionRowSum (J1 Z) I k ≤ 65 * (Cg * predictionTarget row N 1) := by
        intro k hk
        have hex : ∃ rrow : Fin 2, row = signRowOf rrow := by
          rcases hrow with h | h
          · exact ⟨0, by rw [h, signRowOf_zero]⟩
          · exact ⟨1, by rw [h, signRowOf_one]⟩
        obtain ⟨rrow, hrrow⟩ := hex
        have hKH : ∀ k' p' : Fin N,
            predictionJ row N (predictionRadii row N (1 : Fin 2)) flow.Φ s k' p' Z ≤
              65 * predictionH row N (predictionRadii row N (1 : Fin 2)) flow.Φ s k' p' Z := by
          intro k' p'
          rw [predictionRadii_one]
          exact predictionJ_le_predictionH_65 (Z := Z) hframe hrow hN hs (Or.inr rfl) k' p'
        have h := predictionRowSum_J_le_good (Cg := Cg) (K := 65) hCg.le
          (by norm_num : (0 : ℝ) ≤ 65) hZ hrow hN hrrow (1 : Fin 2) hKH i j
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
        have hGcompl : Gsetᶜ = {Z : Config N | ¬ PredictionGood Cg α T f χ flow s N Z} := by
          ext Z
          simp [Gset]
        have hprobD : μ.real Gsetᶜ ≤ (N : ℝ) ^ (-D) := by
          rw [hGcompl]
          simpa [μ] using hgoodprob D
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


/-- `all_r_mean_field` with the `S10RowInputs.all_r_mean` expression
written out (definitionally equal to `allRPowMean`). -/
theorem all_r_mean_S10RowInputs_field
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {η C0 Cg Cm p : ℝ}
    (hμ : IsProbabilityMeasure (productLaw f s N))
    (hframe : IsVlasovFrame α T f flow.Φ)
    (hrow : IsSignScaleRow row) (hN : 1 ≤ N) (hn : 2 ≤ n)
    (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hC0 : 0 ≤ C0) (hCg : 0 < Cg)
    (hGmeas : MeasurableSet {Z : Config N | PredictionGood Cg α T f χ flow s N Z})
    (hgoodprob : ∀ D : ℝ, (productLaw f s N).real
        {Z : Config N | ¬ PredictionGood Cg α T f χ flow s N Z} ≤ (N : ℝ) ^ (-D))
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
      (∫ Z, predictionRowMean (predictionIndexSet i j)
        (fun k => predictionBStar (predictionJMatrix row N (signBPrime row N) flow.Φ s Z)
          (predictionIndexSet i j)
          (predictionBStarPow (predictionJMatrix row N (signB row N) flow.Φ s Z)
            (predictionIndexSet i j) r
            (fun p => predictionWNoJ α χ row N (signB row N) i j p Z)) k)
        ∂(productLaw f s N)) ≤
      (C0 + 1) * (N : ℝ) ^ η *
        ((signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹) := by
  intro r hr2 hrn
  simpa [allRPowMean] using
    all_r_mean_field hμ hframe hrow hN hn hs hC0 hCg hGmeas hgoodprob
      hB0_int hB0 hp1 hCm hWb_memLp hWb_moment hscalar r hr2 hrn
