module

public import RieszChaos.Soft.ExactCoulombDefs
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
open MeasureTheory Filter Topology Set
open scoped Topology ENNReal NNReal InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos

/-- Polynomial logarithmic factors are absorbed by any positive power of `N`. -/
lemma tendsto_rpow_mul_log_pow_mul_rpow_neg {γ δ C : ℝ} {k : ℕ}
    (hC : 0 ≤ C) (hγ : 0 ≤ γ) (hγδ : γ < δ) :
    Tendsto (fun N : ℕ => (N : ℝ) ^ γ *
        (C * (1 + Real.log (N : ℝ)) ^ k * (N : ℝ) ^ (-δ))) atTop (𝓝 0) := by
  have ha : 0 < δ - γ := sub_pos.mpr hγδ
  set a : ℝ := δ - γ with hadef
  let η : ℝ := a / (2 * ((k : ℝ) + 1))
  have hη : 0 < η := by
    dsimp [η]
    positivity
  let C' : ℝ := (1 + 1 / η) ^ k
  have hC' : 0 ≤ C' := by dsimp [C']; positivity
  have hlog_bound : ∀ N : ℕ, 1 ≤ N →
      1 + Real.log (N : ℝ) ≤ (1 + 1 / η) * (N : ℝ) ^ η := by
    intro N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hNge : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hNrpow1 : (1 : ℝ) ≤ (N : ℝ) ^ η :=
      Real.one_le_rpow hNge hη.le
    have hlogrpow : Real.log ((N : ℝ) ^ η) = η * Real.log (N : ℝ) :=
      Real.log_rpow hNpos η
    have hlog_le : Real.log ((N : ℝ) ^ η) ≤ (N : ℝ) ^ η - 1 :=
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hNpos η)
    have hηlog : η * Real.log (N : ℝ) ≤ (N : ℝ) ^ η := by
      rw [← hlogrpow]; linarith
    have hlog_le' : Real.log (N : ℝ) ≤ (1 / η) * (N : ℝ) ^ η := by
      have hdiv : Real.log (N : ℝ) ≤ (N : ℝ) ^ η / η := by
        rw [le_div_iff₀ hη]
        simpa [mul_comm] using hηlog
      simpa [div_eq_mul_inv, mul_comm] using hdiv
    have hinvη0 : 0 ≤ 1 / η := by positivity
    have h1 : 1 ≤ (1 + 1 / η) * (N : ℝ) ^ η := by
      have hfac : (1 : ℝ) ≤ 1 + 1 / η := by linarith
      calc (1 : ℝ) = 1 * 1 := (mul_one 1).symm
        _ ≤ (1 + 1 / η) * (N : ℝ) ^ η :=
            mul_le_mul hfac hNrpow1 zero_le_one (by linarith)
    have h2 : (1 / η) * (N : ℝ) ^ η ≤ (1 + 1 / η) * (N : ℝ) ^ η := by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hNpos.le η)
      linarith
    linarith
  have hpow_bound : ∀ N : ℕ, 1 ≤ N →
      (1 + Real.log (N : ℝ)) ^ k ≤ C' * (N : ℝ) ^ (η * (k : ℝ)) := by
    intro N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hbase0 : 0 ≤ 1 + Real.log (N : ℝ) := by
      have := Real.log_nonneg (by exact_mod_cast hN : (1 : ℝ) ≤ N)
      linarith
    have h := pow_le_pow_left₀ hbase0 (hlog_bound N hN) k
    calc (1 + Real.log (N : ℝ)) ^ k
        ≤ ((1 + 1 / η) * (N : ℝ) ^ η) ^ k := h
      _ = (1 + 1 / η) ^ k * ((N : ℝ) ^ η) ^ k := by rw [mul_pow]
      _ = C' * ((N : ℝ) ^ η) ^ k := rfl
      _ = C' * (N : ℝ) ^ (η * (k : ℝ)) := by
          rw [← Real.rpow_natCast ((N : ℝ) ^ η) k, ← Real.rpow_mul hNpos.le η (k : ℝ)]
  have hηk_le : η * (k : ℝ) ≤ a / 2 := by
    dsimp [η, a]
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hposa : 0 ≤ δ - γ := ha.le
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * ((k : ℝ) + 1))]
    nlinarith
  have hupper : ∀ᶠ N : ℕ in atTop,
      (N : ℝ) ^ γ * (C * (1 + Real.log (N : ℝ)) ^ k * (N : ℝ) ^ (-δ)) ≤
        (C * C') * (N : ℝ) ^ (-(a / 2)) := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hNge : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hfirst : (1 + Real.log (N : ℝ)) ^ k ≤ C' * (N : ℝ) ^ (η * (k : ℝ)) :=
      hpow_bound N hN
    have heta0 : 0 ≤ η * (k : ℝ) := mul_nonneg hη.le (Nat.cast_nonneg k)
    have hpowle : (N : ℝ) ^ (η * (k : ℝ)) ≤ (N : ℝ) ^ (a / 2) :=
      Real.rpow_le_rpow_of_exponent_le hNge hηk_le
    have hmain : (N : ℝ) ^ γ * (C * (1 + Real.log (N : ℝ)) ^ k * (N : ℝ) ^ (-δ)) ≤
        (N : ℝ) ^ γ * (C * (C' * (N : ℝ) ^ (a / 2)) * (N : ℝ) ^ (-δ)) := by
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hNpos.le γ)
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hNpos.le (-δ))
      exact mul_le_mul_of_nonneg_left
        (hfirst.trans (mul_le_mul_of_nonneg_left hpowle hC')) hC
    have hcombine : (N : ℝ) ^ γ * (C * (C' * (N : ℝ) ^ (a / 2)) * (N : ℝ) ^ (-δ)) =
        (C * C') * ((N : ℝ) ^ γ * (N : ℝ) ^ (a / 2) * (N : ℝ) ^ (-δ)) := by ring
    rw [hcombine] at hmain
    have hexp : (N : ℝ) ^ γ * (N : ℝ) ^ (a / 2) * (N : ℝ) ^ (-δ) =
        (N : ℝ) ^ (-(a / 2)) := by
      rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
      congr 1
      dsimp [a]
      ring
    rw [hexp] at hmain
    exact hmain
  have hlim : Tendsto (fun N : ℕ => (C * C') * (N : ℝ) ^ (-(a / 2)))
      atTop (𝓝 0) := by
    have h1 := tendsto_rpow_neg_atTop (y := a / 2) (by positivity)
    have h2 : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop
    have h3 := h1.comp h2
    simpa using h3.const_mul (C * C')
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ hupper
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlog0 : 0 ≤ 1 + Real.log (N : ℝ) := by
    have := Real.log_nonneg (by exact_mod_cast hN : (1 : ℝ) ≤ N)
    linarith
  positivity

/-- All exact-Coulomb error/discard factors are bounded by a constant times
`(1 + log N)^k N^{-δ}` for `δ = min σ (1/6 - σ)`. -/
lemma exactCoulomb_factors_le_rpow {σ : ℝ} (hσ0 : 0 < σ) (hσ6 : σ < 1 / 6) :
    ∃ (Cerr Cdisc Cqtr Cqdisc Cqdisc2 : ℝ) (k : ℕ),
      0 ≤ Cerr ∧ 0 ≤ Cdisc ∧ 0 ≤ Cqtr ∧ 0 ≤ Cqdisc ∧ 0 ≤ Cqdisc2 ∧
      ∀ᶠ N : ℕ in atTop, 1 ≤ N →
        exactCoulombErrorFactor σ N ≤
            Cerr * (1 + Real.log (N : ℝ)) ^ k * (N : ℝ) ^ (-min σ (1 / 6 - σ)) ∧
        exactCoulombDiscardFactor σ N ≤
            Cdisc * (1 + Real.log (N : ℝ)) ^ k * (N : ℝ) ^ (-min σ (1 / 6 - σ)) ∧
        softCutoffScale σ N * Real.sqrt (softLogScale σ N) ≤
            Cqtr * (1 + Real.log (N : ℝ)) ^ k * (N : ℝ) ^ (-min σ (1 / 6 - σ)) ∧
        exactTruncationScale N / softCutoffScale σ N ≤
            Cqdisc * (1 + Real.log (N : ℝ)) ^ k * (N : ℝ) ^ (-min σ (1 / 6 - σ)) ∧
        (1 : ℝ) / Real.sqrt (N : ℝ) ≤
            Cqdisc2 * (1 + Real.log (N : ℝ)) ^ k * (N : ℝ) ^ (-min σ (1 / 6 - σ)) := by
  let δ : ℝ := min σ (1 / 6 - σ)
  have hδ0 : 0 < δ := lt_min hσ0 (by linarith)
  have hδσ : δ ≤ σ := min_le_left _ _
  have hδ16 : δ ≤ 1 / 6 - σ := min_le_right _ _
  have hδ233 : δ ≤ 2 / 3 - 3 * σ := by
    have h1 : 1 / 6 - σ ≤ 2 / 3 - 3 * σ := by linarith
    exact hδ16.trans h1
  have hδ23 : δ ≤ 2 / 3 - σ := by
    have h1 : σ ≤ 2 / 3 - σ := by linarith
    exact hδσ.trans h1
  have hδhalf : δ ≤ 1 / 2 := by
    have h1 : σ < 1 / 2 := by linarith
    exact hδσ.trans h1.le
  refine ⟨2, 2, 1, 1, 1, 1, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop 2] with N hN hN1
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hNge : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hNge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hL1 : (1 : ℝ) ≤ 1 + Real.log (N : ℝ) := by
    have h := Real.log_nonneg hNge
    linarith
  have hL0 : 0 ≤ 1 + Real.log (N : ℝ) := by linarith
  have hδle : ∀ {e : ℝ}, e ≤ -δ → (N : ℝ) ^ e ≤ (N : ℝ) ^ (-δ) :=
    fun he => Real.rpow_le_rpow_of_exponent_le hNge he
  have hd_inv : (softCutoffScale σ N) ^ (-1 : ℝ) = (N : ℝ) ^ σ := by
    unfold softCutoffScale
    have h := Real.rpow_mul hNpos.le (-σ) (-1 : ℝ)
    have h' : (N : ℝ) ^ ((-σ) * (-1 : ℝ)) = (N : ℝ) ^ σ := by
      congr 1; ring
    rw [← Real.rpow_mul hNpos.le (-σ) (-1 : ℝ)]
    exact h'
  have hd_inv3 : (softCutoffScale σ N) ^ (-3 : ℝ) = (N : ℝ) ^ (3 * σ) := by
    unfold softCutoffScale
    rw [← Real.rpow_mul hNpos.le (-σ) (-3 : ℝ)]
    congr 1; ring
  have ha_inv_half : (exactTruncationScale N) ^ (-(1 / 2 : ℝ)) = (N : ℝ) ^ (1 / 3 : ℝ) := by
    unfold exactTruncationScale
    rw [← Real.rpow_mul hNpos.le (-(2 / 3 : ℝ)) (-(1 / 2 : ℝ))]
    congr 1; norm_num
  -- helper term bounds
  have hterm1 : (N : ℝ) ^ (-(1 / 2 : ℝ)) * (N : ℝ) ^ σ * (N : ℝ) ^ (1 / 3 : ℝ) ≤
      (N : ℝ) ^ (-δ) := by
    rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
    apply hδle
    linarith
  have hterm2 : (N : ℝ) ^ (-1 : ℝ) * (N : ℝ) ^ (3 * σ) * (N : ℝ) ^ (1 / 3 : ℝ) ≤
      (N : ℝ) ^ (-δ) := by
    rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
    apply hδle
    linarith
  have herr : exactCoulombErrorFactor σ N ≤ 2 * (N : ℝ) ^ (-δ) := by
    unfold exactCoulombErrorFactor
    rw [hd_inv, hd_inv3, ha_inv_half]
    have h1 := hterm1
    have h2 := hterm2
    rw [show (N : ℝ) ^ (-1 : ℝ) = (N : ℝ) ^ (-(1 : ℝ)) by ring_nf] at h2
    nlinarith
  have hdisc_term1 : exactTruncationScale N * (softCutoffScale σ N) ^ (-3 : ℝ) ≤
      (N : ℝ) ^ (-δ) := by
    unfold exactTruncationScale
    rw [hd_inv3, ← Real.rpow_add hNpos]
    apply hδle
    linarith
  have hdisc_term2 : Real.sqrt (N : ℝ) * exactTruncationScale N *
      (softCutoffScale σ N) ^ (-1 : ℝ) ≤ (N : ℝ) ^ (-δ) := by
    unfold exactTruncationScale
    rw [Real.sqrt_eq_rpow, hd_inv]
    rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
    have hsq : (1 : ℝ) / 2 = ((1 : ℝ) / 2 : ℝ) := rfl
    -- (N)^(1/2) * N^(-2/3) * N^σ = N^(1/2-2/3+σ)
    rw [show ((1 : ℝ) / 2) + (-(2 / 3 : ℝ)) + σ = 1 / 2 - 2 / 3 + σ by ring]
    apply hδle
    linarith
  have hdisc : exactCoulombDiscardFactor σ N ≤ 2 * (N : ℝ) ^ (-δ) := by
    unfold exactCoulombDiscardFactor
    have h1 := hdisc_term1
    have h2 := hdisc_term2
    nlinarith
  have hqtr : softCutoffScale σ N * Real.sqrt (softLogScale σ N) ≤
      (N : ℝ) ^ (-δ) * (1 + Real.log (N : ℝ)) := by
    have hlogpos : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hNge
    have hlogscale_eq : softLogScale σ N = σ * Real.log (N : ℝ) :=
      softLogScale_eq_mul_log (by omega)
    have hsqrt_le : Real.sqrt (softLogScale σ N) ≤ 1 + Real.log (N : ℝ) := by
      rw [hlogscale_eq]
      have hy0 : 0 ≤ σ * Real.log (N : ℝ) := mul_nonneg hσ0.le hlogpos
      have hsqrt_le_one_add : Real.sqrt (σ * Real.log (N : ℝ)) ≤ 1 + σ * Real.log (N : ℝ) := by
        rcases le_or_gt (σ * Real.log (N : ℝ)) 1 with hle | hgt
        · have hs := Real.sqrt_le_one.mpr hle
          linarith
        · have hle_sq : σ * Real.log (N : ℝ) ≤ (σ * Real.log (N : ℝ)) ^ 2 := by
            have h1 : (1 : ℝ) ≤ σ * Real.log (N : ℝ) := hgt.le
            nlinarith
          have hs : Real.sqrt (σ * Real.log (N : ℝ)) ≤ σ * Real.log (N : ℝ) := by
            calc Real.sqrt (σ * Real.log (N : ℝ))
                ≤ Real.sqrt ((σ * Real.log (N : ℝ)) ^ 2) := Real.sqrt_le_sqrt hle_sq
              _ = σ * Real.log (N : ℝ) := Real.sqrt_sq hy0
          linarith
      have hσlog_le : σ * Real.log (N : ℝ) ≤ Real.log (N : ℝ) := by
        have := mul_le_mul_of_nonneg_right hσ6.le hlogpos
        linarith
      linarith
    have hcut_le : softCutoffScale σ N ≤ (N : ℝ) ^ (-δ) := by
      unfold softCutoffScale
      exact Real.rpow_le_rpow_of_exponent_le hNge (by linarith)
    have hsqrt0 : 0 ≤ Real.sqrt (softLogScale σ N) := Real.sqrt_nonneg _
    calc softCutoffScale σ N * Real.sqrt (softLogScale σ N)
        ≤ softCutoffScale σ N * (1 + Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hsqrt_le (softCutoffScale_nonneg σ N)
      _ ≤ (N : ℝ) ^ (-δ) * (1 + Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_right hcut_le hL0
  have hqdisc : exactTruncationScale N / softCutoffScale σ N ≤ (N : ℝ) ^ (-δ) := by
    unfold exactTruncationScale
    rw [div_eq_mul_inv, ← Real.rpow_neg_one (softCutoffScale σ N), hd_inv,
      ← Real.rpow_add hNpos]
    apply hδle
    linarith
  have hsqrtN : (1 : ℝ) / Real.sqrt (N : ℝ) ≤ (N : ℝ) ^ (-δ) := by
    rw [one_div, Real.sqrt_eq_rpow, ← Real.rpow_neg hNpos.le]
    apply hδle
    linarith
  -- package with common log exponent 1
  constructor
  · calc exactCoulombErrorFactor σ N
        ≤ 2 * (N : ℝ) ^ (-δ) := herr
      _ ≤ 2 * (1 + Real.log (N : ℝ)) ^ 1 * (N : ℝ) ^ (-δ) := by
          have : (1 : ℝ) ≤ (1 + Real.log (N : ℝ)) ^ 1 := by simpa using hL1
          nlinarith [Real.rpow_nonneg hNpos.le (-δ)]
  constructor
  · calc exactCoulombDiscardFactor σ N
        ≤ 2 * (N : ℝ) ^ (-δ) := hdisc
      _ ≤ 2 * (1 + Real.log (N : ℝ)) ^ 1 * (N : ℝ) ^ (-δ) := by
          have : (1 : ℝ) ≤ (1 + Real.log (N : ℝ)) ^ 1 := by simpa using hL1
          nlinarith [Real.rpow_nonneg hNpos.le (-δ)]
  constructor
  · calc softCutoffScale σ N * Real.sqrt (softLogScale σ N)
        ≤ (N : ℝ) ^ (-δ) * (1 + Real.log (N : ℝ)) := hqtr
      _ = 1 * (1 + Real.log (N : ℝ)) ^ 1 * (N : ℝ) ^ (-δ) := by ring
  constructor
  · calc exactTruncationScale N / softCutoffScale σ N
        ≤ (N : ℝ) ^ (-δ) := hqdisc
      _ ≤ 1 * (1 + Real.log (N : ℝ)) ^ 1 * (N : ℝ) ^ (-δ) := by
          have : (1 : ℝ) ≤ (1 + Real.log (N : ℝ)) ^ 1 := by simpa using hL1
          nlinarith [Real.rpow_nonneg hNpos.le (-δ)]
  · calc (1 : ℝ) / Real.sqrt (N : ℝ)
        ≤ (N : ℝ) ^ (-δ) := hsqrtN
      _ ≤ 1 * (1 + Real.log (N : ℝ)) ^ 1 * (N : ℝ) ^ (-δ) := by
          have : (1 : ℝ) ≤ (1 + Real.log (N : ℝ)) ^ 1 := by simpa using hL1
          nlinarith [Real.rpow_nonneg hNpos.le (-δ)]

end RieszChaos.ProofsB
