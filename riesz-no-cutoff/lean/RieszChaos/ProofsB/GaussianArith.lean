module

public import RieszChaos.ProofsB.FiniteAux

/-!
# Asymptotic arithmetic helpers for the Gaussian path-loss assembly
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal BigOperators

namespace RieszChaos

noncomputable section

lemma rpow_eq_exp_log {x : ℝ} (hx : 0 < x) (y : ℝ) :
    x ^ y = Real.exp (y * Real.log x) := by
  rw [Real.rpow_def_of_pos hx]
  ring_nf

lemma eventually_rpow_le_const {δ K : ℝ} (hδ : 0 < δ) (hK : 0 ≤ K) :
    ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (-δ) * K ≤ 1 := by
  have htend : Tendsto (fun N : ℕ => (N : ℝ) ^ (-δ) * K) atTop (𝓝 0) := by
    have hpow : Tendsto (fun x : ℝ => x ^ (-δ)) atTop (𝓝 0) := by
      simpa using tendsto_rpow_neg_atTop hδ
    have hb : Tendsto (fun _ : ℕ => K) atTop (𝓝 K) := tendsto_const_nhds
    have h := (hpow.comp tendsto_natCast_atTop_atTop).mul hb
    simpa using h
  exact htend.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1))

lemma eventually_rpow_mul_log_le_one {δ : ℝ} (hδ : 0 < δ) {tStar : ℝ} (htStar : 0 ≤ tStar) :
    ∀ᶠ N : ℕ in atTop,
      tStar * (Real.log (N : ℝ)) ^ (2 / 3 : ℝ) * (N : ℝ) ^ (-δ) ≤ 1 := by
  have hlog := eventually_log_le_rpow (δ := δ / 8) (by positivity)
  have htStar_le : ∀ᶠ N : ℕ in atTop, tStar ≤ (N : ℝ) ^ (δ / 6) := by
    have htop : Tendsto (fun N : ℕ => (N : ℝ) ^ (δ / 6)) atTop atTop :=
      (tendsto_rpow_atTop (by positivity : (0 : ℝ) < δ / 6)).comp tendsto_natCast_atTop_atTop
    exact htop.eventually (eventually_ge_atTop tStar)
  have htail : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (-(3 * δ / 4)) ≤ 1 := by
    have hpow : Tendsto (fun x : ℝ => x ^ (-(3 * δ / 4))) atTop (𝓝 0) := by
      simpa using tendsto_rpow_neg_atTop (by positivity : (0 : ℝ) < 3 * δ / 4)
    exact (hpow.comp tendsto_natCast_atTop_atTop).eventually
      (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [hlog, htStar_le, htail, eventually_ge_atTop (1 : ℕ)] with N hlogN htN htailN hN1
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hlog_nonneg : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN1)
  have h1 : (Real.log (N : ℝ)) ^ (2 / 3 : ℝ) ≤ ((N : ℝ) ^ (δ / 8)) ^ (2 / 3 : ℝ) :=
    Real.rpow_le_rpow hlog_nonneg hlogN (by norm_num)
  have h2 : ((N : ℝ) ^ (δ / 8)) ^ (2 / 3 : ℝ) = (N : ℝ) ^ (δ / 12) := by
    rw [← Real.rpow_mul hNpos.le]
    congr 1; ring
  have hlog_le : (Real.log (N : ℝ)) ^ (2 / 3 : ℝ) ≤ (N : ℝ) ^ (δ / 12) :=
    h1.trans (le_of_eq h2)
  have hprod : tStar * (Real.log (N : ℝ)) ^ (2 / 3 : ℝ) ≤ (N : ℝ) ^ (δ / 4) := by
    calc tStar * (Real.log (N : ℝ)) ^ (2 / 3 : ℝ)
        ≤ (N : ℝ) ^ (δ / 6) * (N : ℝ) ^ (δ / 12) :=
          mul_le_mul htN hlog_le (Real.rpow_nonneg hlog_nonneg _)
            (Real.rpow_nonneg hNpos.le _)
      _ = (N : ℝ) ^ (δ / 4) := by
          rw [← Real.rpow_add hNpos]
          congr 1; ring
  calc tStar * (Real.log (N : ℝ)) ^ (2 / 3 : ℝ) * (N : ℝ) ^ (-δ)
      ≤ (N : ℝ) ^ (δ / 4) * (N : ℝ) ^ (-δ) :=
        mul_le_mul_of_nonneg_right hprod (Real.rpow_nonneg hNpos.le _)
    _ = (N : ℝ) ^ (-(3 * δ / 4)) := by
        rw [← Real.rpow_add hNpos]
        congr 1; ring
    _ ≤ 1 := htailN

lemma eventually_smallTime_arith_headline {K0 : ℝ} (hK0 : 0 < K0) :
    ∀ᶠ N : ℕ in atTop, 0 < Real.log (N : ℝ) ∧
      ∀ t : ℝ, K0 / Real.log (N : ℝ) ≤ t → 0 < t →
        ((gaussianHeadlineM N : ℝ) ^ 2 * (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤
          t * (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * (1 / 1000 : ℝ) / 3) *
            (Real.log (N : ℝ)) ^ (2 / 3 : ℝ)) := by
  have h := eventually_smallTime_arith (γ := (1 / 1000 : ℝ)) (K0 := K0) (c := 1)
    (by norm_num) (by norm_num) one_pos hK0
  have hlogpos : ∀ᶠ N : ℕ in atTop, 0 < Real.log (N : ℝ) := by
    have h2 : ∀ᶠ N : ℕ in atTop, 2 ≤ N := eventually_atTop.2 ⟨2, fun N hN => hN⟩
    filter_upwards [h2] with N hN2
    refine Real.log_pos ?_
    exact_mod_cast (show 1 < N by omega)
  filter_upwards [h, hlogpos] with N hN hlogN
  refine ⟨hlogN, ?_⟩
  intro t ht htpos
  have ht' : K0 / (1 * Real.log (N : ℝ)) ≤ t := by simpa using ht
  simpa using hN t ht' htpos

lemma eventually_gaussianHeadlineM_facts (m0 : ℕ) :
    ∀ᶠ N : ℕ in atTop,
      2 ≤ N ∧ m0 ≤ gaussianHeadlineM N ∧
      Real.log (N : ℝ) / 1000 ≤ Real.log (gaussianHeadlineM N : ℝ) ∧
      (gaussianHeadlineM N : ℝ) ≤ (N : ℝ) ^ (1 / 500 : ℝ) := by
  have h2 : ∀ᶠ N : ℕ in atTop, 2 ≤ N := eventually_atTop.2 ⟨2, fun N hN => hN⟩
  have hge := eventually_gaussianHeadlineM_ge m0
  have hlog := eventually_log_gaussianHeadlineM_ge
  have hpow2 : ∀ᶠ N : ℕ in atTop, (2 : ℝ) ≤ (N : ℝ) ^ (1 / 500 : ℝ) := by
    have ht := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 500)).comp
      tendsto_natCast_atTop_atTop
    exact ht.eventually (eventually_ge_atTop 2)
  filter_upwards [h2, hge, hlog, hpow2] with N hN2 hgeN hlogN hpow2N
  have hN1 : 1 ≤ N := by omega
  exact ⟨hN2, hgeN, hlogN, gaussianHeadlineM_le_rpow hN1 hpow2N⟩

end

end RieszChaos
