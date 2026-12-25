module

public import ChaosF.MathlibImports
public import ChaosF.Barrier.Defs
public import ChaosF.Barrier.ClusterTailLimits

/-! # Section 13, B5 (cluster tail): the designated lower bound and the exterior smallness, for the assembly.

`ct_designated_real`: `cl·v^θ - Cl ≤ L` with `v ≥ aS - 2`, `4 ≤ aS` and `2Cl ≤ q S^θ` gives `(q/2)S^θ ≤ L`, `q = cl (a/2)^θ`.
`ct_Gbound`: `2k/N/Rh² ≤ 4Bμ N^{-1/3}`.  `ct_speed_ev`: the exterior speed excess is `≤ 1` eventually.
`ct_cost_ev`: `N (ε/S_μ)(log²N)^{θ-1} ≤ η p` eventually.  `ct_pow_log`: `(2+L²)^{θ-1} ≤ 3^{θ-1}(L²)^{θ-1}`. -/

@[expose] public section

namespace ChaosF.BarrierProofs

open MeasureTheory Set Filter Topology

theorem ct_designated_real (θ : ℕ) (cl Cl a S v L : ℝ) (hcl : 0 < cl) (ha : 0 < a) (hS4 : 4 / a ≤ S)
    (hv : a * S - 2 ≤ v) (hSbig : 2 * Cl ≤ cl * (a / 2) ^ θ * S ^ θ) (hL : cl * v ^ θ - Cl ≤ L) :
    (cl * (a / 2) ^ θ / 2) * S ^ θ ≤ L := by
  have h4 : 4 ≤ S * a := (div_le_iff₀ ha).1 hS4
  have hv' : a / 2 * S ≤ v := by nlinarith
  have hS0 : 0 ≤ a / 2 * S := by nlinarith
  have hpow : (a / 2 * S) ^ θ ≤ v ^ θ := pow_le_pow_left₀ hS0 hv' θ
  have hmul : (a / 2) ^ θ * S ^ θ ≤ v ^ θ := by
    rw [← mul_pow]; exact hpow
  have hcl' : cl * ((a / 2) ^ θ * S ^ θ) ≤ cl * v ^ θ := mul_le_mul_of_nonneg_left hmul hcl.le
  nlinarith

/-- `2k/N/Rh² ≤ 4Bμ N^{-1/3}` with `Rh = N^{-1/3}`, `2k ≤ 4Bμ`. -/
theorem ct_Gbound (N : ℕ) (hN : 1 ≤ N) (B μ : ℝ) (k : ℝ) (hk : 2 * k ≤ 4 * B * μ) :
    2 * k / N / ((N : ℝ) ^ (-(1 / 3 : ℝ))) ^ 2 ≤ 4 * B * μ * (N : ℝ) ^ (-(1 / 3 : ℝ)) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have h23 : ((N : ℝ) ^ (-(2 / 3 : ℝ)))⁻¹ = (N : ℝ) ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_neg hNpos.le]; norm_num
  have hEq : 2 * k / N / ((N : ℝ) ^ (-(1 / 3 : ℝ))) ^ 2 = 2 * k * ((N : ℝ)⁻¹ * (N : ℝ) ^ (2 / 3 : ℝ)) := by
    rw [ct_rpow_sq _ hNpos, ← h23]; ring
  rw [hEq, ct_rpow_mul _ hNpos]
  have := mul_le_mul_of_nonneg_right hk (Real.rpow_nonneg hNpos.le (-(1 / 3 : ℝ)))
  linarith

/-- The exterior speed excess `C τ (N^{-2/3}/R² + 2k/N/Rh²) ≤ 1` eventually, with `τ ≤ c₀ E`, `E = ε/S_μ`. -/
theorem ct_speed_ev (c₀ B : ℝ) (hc₀ : 0 < c₀) (hB : 1 ≤ B) (C : ℝ) (hC : 0 < C)
    (τ R μ E : ℕ → ℝ) (k : ℕ → ℕ)
    (hτ : ∀ᶠ N in atTop, 0 ≤ τ N ∧ τ N ≤ c₀ * E N) (hR : ∀ᶠ N in atTop, 0 < R N)
    (hμ : ∀ᶠ N in atTop, 1 ≤ μ N) (hk : ∀ᶠ N in atTop, 2 * (k N : ℝ) ≤ 4 * B * μ N)
    (hN : ∀ᶠ N : ℕ in atTop, 1 ≤ N) (hE : ∀ᶠ N in atTop, 0 ≤ E N)
    (hexs : Tendsto (fun N : ℕ => E N * ((N : ℝ) ^ (-(2 / 3 : ℝ)) / R N ^ 2 + μ N * (N : ℝ) ^ (-(1 / 3 : ℝ))))
      atTop (𝓝 0)) :
    ∀ᶠ N : ℕ in atTop, C * (τ N * ((N : ℝ) ^ (-(2 / 3 : ℝ)) / R N ^ 2 +
      2 * (k N : ℝ) / N / ((N : ℝ) ^ (-(1 / 3 : ℝ))) ^ 2)) ≤ 1 := by
  have hlt : (0 : ℝ) < 1 / (C * (4 * B * c₀ + c₀)) := by positivity
  filter_upwards [hτ, hR, hμ, hk, hN, hE, hexs.eventually (gt_mem_nhds hlt)] with N hτN hRN hμN hkN hN1 hEN hX
  obtain ⟨h0, h1⟩ := hτN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hG := ct_Gbound N hN1 B (μ N) (k N) hkN
  have hQ : 0 ≤ (N : ℝ) ^ (-(2 / 3 : ℝ)) / R N ^ 2 := by
    have : (0 : ℝ) ≤ R N := hRN.le
    positivity
  have hG0 : 0 ≤ 2 * (k N : ℝ) / N / ((N : ℝ) ^ (-(1 / 3 : ℝ))) ^ 2 := by
    have : (0 : ℝ) ≤ 2 * (k N : ℝ) := by positivity
    positivity
  have hX' : E N * ((N : ℝ) ^ (-(2 / 3 : ℝ)) / R N ^ 2 + μ N * (N : ℝ) ^ (-(1 / 3 : ℝ))) <
      1 / (C * (4 * B * c₀ + c₀)) := hX
  have hsum : τ N * ((N : ℝ) ^ (-(2 / 3 : ℝ)) / R N ^ 2 + 2 * (k N : ℝ) / N / ((N : ℝ) ^ (-(1 / 3 : ℝ))) ^ 2) ≤
      c₀ * E N * ((N : ℝ) ^ (-(2 / 3 : ℝ)) / R N ^ 2 + 4 * B * μ N * (N : ℝ) ^ (-(1 / 3 : ℝ))) := by
    apply mul_le_mul h1 (by linarith [hG]) (by linarith) (by positivity)
  have hbd : E N * ((N : ℝ) ^ (-(2 / 3 : ℝ)) / R N ^ 2 + 4 * B * μ N * (N : ℝ) ^ (-(1 / 3 : ℝ))) ≤
      (4 * B) * (E N * ((N : ℝ) ^ (-(2 / 3 : ℝ)) / R N ^ 2 + μ N * (N : ℝ) ^ (-(1 / 3 : ℝ)))) := by
    have hEQ : 0 ≤ E N * ((N : ℝ) ^ (-(2 / 3 : ℝ)) / R N ^ 2) := mul_nonneg hEN hQ
    have hA : E N * ((N : ℝ) ^ (-(2 / 3 : ℝ)) / R N ^ 2) ≤
        4 * B * (E N * ((N : ℝ) ^ (-(2 / 3 : ℝ)) / R N ^ 2)) := by
      nlinarith [mul_nonneg (sub_nonneg.2 hB) hEQ]
    linarith
  have hcomb : c₀ * E N * ((N : ℝ) ^ (-(2 / 3 : ℝ)) / R N ^ 2 + 4 * B * μ N * (N : ℝ) ^ (-(1 / 3 : ℝ))) ≤
      (4 * B * c₀ + c₀) * (E N * ((N : ℝ) ^ (-(2 / 3 : ℝ)) / R N ^ 2 + μ N * (N : ℝ) ^ (-(1 / 3 : ℝ)))) := by
    have : c₀ * E N * ((N : ℝ) ^ (-(2 / 3 : ℝ)) / R N ^ 2 + 4 * B * μ N * (N : ℝ) ^ (-(1 / 3 : ℝ))) =
        c₀ * (E N * ((N : ℝ) ^ (-(2 / 3 : ℝ)) / R N ^ 2 + 4 * B * μ N * (N : ℝ) ^ (-(1 / 3 : ℝ)))) := by ring
    rw [this]
    have h2 : E N * ((N : ℝ) ^ (-(2 / 3 : ℝ)) / R N ^ 2 + 4 * B * μ N * (N : ℝ) ^ (-(1 / 3 : ℝ))) ≤
        (4 * B) * (E N * ((N : ℝ) ^ (-(2 / 3 : ℝ)) / R N ^ 2 + μ N * (N : ℝ) ^ (-(1 / 3 : ℝ)))) := hbd
    nlinarith [mul_le_mul_of_nonneg_left h2 hc₀.le]
  have hfinal : C * (τ N * ((N : ℝ) ^ (-(2 / 3 : ℝ)) / R N ^ 2 + 2 * (k N : ℝ) / N / ((N : ℝ) ^ (-(1 / 3 : ℝ))) ^ 2))
      ≤ C * ((4 * B * c₀ + c₀) * (E N * ((N : ℝ) ^ (-(2 / 3 : ℝ)) / R N ^ 2 + μ N * (N : ℝ) ^ (-(1 / 3 : ℝ))))) :=
    mul_le_mul_of_nonneg_left (hsum.trans hcomb) hC.le
  have hX2 : C * ((4 * B * c₀ + c₀) * (E N * ((N : ℝ) ^ (-(2 / 3 : ℝ)) / R N ^ 2 + μ N * (N : ℝ) ^ (-(1 / 3 : ℝ))))) < 1 := by
    have hpos : 0 < C * (4 * B * c₀ + c₀) := by positivity
    have := mul_lt_mul_of_pos_left hX' hpos
    rw [mul_one_div_cancel hpos.ne'] at this
    nlinarith
  linarith

/-- The exterior cost is `≤ η p` eventually (`p > 0`). -/
theorem ct_cost_ev (θ : ℕ) (η : ℝ) (hη : 0 < η) (p ε μ : ℕ → ℝ) (hp : ∀ N, 0 < p N)
    (hcost : Tendsto (fun N : ℕ => N * (ε N / Real.sqrt (μ N / (N * ε N))) * (Real.log N ^ 2) ^ (θ - 1) / p N)
      atTop (𝓝 0)) :
    ∀ᶠ N : ℕ in atTop, N * (ε N / Real.sqrt (μ N / (N * ε N))) * (Real.log N ^ 2) ^ (θ - 1) ≤ η * p N := by
  filter_upwards [hcost.eventually (gt_mem_nhds hη)] with N hN
  have hpN := hp N
  have h : N * (ε N / Real.sqrt (μ N / (N * ε N))) * (Real.log N ^ 2) ^ (θ - 1) / p N < η := hN
  rw [div_lt_iff₀ hpN] at h
  linarith

/-- `(2 + L²)^{θ-1} ≤ 3^{θ-1} (L²)^{θ-1}` when `L² ≥ 1`. -/
theorem ct_pow_log (θ : ℕ) (L2 : ℝ) (h1 : 1 ≤ L2) :
    (1 + (L2 + 1)) ^ (θ - 1) ≤ 3 ^ (θ - 1) * L2 ^ (θ - 1) := by
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by linarith)
  linarith

end ChaosF.BarrierProofs
