module
public import ChaosF.Section6.PredDefs
public import RepulsiveChaos.Restart.Pure.Canon

@[expose] public section
namespace ChaosF.Proofs
open ChaosF.S6
set_option backward.isDefEq.respectTransparency false

noncomputable def initialBadBudget (N : ℕ) : ℝ :=
  (N:ℝ)*scTau N*scRho N*(gz 16 N*scTau N^2*gg N^3) + likelihoodScale N*jStar N

theorem initial_bad_power (N : ℕ) (hN : 1 ≤ N) :
    initialBadBudget N ≤ 2*(N:ℝ)^(-0.15:ℝ) := by
  let x : ℝ := N
  have hx1 : 1 ≤ x := by dsimp [x]; exact_mod_cast hN
  have hx : 0 < x := by linarith
  have hc : charge N = x^(-1:ℝ) := by simp [charge,x,Real.rpow_neg_one]
  have hτ : scTau N = x^(-0.100194:ℝ) := by norm_num [scTau,powScale,eta,x]
  have hρ : scRho N = x^(-0.565751:ℝ) := by norm_num [scRho,powScale,eta,x]
  have hR : scRf N = x^(-0.501919:ℝ) := by norm_num [scRf,powScale,eta,x]
  have hp : likelihoodScale N = x^(0.100315:ℝ) := by norm_num [likelihoodScale,eta,x]
  have hg : gz 16 N = x^(0.00000032:ℝ) := by norm_num [gz,eta,x]
  have hgg : gg N = x^(-0.096356:ℝ) := by
    rw [gg,hc,hτ,hR,←Real.rpow_mul_natCast hx.le,←Real.rpow_add hx,←Real.rpow_sub hx]
    norm_num
  have hj : likelihoodScale N*jStar N = x^(-0.461598:ℝ) := by
    rw [jStar,hp,hc,hρ,hR,←Real.rpow_mul_natCast hx.le,←Real.rpow_add hx,←Real.rpow_sub hx,←Real.rpow_add hx]
    norm_num
  have hh : x*scTau N*scRho N*(gz 16 N*scTau N^2*gg N^3) = x^(-0.15540068:ℝ) := by
    rw [hτ,hρ,hg,hgg,←Real.rpow_mul_natCast hx.le,←Real.rpow_mul_natCast hx.le]
    nth_rw 1 [←Real.rpow_one x]
    rw [←Real.rpow_add hx,←Real.rpow_add hx,←Real.rpow_add hx,←Real.rpow_add hx,←Real.rpow_add hx]
    norm_num
  change x*scTau N*scRho N*(gz 16 N*scTau N^2*gg N^3) + likelihoodScale N*jStar N ≤ _
  rw [hh,hj]
  linarith [Real.rpow_le_rpow_of_exponent_le hx1 (show (-0.15540068:ℝ) ≤ -0.15 by norm_num),
    Real.rpow_le_rpow_of_exponent_le hx1 (show (-0.461598:ℝ) ≤ -0.15 by norm_num)]

theorem initial_cap_power (N : ℕ) (hN : 1 ≤ N) (β : ℝ) (hβ : BetaRange β) :
    likelihoodScale N*(charge N/coreRadius β N) ≤ (N:ℝ)^(-0.160685:ℝ) := by
  have hx1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hx : (0:ℝ) < N := by linarith
  have hc : charge N = (N:ℝ)^(-1:ℝ) := by simp [charge,Real.rpow_neg_one]
  have hp : likelihoodScale N = (N:ℝ)^(0.100315:ℝ) := by norm_num [likelihoodScale,eta]
  rw [hp,hc,coreRadius,←Real.rpow_sub hx,←Real.rpow_add hx]
  apply Real.rpow_le_rpow_of_exponent_le hx1
  have := hβ.2
  linarith

/-- The nonsigned discard cost and the cap times one likelihood scale
are much smaller than a fixed negative power of N, even with polylog losses. -/
theorem initial_small_budget (K : ℝ) (hK : 0 ≤ K) (m : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ β : ℝ, BetaRange β →
      K*logScale N^m*initialBadBudget N ≤ (N:ℝ)^(-0.1:ℝ) ∧
      K*logScale N^m*(likelihoodScale N*(charge N/coreRadius β N)) ≤ (N:ℝ)^(-0.1:ℝ) := by
  obtain ⟨N₀,h₀⟩ := RepulsiveChaos.polylog_le_rpow 0.05 (2*K) (by norm_num) m (by positivity)
  refine ⟨max 2 N₀,?_⟩
  intro N hN β hβ
  have hN1 : 1 ≤ N := by omega
  have hx1 : (1:ℝ) ≤ N := by exact_mod_cast hN1
  have hx : (0:ℝ) < N := by linarith
  have hlog : 0 ≤ logScale N := by unfold logScale RepulsiveChaos.logScale; exact Real.log_nonneg (by linarith)
  have hbound := h₀ N (by omega)
  have hKlog : 0 ≤ K*logScale N^m := by positivity
  constructor
  · calc
      _ ≤ K*logScale N^m*(2*(N:ℝ)^(-0.15:ℝ)) := mul_le_mul_of_nonneg_left (initial_bad_power N hN1) hKlog
      _ = (2*K*logScale N^m)*(N:ℝ)^(-0.15:ℝ) := by ring
      _ ≤ (N:ℝ)^(0.05:ℝ)*(N:ℝ)^(-0.15:ℝ) := mul_le_mul_of_nonneg_right hbound (by positivity)
      _ = _ := by rw [←Real.rpow_add hx]; norm_num
  · calc
      _ ≤ K*logScale N^m*(N:ℝ)^(-0.160685:ℝ) := mul_le_mul_of_nonneg_left (initial_cap_power N hN1 β hβ) hKlog
      _ ≤ (2*K*logScale N^m)*(N:ℝ)^(-0.160685:ℝ) := by gcongr; linarith
      _ ≤ (N:ℝ)^(0.05:ℝ)*(N:ℝ)^(-0.160685:ℝ) := mul_le_mul_of_nonneg_right hbound (by positivity)
      _ ≤ _ := by rw [←Real.rpow_add hx]; exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
end ChaosF.Proofs
