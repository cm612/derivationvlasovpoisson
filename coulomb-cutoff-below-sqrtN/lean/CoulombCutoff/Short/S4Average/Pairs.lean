module

public import CoulombCutoff.Short.S4Average.Defs
public import CoulombCutoff.Short.S4Average.Caps
public import CoulombCutoff.Short.S4Average.Rows
public import CoulombCutoff.Short.S3Product.Parameter
public import CoulombCutoff.Infra.Probability.GLZ
public import CoulombCutoff.Infra.Probability.Undecouple
public import CoulombCutoff.Infra.Probability.MomentTail
public import CoulombCutoff.Infra.Potential.Schur
public import CoulombCutoff.Infra.Potential.LocalIntegrability
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Sums over pairs: `eq:pairs`

Realises `eq:pairs` (rev4 (4.5), L560-574; node A.S4.6; R4.4.6, Q9): apply `eq:glz` (A.I6.5, the
undecoupled form `glz_undecoupled_moment` of the decoupled `glz_decoupled_moment`, A.I6.4) to
`N P^τ/τ`, `N B^τ`, `U^{K_ε-K^τ}` (squared row norms `≲ 1/τ`, suprema `≲ 1/(τε)`, operator norms
`≲ τ`, `≲ τ`, `O(1)` by Schur's test); since `pτ → ∞` and `p/(Nτε) → 0`, with parameter `A`,
`|∑_{i<j} P^τ_{ij}| + |∑_{i<j} B^τ_{ij}| = o(p)` and `N⁻¹ |∑_{i<j} U^{K_ε-K^τ}_{ij}| ≲ A p`.
Lean form: `pairwiseSum`; the sums are `μ_t^{⊗N}`-random for `t ∈ [0,T]`; `o(p)` is
`∀ δ > 0 ∃ N₀` (`N₀` depends on `A, δ`); `≲ A p` is an explicit constant `C₆` independent of `A`
("only the last operator bound contributes to the constant in `Ap`").  `U^{K_ε-K^τ}` is
`UQ μ_t ψ_t (K_ε - K^τ)`.
Differs from the paper: none; symmetry of the kernels (Q9) is a consequence of `Q` odd.  The
polylogarithmic factors of `eq:rows` are absorbed by explicit `N^{-γ}` decay (`arith_PB`).

Route: `glz_tail` (`eq:glz` + Markov with `q = 2Ap`), the norm conversion `glz_norms_of_bounds`
(Schur's test for `‖·‖_op`), kernel data from `rows_bound`, `caps_bound` (via `shell_decomp`) for
`P`, `B` (`pairs_data_PB`) and `U_facts` for `U`; the asymptotics are `arith_PB`, `arith_U`.

Main declaration: `pairs_bound`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Filter Topology
open scoped ENNReal NNReal


/-- polylog times negative power tends to zero. -/
theorem tendsto_log_rpow_mul_rpow_neg (κ γ : ℝ) (hγ : 0 < γ) :
    Tendsto (fun N : ℕ => Real.log N ^ κ * (N : ℝ) ^ (-γ)) atTop (nhds 0) := by
  have h1 : Tendsto (fun x : ℝ => Real.log x ^ κ / x ^ (γ / 2)) atTop (nhds 0) :=
    (isLittleO_log_rpow_rpow_atTop κ (half_pos hγ)).tendsto_div_nhds_zero
  have h2 : Tendsto (fun x : ℝ => x ^ (-(γ / 2))) atTop (nhds 0) :=
    tendsto_rpow_neg_atTop (half_pos hγ)
  have h3 := (h1.mul h2).comp tendsto_natCast_atTop_atTop
  rw [mul_zero] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hx : (0 : ℝ) < N := by exact_mod_cast hN
  simp only [Function.comp]
  rw [div_mul_eq_mul_div, div_eq_mul_inv, mul_assoc, ← Real.rpow_neg hx.le, ← Real.rpow_add hx]
  congr 2; ring

/-- eventual smallness of `c * L^κ * N^{-γ}`. -/
theorem eventually_small (c κ γ η : ℝ) (hγ : 0 < γ) (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → c * (Real.log N ^ κ * (N : ℝ) ^ (-γ)) ≤ η := by
  have h := (tendsto_log_rpow_mul_rpow_neg κ γ hγ).const_mul c
  rw [mul_zero] at h
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (h.eventually (Iic_mem_nhds hη))
  exact ⟨N₀, fun N hN => hN₀ N hN⟩

/-- Scale identities (for `x > 0`). -/
theorem pScale_eq (x : ℕ) : pScale x = (x : ℝ) ^ (7 / 50 : ℝ) := rfl

/-- Scale identity for the first term of `arith_PB`. -/
theorem term1_eq {x : ℝ} (hx : 0 < x) {A M K Cg δ : ℝ} (hA : 0 ≤ A) (hM : 0 ≤ M) (hK : 0 ≤ K) :
    Cg * (Real.sqrt (2 * A * x ^ (7 / 50 : ℝ)) * Real.sqrt (M * K / x ^ (-(2 / 15) : ℝ))) /
      (δ * x ^ (7 / 50 : ℝ) / 2) =
    (2 * Cg / δ * Real.sqrt (2 * A * M)) * (Real.sqrt K * x ^ (-(1 / 300) : ℝ)) := by
  have hp : 0 < x ^ (7 / 50 : ℝ) := Real.rpow_pos_of_pos hx _
  have hτ : 0 < x ^ (-(2 / 15) : ℝ) := Real.rpow_pos_of_pos hx _
  rw [← Real.sqrt_mul (by positivity)]
  have e1 : 2 * A * x ^ (7 / 50 : ℝ) * (M * K / x ^ (-(2 / 15) : ℝ)) =
      (2 * A * M * K) * x ^ (41 / 150 : ℝ) := by
    rw [mul_div_assoc', div_eq_iff hτ.ne']
    have : x ^ (41 / 150 : ℝ) * x ^ (-(2 / 15) : ℝ) = x ^ (7 / 50 : ℝ) := by
      rw [← Real.rpow_add hx]; norm_num
    calc 2 * A * x ^ (7 / 50 : ℝ) * (M * K) = 2 * A * (M * K) * x ^ (7 / 50 : ℝ) := by ring
      _ = 2 * A * (M * K) * (x ^ (41 / 150 : ℝ) * x ^ (-(2 / 15) : ℝ)) := by rw [this]
      _ = _ := by ring
  rw [e1, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
  have e2 : Real.sqrt (x ^ (41 / 150 : ℝ)) = x ^ (41 / 300 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx.le]; norm_num
  rw [e2]
  have e3 : x ^ (41 / 300 : ℝ) = x ^ (-(1 / 300) : ℝ) * x ^ (7 / 50 : ℝ) := by
    rw [← Real.rpow_add hx]; norm_num
  rw [e3]
  field_simp

/-- Scale identity for the second term of `arith_PB`. -/
theorem term2_eq {x : ℝ} (hx : 0 < x) {A M K Cg δ : ℝ} :
    Cg * ((2 * A * x ^ (7 / 50 : ℝ)) * (M * K * x ^ (-(2 / 15) : ℝ))) / (δ * x ^ (7 / 50 : ℝ) / 2) =
    (4 * Cg * A * M / δ) * (K * x ^ (-(2 / 15) : ℝ)) := by
  have hp : 0 < x ^ (7 / 50 : ℝ) := Real.rpow_pos_of_pos hx _
  by_cases hδ : δ = 0
  · simp [hδ]
  field_simp
  ring

/-- Scale identity for the third term of `arith_PB`. -/
theorem term3_eq {x : ℝ} (hx : 0 < x) {A M K Cg δ : ℝ} (hA : 0 ≤ A) (hM : 0 ≤ M) (hK : 0 ≤ K) :
    Cg * ((2 * A * x ^ (7 / 50 : ℝ)) ^ (3 / 2 : ℝ) / Real.sqrt x *
        Real.sqrt (M * K / x ^ (-(2 / 15) : ℝ))) / (δ * x ^ (7 / 50 : ℝ) / 2) =
    (2 * Cg / δ * (2 * A) ^ (3 / 2 : ℝ) * Real.sqrt M) * (Real.sqrt K * x ^ (-(109 / 300) : ℝ)) := by
  have hp : 0 < x ^ (7 / 50 : ℝ) := Real.rpow_pos_of_pos hx _
  have hτ : 0 < x ^ (-(2 / 15) : ℝ) := Real.rpow_pos_of_pos hx _
  rw [Real.mul_rpow (by positivity) hp.le, ← Real.rpow_mul hx.le, Real.sqrt_eq_rpow x,
    Real.sqrt_div (by positivity), Real.sqrt_mul hM, Real.sqrt_eq_rpow (x ^ (-(2 / 15) : ℝ)),
    ← Real.rpow_mul hx.le]
  have e1 : x ^ ((7 / 50 : ℝ) * (3 / 2)) = x ^ (-(109 / 300) : ℝ) * x ^ (1 / 2 : ℝ) *
      x ^ (-(2 / 15) * (1 / 2) : ℝ) * x ^ (7 / 50 : ℝ) := by
    rw [← Real.rpow_add hx, ← Real.rpow_add hx, ← Real.rpow_add hx]; norm_num
  by_cases hδ : δ = 0
  · simp [hδ]
  rw [e1]
  have h1 : 0 < x ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hx _
  have h2 : 0 < x ^ (-(2 / 15) * (1 / 2) : ℝ) := Real.rpow_pos_of_pos hx _
  field_simp

/-- Scale identity for the fourth term of `arith_PB`. -/
theorem term4_eq {x : ℝ} (hx : 0 < x) {A C' Cg δ : ℝ} :
    Cg * ((2 * A * x ^ (7 / 50 : ℝ)) ^ 2 / x *
        (C' / (x ^ (-(2 / 15) : ℝ) * x ^ (-(51 / 100) : ℝ)))) / (δ * x ^ (7 / 50 : ℝ) / 2) =
    (8 * Cg * A ^ 2 * C' / δ) * x ^ (-(13 / 60) : ℝ) := by
  have hp : 0 < x ^ (7 / 50 : ℝ) := Real.rpow_pos_of_pos hx _
  have hτ : 0 < x ^ (-(2 / 15) : ℝ) := Real.rpow_pos_of_pos hx _
  have hε : 0 < x ^ (-(51 / 100) : ℝ) := Real.rpow_pos_of_pos hx _
  have e1 : x ^ (7 / 50 : ℝ) = x ^ (-(13 / 60) : ℝ) * x * x ^ (-(2 / 15) : ℝ) *
      x ^ (-(51 / 100) : ℝ) := by
    have : x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
    conv_lhs => rw [show (7 / 50 : ℝ) = -(13 / 60) + 1 + -(2 / 15) + -(51 / 100) by norm_num]
    rw [Real.rpow_add hx, Real.rpow_add hx, Real.rpow_add hx, Real.rpow_one]
  have hy : x ^ (-(13 / 60) : ℝ) = x ^ (7 / 50 : ℝ) / (x * x ^ (-(2 / 15) : ℝ) * x ^ (-(51 / 100) : ℝ)) := by
    rw [eq_div_iff (by positivity)]
    calc x ^ (-(13 / 60) : ℝ) * (x * x ^ (-(2 / 15) : ℝ) * x ^ (-(51 / 100) : ℝ))
        = x ^ (-(13 / 60) : ℝ) * x * x ^ (-(2 / 15) : ℝ) * x ^ (-(51 / 100) : ℝ) := by ring
      _ = _ := e1.symm
  by_cases hδ : δ = 0
  · simp [hδ]
  rw [hy]
  field_simp
  ring

/-- Eventual smallness of `c √(L^κ) N^{-γ}`. -/
theorem ev_sqrt (c κ γ η : ℝ) (hγ : 0 < γ) (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → c * (Real.sqrt (Real.log N ^ κ) * (N : ℝ) ^ (-γ)) ≤ η := by
  obtain ⟨N₀, h⟩ := eventually_small c (κ / 2) γ η hγ hη
  refine ⟨max N₀ 2, fun N hN => ?_⟩
  have hN2 : 2 ≤ N := (le_max_right _ _).trans hN
  have hlog : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have : Real.sqrt (Real.log N ^ κ) = Real.log N ^ (κ / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hlog]; congr 1; ring
  rw [this]
  exact h N ((le_max_left _ _).trans hN)

/-- Asymptotics for `N P^τ/τ`, `N B^τ`: with `q = 2Ap`, `E/(δp/2) ≤ e^{-1}` eventually (`pτ → ∞`, `p/(Nτε) → 0`, polylog factors absorbed). -/
theorem arith_PB (Cg M κ C' δ A : ℝ) (hCg : 0 < Cg) (hM : 0 ≤ M) (hC' : 0 ≤ C') (hδ : 0 < δ)
    (hA : 1 ≤ A) : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    Cg * (Real.sqrt (2 * A * pScale N) * Real.sqrt (M * Real.log N ^ κ / tauScale N) +
      (2 * A * pScale N) * (M * Real.log N ^ κ * tauScale N) +
      (2 * A * pScale N) ^ (3 / 2 : ℝ) / Real.sqrt N * Real.sqrt (M * Real.log N ^ κ / tauScale N) +
      (2 * A * pScale N) ^ 2 / N * (C' / (tauScale N * shortCutoff N))) / (δ * pScale N / 2) ≤
      Real.exp (-1) := by
  have hA0 : 0 ≤ A := by linarith
  have hη : 0 < Real.exp (-1) / 4 := by positivity
  obtain ⟨n1, h1⟩ := ev_sqrt (2 * Cg / δ * Real.sqrt (2 * A * M)) κ (1 / 300) _ (by norm_num) hη
  obtain ⟨n2, h2⟩ := eventually_small (4 * Cg * A * M / δ) κ (2 / 15) _ (by norm_num) hη
  obtain ⟨n3, h3⟩ := ev_sqrt (2 * Cg / δ * (2 * A) ^ (3 / 2 : ℝ) * Real.sqrt M) κ (109 / 300) _
    (by norm_num) hη
  obtain ⟨n4, h4⟩ := eventually_small (8 * Cg * A ^ 2 * C' / δ) 0 (13 / 60) _ (by norm_num) hη
  refine ⟨max 3 (max n1 (max n2 (max n3 n4))), fun N hN => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨hN3, hn1, hn2, hn3, hn4⟩ := hN
  have hx : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hlog : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hK : 0 ≤ Real.log N ^ κ := Real.rpow_nonneg hlog _
  have t1 := term1_eq hx (Cg := Cg) (δ := δ) hA0 hM hK
  have t2 := term2_eq hx (A := A) (M := M) (K := Real.log N ^ κ) (Cg := Cg) (δ := δ)
  have t3 := term3_eq hx (Cg := Cg) (δ := δ) hA0 hM hK
  have t4 := term4_eq hx (A := A) (C' := C') (Cg := Cg) (δ := δ)
  have e : Cg * (Real.sqrt (2 * A * pScale N) * Real.sqrt (M * Real.log N ^ κ / tauScale N) +
      (2 * A * pScale N) * (M * Real.log N ^ κ * tauScale N) +
      (2 * A * pScale N) ^ (3 / 2 : ℝ) / Real.sqrt N * Real.sqrt (M * Real.log N ^ κ / tauScale N) +
      (2 * A * pScale N) ^ 2 / N * (C' / (tauScale N * shortCutoff N))) / (δ * pScale N / 2) =
      Cg * (Real.sqrt (2 * A * pScale N) * Real.sqrt (M * Real.log N ^ κ / tauScale N)) /
        (δ * pScale N / 2) +
      Cg * ((2 * A * pScale N) * (M * Real.log N ^ κ * tauScale N)) / (δ * pScale N / 2) +
      Cg * ((2 * A * pScale N) ^ (3 / 2 : ℝ) / Real.sqrt N *
        Real.sqrt (M * Real.log N ^ κ / tauScale N)) / (δ * pScale N / 2) +
      Cg * ((2 * A * pScale N) ^ 2 / N * (C' / (tauScale N * shortCutoff N))) /
        (δ * pScale N / 2) := by ring
  rw [e]
  simp only [pScale, tauScale, shortCutoff] at *
  rw [t1, t2, t3, t4]
  have := h1 N hn1
  have := h2 N hn2
  have := h3 N hn3
  have := h4 N hn4
  simp only [Real.rpow_zero, one_mul] at *
  linarith

/-- Scale identity for the first term of `arith_U`. -/
theorem term1U_eq {x : ℝ} (hx : 0 < x) {A CU Cg C6 : ℝ} (hA : 0 < A) (hCU : 0 ≤ CU) (hC6 : C6 ≠ 0) :
    Cg * (Real.sqrt (2 * A * x ^ (7 / 50 : ℝ)) * Real.sqrt (CU / x ^ (-(2 / 15) : ℝ))) /
      (C6 * A * x ^ (7 / 50 : ℝ)) =
    (Cg * Real.sqrt (2 * A * CU) / (C6 * A)) * x ^ (-(1 / 300) : ℝ) := by
  have hp : 0 < x ^ (7 / 50 : ℝ) := Real.rpow_pos_of_pos hx _
  have hτ : 0 < x ^ (-(2 / 15) : ℝ) := Real.rpow_pos_of_pos hx _
  rw [← Real.sqrt_mul (by positivity)]
  have e1 : 2 * A * x ^ (7 / 50 : ℝ) * (CU / x ^ (-(2 / 15) : ℝ)) =
      (2 * A * CU) * x ^ (41 / 150 : ℝ) := by
    rw [mul_div_assoc', div_eq_iff hτ.ne']
    have : x ^ (41 / 150 : ℝ) * x ^ (-(2 / 15) : ℝ) = x ^ (7 / 50 : ℝ) := by
      rw [← Real.rpow_add hx]; norm_num
    calc 2 * A * x ^ (7 / 50 : ℝ) * CU = 2 * A * CU * x ^ (7 / 50 : ℝ) := by ring
      _ = 2 * A * CU * (x ^ (41 / 150 : ℝ) * x ^ (-(2 / 15) : ℝ)) := by rw [this]
      _ = _ := by ring
  rw [e1, Real.sqrt_mul (by positivity)]
  have e2 : Real.sqrt (x ^ (41 / 150 : ℝ)) = x ^ (41 / 300 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx.le]; norm_num
  rw [e2]
  have e3 : x ^ (41 / 300 : ℝ) = x ^ (-(1 / 300) : ℝ) * x ^ (7 / 50 : ℝ) := by
    rw [← Real.rpow_add hx]; norm_num
  rw [e3]
  field_simp

/-- Scale identity for the third term of `arith_U`. -/
theorem term3U_eq {x : ℝ} (hx : 0 < x) {A CU Cg C6 : ℝ} (hA : 0 < A) (hCU : 0 ≤ CU) (hC6 : C6 ≠ 0) :
    Cg * ((2 * A * x ^ (7 / 50 : ℝ)) ^ (3 / 2 : ℝ) / Real.sqrt x *
        Real.sqrt (CU / x ^ (-(2 / 15) : ℝ))) / (C6 * A * x ^ (7 / 50 : ℝ)) =
    (Cg * (2 * A) ^ (3 / 2 : ℝ) * Real.sqrt CU / (C6 * A)) * x ^ (-(109 / 300) : ℝ) := by
  have hp : 0 < x ^ (7 / 50 : ℝ) := Real.rpow_pos_of_pos hx _
  have hτ : 0 < x ^ (-(2 / 15) : ℝ) := Real.rpow_pos_of_pos hx _
  rw [Real.mul_rpow (by positivity) hp.le, ← Real.rpow_mul hx.le, Real.sqrt_eq_rpow x,
    Real.sqrt_div hCU, Real.sqrt_eq_rpow (x ^ (-(2 / 15) : ℝ)), ← Real.rpow_mul hx.le]
  have e1 : x ^ ((7 / 50 : ℝ) * (3 / 2)) = x ^ (-(109 / 300) : ℝ) * x ^ (1 / 2 : ℝ) *
      x ^ (-(2 / 15) * (1 / 2) : ℝ) * x ^ (7 / 50 : ℝ) := by
    rw [← Real.rpow_add hx, ← Real.rpow_add hx, ← Real.rpow_add hx]; norm_num
  rw [e1]
  have h1 : 0 < x ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hx _
  have h2 : 0 < x ^ (-(2 / 15) * (1 / 2) : ℝ) := Real.rpow_pos_of_pos hx _
  field_simp

/-- Scale identity for the fourth term of `arith_U`. -/
theorem term4U_eq {x : ℝ} (hx : 0 < x) {A CU Cg C6 : ℝ} (hA : 0 < A) (hC6 : C6 ≠ 0) :
    Cg * ((2 * A * x ^ (7 / 50 : ℝ)) ^ 2 / x * (CU / (x ^ (-(2 / 15) : ℝ)) ^ 2)) /
      (C6 * A * x ^ (7 / 50 : ℝ)) =
    (4 * Cg * A * CU / C6) * x ^ (-(89 / 150) : ℝ) := by
  have hp : 0 < x ^ (7 / 50 : ℝ) := Real.rpow_pos_of_pos hx _
  have hτ : 0 < x ^ (-(2 / 15) : ℝ) := Real.rpow_pos_of_pos hx _
  have e1 : x ^ (7 / 50 : ℝ) = x ^ (-(89 / 150) : ℝ) * x * (x ^ (-(2 / 15) : ℝ)) ^ 2 := by
    have : (x ^ (-(2 / 15) : ℝ)) ^ 2 = x ^ (-(4 / 15) : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; norm_num
    rw [this]
    conv_lhs => rw [show (7 / 50 : ℝ) = -(89 / 150) + 1 + -(4 / 15) by norm_num]
    rw [Real.rpow_add hx, Real.rpow_add hx, Real.rpow_one]
  have hy : x ^ (-(89 / 150) : ℝ) = x ^ (7 / 50 : ℝ) / (x * (x ^ (-(2 / 15) : ℝ)) ^ 2) := by
    rw [eq_div_iff (by positivity)]
    calc x ^ (-(89 / 150) : ℝ) * (x * (x ^ (-(2 / 15) : ℝ)) ^ 2)
        = x ^ (-(89 / 150) : ℝ) * x * (x ^ (-(2 / 15) : ℝ)) ^ 2 := by ring
      _ = _ := e1.symm
  rw [hy]
  field_simp
  ring

/-- Asymptotics for `U^{K_ε-K^τ}`: with `q = 2Ap` and `C₆ = 8 e C_g C_U`, `E/(C₆ A p) ≤ e^{-1}` eventually (only the operator-norm term does not decay). -/
theorem arith_U (Cg CU A : ℝ) (hCg : 0 < Cg) (hCU : 0 < CU) (hA : 1 ≤ A) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    Cg * (Real.sqrt (2 * A * pScale N) * Real.sqrt (CU / tauScale N) +
      (2 * A * pScale N) * CU +
      (2 * A * pScale N) ^ (3 / 2 : ℝ) / Real.sqrt N * Real.sqrt (CU / tauScale N) +
      (2 * A * pScale N) ^ 2 / N * (CU / tauScale N ^ 2)) /
      ((8 * Real.exp 1 * Cg * CU) * A * pScale N) ≤ Real.exp (-1) := by
  have hA0 : 0 < A := by linarith
  have hC6 : 0 < 8 * Real.exp 1 * Cg * CU := by positivity
  set C6 := 8 * Real.exp 1 * Cg * CU with hC6def
  have hη : 0 < Real.exp (-1) / 4 := by positivity
  obtain ⟨n1, h1⟩ := eventually_small (Cg * Real.sqrt (2 * A * CU) / (C6 * A)) 0 (1 / 300) _
    (by norm_num) hη
  obtain ⟨n3, h3⟩ := eventually_small (Cg * (2 * A) ^ (3 / 2 : ℝ) * Real.sqrt CU / (C6 * A)) 0
    (109 / 300) _ (by norm_num) hη
  obtain ⟨n4, h4⟩ := eventually_small (4 * Cg * A * CU / C6) 0 (89 / 150) _ (by norm_num) hη
  refine ⟨max 3 (max n1 (max n3 n4)), fun N hN => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨hN3, hn1, hn3, hn4⟩ := hN
  have hx : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have t1 := term1U_eq hx (Cg := Cg) (C6 := C6) hA0 hCU.le hC6.ne'
  have t3 := term3U_eq hx (Cg := Cg) (C6 := C6) hA0 hCU.le hC6.ne'
  have t4 := term4U_eq hx (Cg := Cg) (CU := CU) (C6 := C6) hA0 hC6.ne'
  have hp : 0 < pScale N := Real.rpow_pos_of_pos hx _
  have t2 : Cg * ((2 * A * pScale N) * CU) / (C6 * A * pScale N) = Real.exp (-1) / 4 := by
    rw [hC6def, Real.exp_neg]
    field_simp
    ring
  have e : Cg * (Real.sqrt (2 * A * pScale N) * Real.sqrt (CU / tauScale N) +
      (2 * A * pScale N) * CU +
      (2 * A * pScale N) ^ (3 / 2 : ℝ) / Real.sqrt N * Real.sqrt (CU / tauScale N) +
      (2 * A * pScale N) ^ 2 / N * (CU / tauScale N ^ 2)) / (C6 * A * pScale N) =
      Cg * (Real.sqrt (2 * A * pScale N) * Real.sqrt (CU / tauScale N)) / (C6 * A * pScale N) +
      Cg * ((2 * A * pScale N) * CU) / (C6 * A * pScale N) +
      Cg * ((2 * A * pScale N) ^ (3 / 2 : ℝ) / Real.sqrt N * Real.sqrt (CU / tauScale N)) /
        (C6 * A * pScale N) +
      Cg * ((2 * A * pScale N) ^ 2 / N * (CU / tauScale N ^ 2)) / (C6 * A * pScale N) := by ring
  rw [e, t2]
  simp only [pScale, tauScale] at *
  rw [t1, t3, t4]
  have := h1 N hn1
  have := h3 N hn3
  have := h4 N hn4
  simp only [Real.rpow_zero, one_mul] at *
  linarith


/-- `L²` norm bound from a bound on `∫ f²` (finite measure, bounded measurable `f`). -/
theorem eLpNorm_two_le_of_integral_sq_le {β : Type*} [MeasurableSpace β] {ν : Measure β}
    [IsFiniteMeasure ν] {f : β → ℝ} (hf : AEStronglyMeasurable f ν) {B R : ℝ}
    (hB : ∀ x, |f x| ≤ B) (hR : ∫ x, f x ^ 2 ∂ν ≤ R) :
    eLpNorm f 2 ν ≤ ENNReal.ofReal (Real.sqrt R) := by
  have hmem : MemLp f 2 ν := MemLp.of_bound hf B (Filter.Eventually.of_forall fun x => by
    simpa using hB x)
  rw [hmem.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  have : (∫ x, ‖f x‖ ^ (ENNReal.toReal 2) ∂ν) = ∫ x, f x ^ 2 ∂ν := by
    simp only [ENNReal.toReal_ofNat]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp [sq_abs]
  rw [this]
  have h2 : ((2 : ENNReal).toReal)⁻¹ = (1 / 2 : ℝ) := by simp
  rw [h2, ← Real.sqrt_eq_rpow]
  exact Real.sqrt_le_sqrt hR

/-- Conversion of kernel bounds to the four norms of `eq:glz`. -/
theorem glz_norms_of_bounds (μ : Measure Phase) [IsProbabilityMeasure μ] (H : Phase → Phase → ℝ)
    (hm : Measurable (Function.uncurry H)) {A R S : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ z, ∫ z', |H z z'| ∂μ ≤ A) (hA' : ∀ z', ∫ z, |H z z'| ∂μ ≤ A)
    (hR : ∀ z, ∫ z', H z z' ^ 2 ∂μ ≤ R) (hS : ∀ z z', |H z z'| ≤ S) :
    HNorm2 μ H ≤ ENNReal.ofReal (Real.sqrt R) ∧ opNormL2 μ H ≤ ENNReal.ofReal A ∧
      rowNorm μ H ≤ ENNReal.ofReal (Real.sqrt R) ∧ supNorm H ≤ ENNReal.ofReal S := by
  have hS0 : 0 ≤ S := (abs_nonneg _).trans (hS 0 0)
  have hrow_meas : ∀ z, Measurable (fun z' => H z z') := fun z =>
    hm.comp (measurable_const.prodMk measurable_id)
  have hcol_meas : ∀ z', Measurable (fun z => H z z') := fun z' =>
    hm.comp (measurable_id.prodMk measurable_const)
  have hAi : ∀ z, Integrable (H z) μ := fun z =>
    Integrable.of_bound (hrow_meas z).aestronglyMeasurable S
      (Filter.Eventually.of_forall fun x => by simpa using hS z x)
  have hBi : ∀ z', Integrable (fun z => H z z') μ := fun z' =>
    Integrable.of_bound (hcol_meas z').aestronglyMeasurable S
      (Filter.Eventually.of_forall fun x => by simpa using hS x z')
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- HNorm2
    unfold HNorm2
    have hmeas2 : Measurable (fun p : Phase × Phase => H p.1 p.2) := hm
    refine eLpNorm_two_le_of_integral_sq_le hmeas2.aestronglyMeasurable (B := S)
      (fun x => hS x.1 x.2) ?_
    have hint : Integrable (fun p : Phase × Phase => H p.1 p.2 ^ 2) (μ.prod μ) :=
      Integrable.of_bound (hmeas2.pow_const 2).aestronglyMeasurable (S ^ 2)
        (Filter.Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (hS x.1 x.2) 2)
    rw [integral_prod _ hint]
    calc ∫ z, ∫ z', H z z' ^ 2 ∂μ ∂μ ≤ ∫ _z, R ∂μ :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun z =>
            integral_nonneg fun _ => sq_nonneg _) (integrable_const R)
            (Filter.Eventually.of_forall hR)
      _ = R := by simp
  · -- operator norm via the Schur test (black box)
    unfold opNormL2
    refine iSup₂_le fun g hg => iSup_le fun hg1 => ?_
    have h := eLpNorm_integral_operator_le_of_schur (μ := μ) hm hAi hBi hA hA' hg
    refine h.trans ?_
    have : Real.sqrt (A * A) = A := Real.sqrt_mul_self hA0
    rw [this]
    calc ENNReal.ofReal A * eLpNorm g 2 μ ≤ ENNReal.ofReal A * 1 := by gcongr
      _ = _ := mul_one _
  · -- row norm
    unfold rowNorm
    refine iSup_le fun z => ?_
    refine eLpNorm_two_le_of_integral_sq_le (hrow_meas z).aestronglyMeasurable (B := S)
      (fun x => hS z x) (hR z)
  · unfold supNorm
    refine iSup₂_le fun z z' => ?_
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (by simpa using hS z z')

/-- Tail bound for the undecoupled U-statistic: `eq:glz` (`glz_undecoupled_moment`, A.I6.5) and
Markov's inequality for the `q`-th moment (`measure_ge_le_eLpNorm_div`, A.I6.3). -/
theorem glz_tail : ∃ Cg : ℝ, 0 < Cg ∧ ∀ (μ : Measure Phase) [IsProbabilityMeasure μ]
    (H : Phase → Phase → ℝ) (_ : Measurable (Function.uncurry H)) (_ : ∀ z z', H z z' = H z' z)
    (_ : ∀ z, ∫ z', H z z' ∂μ = 0) {a b c d : ℝ} (_ : 0 ≤ a) (_ : 0 ≤ b) (_ : 0 ≤ c) (_ : 0 ≤ d)
    (_ : HNorm2 μ H ≤ ENNReal.ofReal a) (_ : opNormL2 μ H ≤ ENNReal.ofReal b)
    (_ : rowNorm μ H ≤ ENNReal.ofReal c) (_ : supNorm H ≤ ENNReal.ofReal d)
    (N : ℕ) (_ : 1 ≤ N) (q : ℝ) (_ : 2 ≤ q) (u : ℝ) (_ : 0 < u),
    Measure.pi (fun _ : Fin N => μ)
        {Z | u ≤ |(N : ℝ)⁻¹ * ∑ i, ∑ j ∈ Finset.Ioi i, H (Z i) (Z j)|} ≤
      ENNReal.ofReal ((Cg * (Real.sqrt q * a + q * b + q ^ (3 / 2 : ℝ) / Real.sqrt N * c +
        q ^ 2 / N * d) / u) ^ q) := by
  obtain ⟨C, hC, hG⟩ := glz_undecoupled_moment.{0}
  refine ⟨C, hC, ?_⟩
  intro μ _ H hm hs hc a b c d ha hb hc0 hd h2 hop hrow hsup N hN q hq u hu
  have hq0 : 0 < q := by linarith
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  set P := Measure.pi (fun _ : Fin N => μ) with hP
  set X : (Fin N → Phase) → ℝ := fun Z => (N : ℝ)⁻¹ * ∑ i, ∑ j ∈ Finset.Ioi i, H (Z i) (Z j)
    with hX
  have hXm : Measurable X := by
    refine Measurable.const_mul ?_ _
    refine Finset.measurable_sum _ fun i _ => ?_
    refine Finset.measurable_sum _ fun j _ => ?_
    have := hm.comp ((measurable_pi_apply (δ := Fin N) (X := fun _ => Phase) i).prodMk
      (measurable_pi_apply (δ := Fin N) (X := fun _ => Phase) j))
    exact this
  have h1 := hG Phase μ N hN q hq H hm hs hc
  set E := C * (Real.sqrt q * a + q * b + q ^ (3 / 2 : ℝ) / Real.sqrt N * c + q ^ 2 / N * d)
    with hE
  have hnorm : eLpNorm X (ENNReal.ofReal q) P ≤ ENNReal.ofReal E := by
    refine h1.trans ?_
    have hsq : 0 ≤ Real.sqrt q := Real.sqrt_nonneg _
    have h3 : 0 ≤ q ^ (3 / 2 : ℝ) / Real.sqrt N := by positivity
    have h4 : 0 ≤ q ^ 2 / N := by positivity
    have e : ENNReal.ofReal E = ENNReal.ofReal C *
        (ENNReal.ofReal (Real.sqrt q) * ENNReal.ofReal a + ENNReal.ofReal q * ENNReal.ofReal b +
          ENNReal.ofReal (q ^ (3 / 2 : ℝ) / Real.sqrt N) * ENNReal.ofReal c +
          ENNReal.ofReal (q ^ 2 / N) * ENNReal.ofReal d) := by
      rw [hE, ENNReal.ofReal_mul hC.le, ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hsq,
        ENNReal.ofReal_mul hq0.le, ENNReal.ofReal_mul h3, ENNReal.ofReal_mul h4]
    rw [e]
    gcongr
  have hmark := measure_ge_le_eLpNorm_div P X hXm.aestronglyMeasurable q.toNNReal u.toNNReal
    (by simpa using hq0) (by simpa using hu)
  have hsub : {Z | u ≤ |X Z|} ⊆ {ω | (u.toNNReal : ℝ≥0∞) ≤ ‖X ω‖ₑ} := by
    intro Z hZ
    simp only [Set.mem_ofPred_eq] at hZ ⊢
    rw [Real.eNorm_eq_ofReal_abs]
    have : (u.toNNReal : ℝ≥0∞) = ENNReal.ofReal u := rfl
    rw [this]
    exact ENNReal.ofReal_le_ofReal hZ
  refine (measure_mono hsub).trans (hmark.trans ?_)
  have hqe : ((q.toNNReal : ℝ≥0) : ENNReal) = ENNReal.ofReal q := rfl
  have hue : ((u.toNNReal : ℝ≥0) : ENNReal) = ENNReal.ofReal u := rfl
  rw [hqe, hue]
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  calc (eLpNorm X (ENNReal.ofReal q) P / ENNReal.ofReal u) ^ (q.toNNReal : ℝ) ≤
      (ENNReal.ofReal E / ENNReal.ofReal u) ^ (q.toNNReal : ℝ) := by gcongr
    _ = ENNReal.ofReal ((E / u) ^ q) := by
        rw [← ENNReal.ofReal_div_of_pos hu, Real.coe_toNNReal _ hq0.le,
          ENNReal.ofReal_rpow_of_nonneg (by positivity) hq0.le]


/-- `∑_k 1/r_k ≤ 2/ε` (geometric series). -/
theorem shellScale_inv_sum_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ k ∈ Finset.range (shellCount N + 1), (shellScale N k)⁻¹ ≤ 2 / shortCutoff N := by
  have hε := shortCutoff_pos hN
  have e : ∑ k ∈ Finset.range (shellCount N + 1), (shellScale N k)⁻¹ =
      (shortCutoff N)⁻¹ * ∑ k ∈ Finset.range (shellCount N + 1), (1 / 2 : ℝ) ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold shellScale
    rw [one_div, inv_pow, mul_inv, mul_comm]
  rw [e]
  calc (shortCutoff N)⁻¹ * ∑ k ∈ Finset.range (shellCount N + 1), (1 / 2 : ℝ) ^ k ≤
      (shortCutoff N)⁻¹ * 2 := mul_le_mul_of_nonneg_left (sum_geometric_two_le _)
        (inv_nonneg.2 hε.le)
    _ = 2 / shortCutoff N := by ring

/-- Sup bound for `P^τ`, `B^τ`: `N(|P^τ| + τ|B^τ|) ≲ 1/ε` (from `shell_decomp`, `caps_bound`). -/
theorem primPB_sup :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∃ C' : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ →
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ z z' : Phase,
      (N : ℝ) * (|c.primP N (tauScale N) t z z'| + tauScale N * |c.primB N (tauScale N) t z z'|) ≤
        C' / shortCutoff N := by
  intro χ hχ ω hω T hT c' hc' C Ψ
  obtain ⟨C₄, N₄, h4⟩ := caps_bound χ hχ ω hω T hT c' hc' C Ψ
  obtain ⟨N₅, h5⟩ := shell_decomp χ hχ ω hω T hT c' hc' C Ψ
  refine ⟨10 * |C₄|, max 1 (max N₄ N₅), ?_⟩
  intro N hN c hc t ht z z'
  simp only [max_le_iff] at hN
  obtain ⟨hN1, hN4, hN5⟩ := hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hε := shortCutoff_pos hN1
  have hτ := tauScale_pos hN1
  have hτ1 := tauScale_le_one hN1
  have hε1 := shortCutoff_le_one hN1
  have hl : tauScale N = mScale N ∨ tauScale N = tauScale N := Or.inr rfl
  have hd := (h5 N hN5 c hc t ht (tauScale N) hl z z').1
  have hcaps := h4 N hN4 c hc t ht (tauScale N) hl
  set M := |C₄| with hM
  have hM0 : 0 ≤ M := abs_nonneg _
  have hterm : ∀ k ∈ Finset.range (shellCount N + 1),
      rowA c N k (tauScale N) t z z' + rowB c N k (tauScale N) t z z' ≤
        M * (shellScale N k)⁻¹ / N + M * tauScale N * shellScale N k / N := by
    intro k hk
    have hk' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have hr := shellScale_pos hN1 k
    obtain ⟨g1, -, -, g4, -⟩ := hcaps k hk' z z'
    have hu := one_le_angleBr (z.2 - z'.2)
    have a1 : rowA c N k (tauScale N) t z z' ≤ M * (shellScale N k)⁻¹ / N := by
      refine g1.trans ?_
      calc C₄ / (N * shellScale N k * angleBr (z.2 - z'.2))
          ≤ |C₄| / (N * shellScale N k * angleBr (z.2 - z'.2)) :=
            div_le_div_of_nonneg_right (le_abs_self _) (by positivity)
        _ ≤ |C₄| / (N * shellScale N k) :=
            div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by nlinarith [mul_pos hNpos hr])
        _ = _ := by rw [hM]; field_simp
    have a2 : rowB c N k (tauScale N) t z z' ≤ M * tauScale N * shellScale N k / N := by
      refine g4.trans ?_
      have : 0 ≤ tauScale N * shellScale N k / N := by positivity
      calc C₄ * tauScale N * shellScale N k / N = C₄ * (tauScale N * shellScale N k / N) := by ring
        _ ≤ |C₄| * (tauScale N * shellScale N k / N) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) this
        _ = _ := by ring
    linarith
  have hsum := hd.trans (Finset.sum_le_sum hterm)
  rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, ← Finset.mul_sum,
    ← Finset.mul_sum] at hsum
  have hi := shellScale_inv_sum_le hN1
  have hr8 := shellScale_sum_le hN1
  have h1 : M * ∑ k ∈ Finset.range (shellCount N + 1), (shellScale N k)⁻¹ ≤ M * (2 / shortCutoff N) :=
    mul_le_mul_of_nonneg_left hi hM0
  have h2 : M * tauScale N * ∑ k ∈ Finset.range (shellCount N + 1), shellScale N k ≤
      M * tauScale N * (8 * tauScale N) := mul_le_mul_of_nonneg_left hr8 (by positivity)
  have h3 : M * tauScale N * (8 * tauScale N) ≤ 8 * M / shortCutoff N := by
    rw [le_div_iff₀ hε]
    have : tauScale N * tauScale N * shortCutoff N ≤ 1 := by
      have := mul_le_one₀ (mul_le_one₀ hτ1 hτ.le hτ1) hε.le hε1
      exact this
    nlinarith [mul_nonneg hM0 (le_of_lt hτ)]
  have hNe : (N : ℝ) ≠ 0 := hNpos.ne'
  have step := mul_le_mul_of_nonneg_left hsum hNpos.le
  have e : (N : ℝ) * ((M * ∑ k ∈ Finset.range (shellCount N + 1), (shellScale N k)⁻¹) / N +
      (M * tauScale N * ∑ k ∈ Finset.range (shellCount N + 1), shellScale N k) / N) =
      M * ∑ k ∈ Finset.range (shellCount N + 1), (shellScale N k)⁻¹ +
      M * tauScale N * ∑ k ∈ Finset.range (shellCount N + 1), shellScale N k := by
    field_simp
  rw [e] at step
  have h4' : M * (2 / shortCutoff N) + 8 * M / shortCutoff N = 10 * M / shortCutoff N := by ring
  linarith


/-- Kernel data for `eq:glz`: structural properties and the four norm bounds. -/
def GLZBounds (μ : Measure Phase) (H : Phase → Phase → ℝ) (a b c d : ℝ) : Prop :=
  Measurable (Function.uncurry H) ∧ (∀ z z', H z z' = H z' z) ∧ (∀ z, ∫ z', H z z' ∂μ = 0) ∧
    0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧ HNorm2 μ H ≤ ENNReal.ofReal a ∧
    opNormL2 μ H ≤ ENNReal.ofReal b ∧ rowNorm μ H ≤ ENNReal.ofReal c ∧
    supNorm H ≤ ENNReal.ofReal d

/-- `h^Q` is symmetric for odd `Q`. -/
theorem hQ_symm (ψ : Phase → Pos) (Q : Pos → Pos) (hQo : ∀ x, Q (-x) = -Q x) (z z' : Phase) :
    hQ ψ Q z z' = hQ ψ Q z' z := by
  unfold hQ
  rw [show z'.1 - z.1 = -(z.1 - z'.1) by abel, hQo, ← neg_sub (ψ z) (ψ z'), inner_neg_neg]

/-- `U^Q` is symmetric for odd `Q`. -/
theorem UQ_symm (μ : Measure Phase) (ψ : Phase → Pos) (Q : Pos → Pos)
    (hQo : ∀ x, Q (-x) = -Q x) (z z' : Phase) : UQ μ ψ Q z z' = UQ μ ψ Q z' z := by
  have hs : ∀ w, projFirst μ (hQ ψ Q) w = projSecond μ (hQ ψ Q) w := by
    intro w; unfold projFirst projSecond
    exact integral_congr_ae (Filter.Eventually.of_forall fun u => hQ_symm ψ Q hQo u w)
  unfold UQ
  rw [hs z', hs z, hQ_symm ψ Q hQo z z']
  ring

/-- `Π₂ U^Q = 0` for a probability measure and bounded measurable data. -/
theorem UQ_integral_second (μ : Measure Phase) [IsProbabilityMeasure μ] (ψ : Phase → Pos)
    (Q : Pos → Pos) (hψ : Measurable ψ) {Bψ BQ : ℝ} (hψb : ∀ z, ‖ψ z‖ ≤ Bψ)
    (hQm : Measurable Q) (hQb : ∀ x, ‖Q x‖ ≤ BQ) (z : Phase) :
    ∫ w, UQ μ ψ Q z w ∂μ = 0 := by
  have hm := measurable_hQ ψ Q hψ hQm
  have hb : ∀ a b, |hQ ψ Q a b| ≤ (Bψ + Bψ) * BQ := fun a b => abs_hQ_le ψ Q hψb hQb a b
  set Bd := (Bψ + Bψ) * BQ
  have hint2 : Integrable (fun w => hQ ψ Q z w) μ :=
    Integrable.of_bound (hm.comp (measurable_prodMk_left (x := z))).aestronglyMeasurable Bd
      (Filter.Eventually.of_forall fun w => by simpa using hb z w)
  have hprodint : Integrable (Function.uncurry (hQ ψ Q)) (μ.prod μ) :=
    Integrable.of_bound hm.aestronglyMeasurable Bd
      (Filter.Eventually.of_forall fun p => by simpa [Function.uncurry] using hb p.1 p.2)
  have hint1 : Integrable (fun w => projFirst μ (hQ ψ Q) w) μ := hprodint.integral_prod_right
  have hint3 : Integrable (fun w => projSecond μ (hQ ψ Q) w) μ := hprodint.integral_prod_left
  have hswap : ∫ w, projFirst μ (hQ ψ Q) w ∂μ = ∫ w, projSecond μ (hQ ψ Q) w ∂μ := by
    unfold projFirst projSecond
    exact (integral_integral_swap (f := hQ ψ Q) hprodint).symm
  have hF1 : Integrable (fun w => hQ ψ Q z w - projFirst μ (hQ ψ Q) w -
      projSecond μ (hQ ψ Q) z) μ := (hint2.sub hint1).sub (integrable_const _)
  have hF0 : Integrable (fun w => hQ ψ Q z w - projFirst μ (hQ ψ Q) w) μ := hint2.sub hint1
  have e1 := integral_add hF1 (integrable_const (∫ w, projSecond μ (hQ ψ Q) w ∂μ) (μ := μ))
  have e2 := integral_sub hF0 (integrable_const (projSecond μ (hQ ψ Q) z) (μ := μ))
  have e3 := integral_sub hint2 hint1
  unfold UQ
  simp only [integral_const, probReal_univ, one_smul] at e1 e2
  rw [e1, e2, e3, hswap]
  have : ∫ w, hQ ψ Q z w ∂μ = projSecond μ (hQ ψ Q) z := rfl
  rw [this]; ring


/-- The high-frequency kernel `K_ε - K^τ` as a function. -/
noncomputable abbrev AvgCtx.Qhi (c : AvgCtx) (N : ℕ) (x : Pos) : Pos :=
  maxCutoffKernel c.ω (shortCutoff N) x - c.Ktau N x

/-- `K_ρ` is odd. -/
theorem maxCutoffKernel_neg (ω ρ : ℝ) (x : Pos) :
    maxCutoffKernel ω ρ (-x) = -maxCutoffKernel ω ρ x := by
  unfold maxCutoffKernel
  rw [norm_neg, smul_neg]

/-- `‖K_ρ(x)‖ = |x|⁻²` for `|x| ≥ ρ`. -/
theorem maxCutoffKernel_norm_eq {ω ρ : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) {x : Pos}
    (hx : ρ ≤ ‖x‖) (hρ : 0 < ρ) : ‖maxCutoffKernel ω ρ x‖ = (‖x‖ ^ 2)⁻¹ := by
  have hω1 : |ω| = 1 := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hω
    rcases hω with rfl | rfl <;> simp
  have hx0 : 0 < ‖x‖ := hρ.trans_le hx
  unfold maxCutoffKernel
  rw [max_eq_left hx, norm_smul, Real.norm_eq_abs, abs_mul, hω1, one_mul,
    abs_of_pos (by positivity)]
  field_simp

/-- Properties of `K_ε - K^τ`: continuous, odd, `≤ |x|⁻²` and vanishing for `|x| ≤ τ`,
`≤ τ⁻²` everywhere. -/
theorem Qhi_facts {χ : ℝ → ℝ} (hχ : IsCutoffProfile χ) {c : AvgCtx} (hc : c.χ = χ)
    {ω : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) (hcω : c.ω = ω) {N : ℕ} (hN : 1 ≤ N) :
    Continuous (c.Qhi N) ∧ (∀ x, c.Qhi N (-x) = -c.Qhi N x) ∧
      (∀ x, ‖x‖ ≤ tauScale N → c.Qhi N x = 0) ∧
      (∀ x, tauScale N < ‖x‖ → ‖c.Qhi N x‖ ≤ (‖x‖ ^ 2)⁻¹) ∧
      (∀ x, ‖c.Qhi N x‖ ≤ (tauScale N ^ 2)⁻¹) := by
  have hε := shortCutoff_pos hN
  have hτ := tauScale_pos hN
  have hετ : shortCutoff N ≤ tauScale N := by
    unfold shortCutoff tauScale
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by norm_num)
  have hQ : ∀ x : Pos, c.Qhi N x = (1 - χ (‖x‖ / tauScale N)) • maxCutoffKernel ω (shortCutoff N) x := by
    intro x
    simp only [AvgCtx.Qhi, AvgCtx.Ktau, hc, hcω, sub_smul, one_smul]
  have hχc : Continuous χ := hχ.contDiff.continuous
  have hKc : Continuous (maxCutoffKernel ω (shortCutoff N)) := by
    unfold maxCutoffKernel
    have hi : Continuous fun x : Pos => (max ‖x‖ (shortCutoff N) ^ 3)⁻¹ := by
      refine Continuous.inv₀ ((continuous_norm.max continuous_const).pow 3) (fun x => ?_)
      have := lt_of_lt_of_le hε (le_max_right ‖x‖ (shortCutoff N)); positivity
    exact (continuous_const.mul hi).smul continuous_id
  have h3 : ∀ x : Pos, ‖x‖ ≤ tauScale N → c.Qhi N x = 0 := by
    intro x hx
    rw [hQ, hχ.eq_one _ (by rw [div_le_one hτ]; exact hx)]
    simp
  have h4 : ∀ x : Pos, tauScale N < ‖x‖ → ‖c.Qhi N x‖ ≤ (‖x‖ ^ 2)⁻¹ := by
    intro x hx
    rw [hQ, norm_smul, Real.norm_eq_abs,
      maxCutoffKernel_norm_eq hω (hετ.trans hx.le) hε]
    have h0 := profile_nonneg hχ (‖x‖ / tauScale N)
    have h1 := profile_le_one hχ (‖x‖ / tauScale N)
    rw [abs_of_nonneg (by linarith)]
    have : 0 ≤ (‖x‖ ^ 2)⁻¹ := by positivity
    nlinarith
  refine ⟨?_, ?_, h3, h4, ?_⟩
  · have : c.Qhi N = fun x => (1 - χ (‖x‖ / tauScale N)) • maxCutoffKernel ω (shortCutoff N) x :=
      funext hQ
    rw [this]
    exact (continuous_const.sub (hχc.comp (continuous_norm.div_const _))).smul hKc
  · intro x
    rw [hQ, hQ, norm_neg, maxCutoffKernel_neg, smul_neg]
  · intro x
    by_cases hx : ‖x‖ ≤ tauScale N
    · rw [h3 x hx, norm_zero]; positivity
    · have hx' : tauScale N < ‖x‖ := lt_of_not_ge hx
      exact (h4 x hx').trans (inv_anti₀ (by positivity) (pow_le_pow_left₀ hτ.le hx'.le 2))


/-- Radial integral over an annulus in `ℝ³`. -/
theorem integral_annulus_norm {τ : ℝ} (hτ : 0 < τ) (F : ℝ → ℝ) :
    ∫ y : Pos, (Set.Ioc τ 1).indicator F ‖y‖ = 4 * Real.pi * ∫ r in Set.Ioc τ 1, r ^ 2 * F r := by
  have h2 := integral_fun_norm_addHaar (E := Pos) (volume : Measure Pos) ((Set.Ioc τ 1).indicator F)
  rw [h2]
  have hd : Module.finrank ℝ Pos = 3 := finrank_euclideanSpace_fin
  have h4 : (volume : Measure Pos).real (Metric.ball 0 1) = 4 * Real.pi / 3 := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_three]
    simp [ENNReal.toReal_ofReal (show 0 ≤ Real.pi * 4 / 3 by positivity)]
    ring
  rw [hd, h4]
  have : ∫ y in Set.Ioi (0 : ℝ), y ^ (3 - 1) • (Set.Ioc τ 1).indicator F y =
      ∫ r in Set.Ioc τ 1, r ^ 2 * F r := by
    have e : ∀ y : ℝ, y ^ (3 - 1) • (Set.Ioc τ 1).indicator F y =
        (Set.Ioc τ 1).indicator (fun r => r ^ 2 * F r) y := by
      intro y
      by_cases hy : y ∈ Set.Ioc τ 1 <;> simp [hy]
    simp_rw [e]
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ Set.Ioc τ 1
    · have : y ∈ Set.Ioi (0 : ℝ) := lt_of_lt_of_le hτ hy.1.le
      simp [Set.indicator, hy, this]
    · simp [Set.indicator, hy]
  rw [this]
  simp only [nsmul_eq_mul, smul_eq_mul]
  push_cast
  ring

/-- Moments of a kernel supported off `B_τ` and bounded by `|x|⁻²`, against `μ_σ`. -/
theorem kernel_moment_le {c' C : ℝ} (hc' : 0 < c') :
    ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ (ω : ℝ) (f : ℝ → Phase → ℝ) (σ : ℝ), VPBounds ω f σ c' C →
      ∀ (Q : Pos → Pos) (τ : ℝ), 0 < τ → τ ≤ 1 → Measurable Q → (∀ x, ‖x‖ ≤ τ → Q x = 0) →
      (∀ x, τ < ‖x‖ → ‖Q x‖ ≤ (‖x‖ ^ 2)⁻¹) → ∀ (p : ℕ) (a : Pos),
      ∫ w, ‖Q (a - w.1)‖ ^ p ∂(vlasovMeasure f σ) ≤
        K₀ * (4 * Real.pi * ∫ r in Set.Ioc τ 1, r ^ 2 * ((r ^ 2)⁻¹) ^ p) + 1 := by
  refine ⟨|C| * ∫ v : Pos, Real.exp (-(c' * ‖v‖)), ?_, ?_⟩
  · have := integral_nonneg (μ := (volume : Measure Pos)) fun v : Pos => (Real.exp_pos (-(c' * ‖v‖))).le
    positivity
  intro ω f σ h Q τ hτ hτ1 hQm hQ0 hQ1 p a
  haveI := vlasovMeasure_isProbability h
  set F : ℝ → ℝ := fun r => ((r ^ 2)⁻¹) ^ p with hF
  have hFm : Measurable F := by
    simp only [hF]; fun_prop
  set g : Pos → ℝ := fun y => (Set.Ioc τ 1).indicator F ‖y‖ with hg
  have hg0 : ∀ y, 0 ≤ g y := fun y => Set.indicator_nonneg (fun r _ => by simp only [hF]; positivity) _
  have hgm : Measurable g := (hFm.indicator measurableSet_Ioc).comp measurable_norm
  have hgi : Integrable g volume := by
    have hb : ∀ y, ‖g y‖ ≤ (Metric.closedBall (0 : Pos) 1).indicator
        (fun _ => ((τ ^ 2)⁻¹) ^ p) y := by
      intro y
      by_cases hy : ‖y‖ ∈ Set.Ioc τ 1
      · have hy1 : y ∈ Metric.closedBall (0 : Pos) 1 := by
          simpa using hy.2
        rw [Set.indicator_of_mem hy1, Real.norm_eq_abs, abs_of_nonneg (hg0 y)]
        simp only [hg, Set.indicator_of_mem hy, hF]
        exact pow_le_pow_left₀ (by positivity)
          (inv_anti₀ (by positivity) (pow_le_pow_left₀ hτ.le hy.1.le 2)) p
      · have : g y = 0 := by simp [hg, hy]
        rw [this, norm_zero]
        exact Set.indicator_nonneg (fun _ _ => by positivity) _
    refine Integrable.mono' ?_ hgm.aestronglyMeasurable (Filter.Eventually.of_forall hb)
    exact (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).2
      (integrableOn_const (measure_closedBall_lt_top).ne)
  have hshift : Integrable (fun y => g (a - y)) volume := hgi.comp_sub_left a
  have key := integral_fst_le_of_vpBounds hc' h (g := fun y => g (a - y))
    (fun y => hg0 _) hshift
  rw [integral_sub_left_eq_self g volume a] at key
  have hint : ∫ y, g y = 4 * Real.pi * ∫ r in Set.Ioc τ 1, r ^ 2 * F r :=
    integral_annulus_norm hτ F
  -- pointwise comparison
  have hpt : ∀ w : Phase, ‖Q (a - w.1)‖ ^ p ≤ g (a - w.1) + 1 := by
    intro w
    set y := a - w.1
    by_cases hy1 : ‖y‖ ≤ τ
    · rw [hQ0 y hy1, norm_zero]
      have : 0 ≤ g y := hg0 y
      by_cases hp0 : p = 0
      · subst hp0; simp only [pow_zero]; linarith
      · rw [zero_pow hp0]; linarith
    · have hyτ : τ < ‖y‖ := lt_of_not_ge hy1
      have hQb : ‖Q y‖ ^ p ≤ ((‖y‖ ^ 2)⁻¹) ^ p :=
        pow_le_pow_left₀ (norm_nonneg _) (hQ1 y hyτ) p
      by_cases hy2 : ‖y‖ ≤ 1
      · have : g y = ((‖y‖ ^ 2)⁻¹) ^ p := by
          simp [hg, hF, Set.indicator_of_mem (show ‖y‖ ∈ Set.Ioc τ 1 from ⟨hyτ, hy2⟩)]
        rw [this] at *
        linarith
      · have h1 : 1 < ‖y‖ := lt_of_not_ge hy2
        have : ((‖y‖ ^ 2)⁻¹) ^ p ≤ 1 := by
          refine pow_le_one₀ (by positivity) ?_
          rw [inv_le_one₀ (by positivity)]; nlinarith
        have := hg0 y
        linarith
  have hgb : ∀ y, g y ≤ ((τ ^ 2)⁻¹) ^ p := by
    intro y
    by_cases hy : ‖y‖ ∈ Set.Ioc τ 1
    · simp only [hg, Set.indicator_of_mem hy, hF]
      exact pow_le_pow_left₀ (by positivity)
          (inv_anti₀ (by positivity) (pow_le_pow_left₀ hτ.le hy.1.le 2)) p
    · have : g y = 0 := by simp [hg, hy]
      rw [this]; positivity
  have hgi2 : Integrable (fun w : Phase => g (a - w.1)) (vlasovMeasure f σ) := by
    refine Integrable.of_bound (C := ((τ ^ 2)⁻¹) ^ p) ?_ (Filter.Eventually.of_forall fun w => ?_)
    · exact (hgm.comp (measurable_const.sub measurable_fst)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (hg0 _)]; exact hgb _
  have hrhs : Integrable (fun w : Phase => g (a - w.1) + 1) (vlasovMeasure f σ) :=
    hgi2.add (integrable_const _)
  calc ∫ w, ‖Q (a - w.1)‖ ^ p ∂(vlasovMeasure f σ)
      ≤ ∫ w, (g (a - w.1) + 1) ∂(vlasovMeasure f σ) :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun w => by positivity) hrhs
          (Filter.Eventually.of_forall hpt)
    _ = ∫ w, g (a - w.1) ∂(vlasovMeasure f σ) + 1 := by
        rw [integral_add hgi2 (integrable_const _)]
        simp
    _ ≤ _ := by
        rw [hint] at key
        linarith

/-- Annulus integral for the `L¹` row bound of `K_ε - K^τ`. -/
theorem annulus_p1 {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    ∫ r in Set.Ioc τ 1, r ^ 2 * ((r ^ 2)⁻¹) ^ 1 ≤ 1 := by
  have : ∫ r in Set.Ioc τ 1, r ^ 2 * ((r ^ 2)⁻¹) ^ 1 = ∫ r in Set.Ioc τ 1, (1 : ℝ) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
    have : 0 < r := hτ.trans hr.1
    simp only [pow_one]; field_simp
  rw [this, setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ioc,
    ENNReal.toReal_ofReal (by linarith)]
  linarith

/-- Annulus integral for the `L²` row bound of `K_ε - K^τ` (`≲ 1/τ`). -/
theorem annulus_p2 {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    ∫ r in Set.Ioc τ 1, r ^ 2 * ((r ^ 2)⁻¹) ^ 2 ≤ 1 / τ := by
  have : ∫ r in Set.Ioc τ 1, r ^ 2 * ((r ^ 2)⁻¹) ^ 2 = ∫ r in τ..1, r ^ (-2 : ℤ) := by
    rw [intervalIntegral.integral_of_le hτ1]
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
    have : 0 < r := hτ.trans hr.1
    rw [zpow_neg]; field_simp
  rw [this, integral_zpow (Or.inr ⟨by norm_num, by
    rw [Set.mem_uIcc]; intro h; rcases h with h | h <;> linarith [h.1]⟩)]
  have := inv_pos.2 hτ
  norm_num
  rw [div_neg, div_one]; linarith

/-- Row bounds of a kernel supported off `B_τ`, bounded by `|x|⁻²`: `L¹` and `L²` against `μ_σ`. -/
theorem kernel_rows_le {c' C : ℝ} (hc' : 0 < c') :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ (ω : ℝ) (f : ℝ → Phase → ℝ) (σ : ℝ), VPBounds ω f σ c' C →
      ∀ (Q : Pos → Pos) (τ : ℝ), 0 < τ → τ ≤ 1 → Measurable Q → (∀ x, ‖x‖ ≤ τ → Q x = 0) →
      (∀ x, τ < ‖x‖ → ‖Q x‖ ≤ (‖x‖ ^ 2)⁻¹) → ∀ (a : Pos),
      ∫ w, ‖Q (a - w.1)‖ ∂(vlasovMeasure f σ) ≤ C₁ ∧
      ∫ w, ‖Q (a - w.1)‖ ^ 2 ∂(vlasovMeasure f σ) ≤ C₁ / τ := by
  obtain ⟨K₀, hK₀, hK⟩ := kernel_moment_le (C := C) hc'
  refine ⟨K₀ * (4 * Real.pi) + 1, by positivity, ?_⟩
  intro ω f σ h Q τ hτ hτ1 hQm hQ0 hQ1 a
  have h1 := hK ω f σ h Q τ hτ hτ1 hQm hQ0 hQ1 1 a
  have h2 := hK ω f σ h Q τ hτ hτ1 hQm hQ0 hQ1 2 a
  have e1 := annulus_p1 hτ hτ1
  have e2 := annulus_p2 hτ hτ1
  have hp := Real.pi_pos
  have hk : 0 ≤ K₀ * (4 * Real.pi) := by positivity
  refine ⟨?_, ?_⟩
  · have e : K₀ * (4 * Real.pi * ∫ r in Set.Ioc τ 1, r ^ 2 * ((r ^ 2)⁻¹) ^ 1) =
        (K₀ * (4 * Real.pi)) * ∫ r in Set.Ioc τ 1, r ^ 2 * ((r ^ 2)⁻¹) ^ 1 := by ring
    have : K₀ * (4 * Real.pi * ∫ r in Set.Ioc τ 1, r ^ 2 * ((r ^ 2)⁻¹) ^ 1) ≤ K₀ * (4 * Real.pi) := by
      rw [e]; nlinarith
    have h1' : ∫ w, ‖Q (a - w.1)‖ ∂(vlasovMeasure f σ) =
        ∫ w, ‖Q (a - w.1)‖ ^ 1 ∂(vlasovMeasure f σ) := by simp only [pow_one]
    rw [h1']
    linarith
  · have e : K₀ * (4 * Real.pi * ∫ r in Set.Ioc τ 1, r ^ 2 * ((r ^ 2)⁻¹) ^ 2) =
        (K₀ * (4 * Real.pi)) * ∫ r in Set.Ioc τ 1, r ^ 2 * ((r ^ 2)⁻¹) ^ 2 := by ring
    have : K₀ * (4 * Real.pi * ∫ r in Set.Ioc τ 1, r ^ 2 * ((r ^ 2)⁻¹) ^ 2) ≤
        K₀ * (4 * Real.pi) / τ := by
      rw [e]
      calc (K₀ * (4 * Real.pi)) * ∫ r in Set.Ioc τ 1, r ^ 2 * ((r ^ 2)⁻¹) ^ 2
          ≤ (K₀ * (4 * Real.pi)) * (1 / τ) := mul_le_mul_of_nonneg_left e2 hk
        _ = _ := by ring
    have h3 : (1 : ℝ) ≤ 1 / τ := by rw [le_div_iff₀ hτ]; linarith
    rw [add_div]
    linarith

/-- Pointwise and integrated bounds on `U^Q` from the kernel row bounds. -/
theorem UQ_bounds {c' C : ℝ} (hc' : 0 < c') :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ (ω : ℝ) (f : ℝ → Phase → ℝ) (σ : ℝ), VPBounds ω f σ c' C →
      ∀ (ψ : Phase → Pos), Measurable ψ → ∀ {Ψ : ℝ}, (∀ z, ‖ψ z‖ ≤ Ψ) →
      ∀ (Q : Pos → Pos) (τ : ℝ), 0 < τ → τ ≤ 1 → Measurable Q → (∀ x, ‖x‖ ≤ τ → Q x = 0) →
      (∀ x, τ < ‖x‖ → ‖Q x‖ ≤ (‖x‖ ^ 2)⁻¹) → (∀ x, Q (-x) = -Q x) →
      (∀ z, ∫ z', |UQ (vlasovMeasure f σ) ψ Q z z'| ∂(vlasovMeasure f σ) ≤ C₁ * (1 + Ψ)) ∧
      (∀ z', ∫ z, |UQ (vlasovMeasure f σ) ψ Q z z'| ∂(vlasovMeasure f σ) ≤ C₁ * (1 + Ψ)) ∧
      (∀ z, ∫ z', UQ (vlasovMeasure f σ) ψ Q z z' ^ 2 ∂(vlasovMeasure f σ) ≤
        C₁ * (1 + Ψ) ^ 2 / τ) := by
  obtain ⟨K₁, hK₁, hK⟩ := kernel_rows_le (C := C) hc'
  refine ⟨100 * (K₁ + 1) ^ 2, by positivity, ?_⟩
  intro ω f σ h ψ hψm Ψ hψ Q τ hτ hτ1 hQm hQ0 hQ1 hQo
  haveI := vlasovMeasure_isProbability h
  set μ := vlasovMeasure f σ with hμ
  have hΨ : 0 ≤ Ψ := (norm_nonneg _).trans (hψ 0)
  have hrow := hK ω f σ h Q τ hτ hτ1 hQm hQ0 hQ1
  have hQb : ∀ x, ‖Q x‖ ≤ (τ ^ 2)⁻¹ := by
    intro x
    by_cases hx : ‖x‖ ≤ τ
    · rw [hQ0 x hx, norm_zero]; positivity
    · have hx' : τ < ‖x‖ := lt_of_not_ge hx
      exact (hQ1 x hx').trans (inv_anti₀ (by positivity) (pow_le_pow_left₀ hτ.le hx'.le 2))
  have hQint : ∀ (a : Pos) (p : ℕ), Integrable (fun w : Phase => ‖Q (a - w.1)‖ ^ p) μ := by
    intro a p
    refine Integrable.of_bound (C := ((τ ^ 2)⁻¹) ^ p) ?_ (Filter.Eventually.of_forall fun w => ?_)
    · exact ((hQm.comp (measurable_const.sub measurable_fst)).norm.pow_const p).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hQb _) p
  have hh : ∀ z w, |hQ ψ Q z w| ≤ 2 * Ψ * ‖Q (z.1 - w.1)‖ := by
    intro z w
    unfold hQ
    refine (abs_real_inner_le_norm _ _).trans ?_
    have : ‖ψ z - ψ w‖ ≤ 2 * Ψ := by
      have := norm_sub_le (ψ z) (ψ w); have := hψ z; have := hψ w; linarith
    exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
  have hmh := measurable_hQ ψ Q hψm hQm
  -- the three projection bounds, `M₁ = 2 Ψ K₁`
  have hint1 : ∀ (a : Pos), ∫ w, ‖Q (a - w.1)‖ ∂μ ≤ K₁ := fun a => (hrow a).1
  have hP2 : ∀ z, |projSecond μ (hQ ψ Q) z| ≤ 2 * Ψ * K₁ := by
    intro z
    unfold projSecond
    have := norm_integral_le_of_norm_le (μ := μ) (f := fun w => hQ ψ Q z w)
      (g := fun w => 2 * Ψ * ‖Q (z.1 - w.1)‖)
      (((hQint z.1 1).const_mul (2 * Ψ)).congr (Filter.Eventually.of_forall fun w => by simp))
      (Filter.Eventually.of_forall fun w => by simpa [Real.norm_eq_abs] using hh z w)
    rw [Real.norm_eq_abs] at this
    refine this.trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hint1 z.1) (by positivity)
  have hQabs : ∀ a w : Phase, ‖Q (w.1 - a.1)‖ = ‖Q (a.1 - w.1)‖ := by
    intro a w
    rw [show w.1 - a.1 = -(a.1 - w.1) by abel, hQo, norm_neg]
  have hP1 : ∀ z', |projFirst μ (hQ ψ Q) z'| ≤ 2 * Ψ * K₁ := by
    intro z'
    unfold projFirst
    have := norm_integral_le_of_norm_le (μ := μ) (f := fun w => hQ ψ Q w z')
      (g := fun w => 2 * Ψ * ‖Q (z'.1 - w.1)‖)
      (((hQint z'.1 1).const_mul (2 * Ψ)).congr (Filter.Eventually.of_forall fun w => by simp))
      (Filter.Eventually.of_forall fun w => by
        have := hh w z'
        rw [hQabs z' w] at this
        simpa [Real.norm_eq_abs] using this)
    rw [Real.norm_eq_abs] at this
    refine this.trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hint1 z'.1) (by positivity)
  have hC : |∫ w, projSecond μ (hQ ψ Q) w ∂μ| ≤ 2 * Ψ * K₁ := by
    have := norm_integral_le_of_norm_le_const (μ := μ) (f := fun w => projSecond μ (hQ ψ Q) w)
      (C := 2 * Ψ * K₁) (Filter.Eventually.of_forall fun w => by simpa [Real.norm_eq_abs] using hP2 w)
    simpa [Real.norm_eq_abs] using this
  have hpt : ∀ z z', |UQ μ ψ Q z z'| ≤ 2 * Ψ * ‖Q (z.1 - z'.1)‖ + 6 * Ψ * K₁ := by
    intro z z'
    unfold UQ
    have h1 := hh z z'
    have h2 := hP1 z'
    have h3 := hP2 z
    have h4 := hC
    rw [abs_le] at *
    constructor <;> nlinarith [norm_nonneg (Q (z.1 - z'.1))]
  have hK0 := hK₁
  have hKb : 0 ≤ Ψ * K₁ := by positivity
  refine ⟨?_, ?_, ?_⟩
  · intro z
    have hA : Integrable (fun w : Phase => 2 * Ψ * ‖Q (z.1 - w.1)‖ + 6 * Ψ * K₁) μ :=
      (((hQint z.1 1).const_mul (2 * Ψ)).congr (Filter.Eventually.of_forall fun w => by simp)).add
        (integrable_const _)
    calc ∫ z', |UQ μ ψ Q z z'| ∂μ ≤ ∫ w, (2 * Ψ * ‖Q (z.1 - w.1)‖ + 6 * Ψ * K₁) ∂μ :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _) hA
            (Filter.Eventually.of_forall fun w => hpt z w)
      _ = 2 * Ψ * ∫ w, ‖Q (z.1 - w.1)‖ ∂μ + 6 * Ψ * K₁ := by
          rw [integral_add (((hQint z.1 1).const_mul (2 * Ψ)).congr
            (Filter.Eventually.of_forall fun w => by simp)) (integrable_const _),
            integral_const_mul]
          simp
      _ ≤ 2 * Ψ * K₁ + 6 * Ψ * K₁ := by
          gcongr
          exact hint1 z.1
      _ ≤ _ := by nlinarith [sq_nonneg (K₁ + 1), sq_nonneg Ψ, mul_nonneg hΨ hK₁]
  · intro z'
    have hA : Integrable (fun w : Phase => 2 * Ψ * ‖Q (w.1 - z'.1)‖ + 6 * Ψ * K₁) μ := by
      have : Integrable (fun w : Phase => ‖Q (z'.1 - w.1)‖) μ :=
        (hQint z'.1 1).congr (Filter.Eventually.of_forall fun w => by simp)
      have e : (fun w : Phase => 2 * Ψ * ‖Q (w.1 - z'.1)‖ + 6 * Ψ * K₁) =
          fun w : Phase => 2 * Ψ * ‖Q (z'.1 - w.1)‖ + 6 * Ψ * K₁ := by
        funext w; rw [hQabs z' w]
      rw [e]
      exact (this.const_mul (2 * Ψ)).add (integrable_const _)
    calc ∫ z, |UQ μ ψ Q z z'| ∂μ ≤ ∫ w, (2 * Ψ * ‖Q (w.1 - z'.1)‖ + 6 * Ψ * K₁) ∂μ :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _) hA
            (Filter.Eventually.of_forall fun w => hpt w z')
      _ = 2 * Ψ * ∫ w, ‖Q (z'.1 - w.1)‖ ∂μ + 6 * Ψ * K₁ := by
          have : Integrable (fun w : Phase => ‖Q (z'.1 - w.1)‖) μ :=
            (hQint z'.1 1).congr (Filter.Eventually.of_forall fun w => by simp)
          have e : ∀ w : Phase, 2 * Ψ * ‖Q (w.1 - z'.1)‖ + 6 * Ψ * K₁ =
              2 * Ψ * ‖Q (z'.1 - w.1)‖ + 6 * Ψ * K₁ := fun w => by rw [hQabs z' w]
          simp_rw [e]
          rw [integral_add (this.const_mul (2 * Ψ)) (integrable_const _), integral_const_mul]
          simp
      _ ≤ 2 * Ψ * K₁ + 6 * Ψ * K₁ := by
          gcongr
          exact hint1 z'.1
      _ ≤ _ := by nlinarith [sq_nonneg (K₁ + 1), sq_nonneg Ψ, mul_nonneg hΨ hK₁]
  · intro z
    have hQ2 : Integrable (fun w : Phase => ‖Q (z.1 - w.1)‖ ^ 2) μ := hQint z.1 2
    have hA : Integrable (fun w : Phase => 8 * Ψ ^ 2 * ‖Q (z.1 - w.1)‖ ^ 2 + 72 * Ψ ^ 2 * K₁ ^ 2) μ :=
      (hQ2.const_mul (8 * Ψ ^ 2)).add (integrable_const _)
    have hpt2 : ∀ w : Phase, UQ μ ψ Q z w ^ 2 ≤
        8 * Ψ ^ 2 * ‖Q (z.1 - w.1)‖ ^ 2 + 72 * Ψ ^ 2 * K₁ ^ 2 := by
      intro w
      have := hpt z w
      have h0 := abs_nonneg (UQ μ ψ Q z w)
      have hsq : UQ μ ψ Q z w ^ 2 = |UQ μ ψ Q z w| ^ 2 := (sq_abs _).symm
      rw [hsq]
      have h2 : |UQ μ ψ Q z w| ^ 2 ≤ (2 * Ψ * ‖Q (z.1 - w.1)‖ + 6 * Ψ * K₁) ^ 2 :=
        pow_le_pow_left₀ h0 this 2
      nlinarith [sq_nonneg (2 * Ψ * ‖Q (z.1 - w.1)‖ - 6 * Ψ * K₁)]
    calc ∫ z', UQ μ ψ Q z z' ^ 2 ∂μ ≤ ∫ w, (8 * Ψ ^ 2 * ‖Q (z.1 - w.1)‖ ^ 2 + 72 * Ψ ^ 2 * K₁ ^ 2) ∂μ :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _) hA
            (Filter.Eventually.of_forall hpt2)
      _ = 8 * Ψ ^ 2 * ∫ w, ‖Q (z.1 - w.1)‖ ^ 2 ∂μ + 72 * Ψ ^ 2 * K₁ ^ 2 := by
          rw [integral_add (hQ2.const_mul (8 * Ψ ^ 2)) (integrable_const _), integral_const_mul]
          simp
      _ ≤ 8 * Ψ ^ 2 * (K₁ / τ) + 72 * Ψ ^ 2 * K₁ ^ 2 / τ := by
          have h2 := (hrow z.1).2
          have : 72 * Ψ ^ 2 * K₁ ^ 2 ≤ 72 * Ψ ^ 2 * K₁ ^ 2 / τ := by
            rw [le_div_iff₀ hτ]
            have : 0 ≤ 72 * Ψ ^ 2 * K₁ ^ 2 := by positivity
            nlinarith
          have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 8 * Ψ ^ 2 by positivity)
          linarith
      _ ≤ _ := by
          have e : 8 * Ψ ^ 2 * (K₁ / τ) + 72 * Ψ ^ 2 * K₁ ^ 2 / τ =
              (8 * Ψ ^ 2 * K₁ + 72 * Ψ ^ 2 * K₁ ^ 2) / τ := by ring
          rw [e]
          refine div_le_div_of_nonneg_right ?_ hτ.le
          nlinarith [sq_nonneg Ψ, mul_nonneg (sq_nonneg Ψ) hK₁, mul_nonneg (sq_nonneg Ψ) (sq_nonneg K₁),
            mul_nonneg (sq_nonneg Ψ) (mul_nonneg hK₁ hK₁), mul_nonneg hΨ hK₁, sq_nonneg (1 + Ψ),
            mul_nonneg (sq_nonneg (K₁ + 1)) (sq_nonneg Ψ)]

/-- `U^Q` is jointly measurable for measurable `ψ`, `Q`. -/
theorem measurable_UQ (μ : Measure Phase) [IsProbabilityMeasure μ] (ψ : Phase → Pos)
    (Q : Pos → Pos) (hψ : Measurable ψ) (hQ' : Measurable Q) :
    Measurable (Function.uncurry (UQ μ ψ Q)) := by
  have hm := measurable_hQ ψ Q hψ hQ'
  have h1 : Measurable (fun p : Phase × Phase => projFirst μ (hQ ψ Q) p.2) := by
    have : StronglyMeasurable (fun y : Phase => ∫ x, (fun p : Phase × Phase => hQ ψ Q p.1 p.2) (x, y) ∂μ) :=
      hm.stronglyMeasurable.integral_prod_left'
    exact this.measurable.comp measurable_snd
  have h2 : Measurable (fun p : Phase × Phase => projSecond μ (hQ ψ Q) p.1) := by
    have : StronglyMeasurable (fun x : Phase => ∫ y, (fun p : Phase × Phase => hQ ψ Q p.1 p.2) (x, y) ∂μ) :=
      hm.stronglyMeasurable.integral_prod_right'
    exact this.measurable.comp measurable_fst
  unfold Function.uncurry UQ
  exact ((hm.sub h1).sub h2).add measurable_const

/-- Clamped time. -/
def clampT (l s : ℝ) : ℝ := max 0 (min s l)

/-- Clamping of time is continuous. -/
theorem continuous_clampT (l : ℝ) : Continuous (clampT l) := by
  unfold clampT; fun_prop

/-- Clamped time lies in `[0, l]`. -/
theorem clampT_mem {l : ℝ} (hl : 0 ≤ l) (s : ℝ) : clampT l s ∈ Set.Icc 0 l := by
  unfold clampT
  exact ⟨le_max_left _ _, max_le hl (min_le_right _ _)⟩

/-- Clamping is the identity on `[0, l]`. -/
theorem clampT_of_mem {l s : ℝ} (hs : s ∈ Set.Icc 0 l) : clampT l s = s := by
  unfold clampT
  rw [min_eq_left hs.2, max_eq_right hs.1]

/-- The doubly centred kernel built from a time-dependent kernel `h` and a flow `ζ`
(abstract form of `U^Q_{t+s}(z_s, z'_s)` with the centring measure transported to `μ`). -/
noncomputable def Wabs (μ : Measure Phase) (h : ℝ → Phase → Phase → ℝ) (ζ : ℝ → Phase → Phase)
    (s : ℝ) (a b : Phase) : ℝ :=
  h s a b - ∫ w, h s (ζ s w) b ∂μ - ∫ w, h s a (ζ s w) ∂μ + ∫ w, ∫ w', h s (ζ s w) (ζ s w') ∂μ ∂μ

/-- `Wabs` is jointly continuous (dominated convergence against the fixed probability `μ`). -/
theorem Wabs_continuous (μ : Measure Phase) [IsProbabilityMeasure μ] (h : ℝ → Phase → Phase → ℝ)
    (ζ : ℝ → Phase → Phase) {M : ℝ} (hc : Continuous fun p : ℝ × Phase × Phase => h p.1 p.2.1 p.2.2)
    (hζ : Continuous fun p : ℝ × Phase => ζ p.1 p.2) (hb : ∀ s a b, |h s a b| ≤ M) :
    Continuous fun p : ℝ × Phase × Phase => Wabs μ h ζ p.1 p.2.1 p.2.2 := by
  have hbn : ∀ s a b, ‖h s a b‖ ≤ M := fun s a b => by simpa [Real.norm_eq_abs] using hb s a b
  -- second term
  have c2 : Continuous fun p : ℝ × Phase => ∫ w, h p.1 (ζ p.1 w) p.2 ∂μ := by
    refine continuous_of_dominated (bound := fun _ => M) (fun p => ?_) (fun p => ?_)
      (integrable_const _) (Filter.Eventually.of_forall fun w => ?_)
    · exact (Continuous.aestronglyMeasurable (by
        have : Continuous fun w => h p.1 (ζ p.1 w) p.2 :=
          hc.comp (continuous_const.prodMk ((hζ.comp (continuous_const.prodMk continuous_id)).prodMk
            continuous_const))
        exact this))
    · exact Filter.Eventually.of_forall fun w => hbn _ _ _
    · exact hc.comp (continuous_fst.prodMk ((hζ.comp (continuous_fst.prodMk continuous_const)).prodMk
        continuous_snd))
  have c3 : Continuous fun p : ℝ × Phase => ∫ w, h p.1 p.2 (ζ p.1 w) ∂μ := by
    refine continuous_of_dominated (bound := fun _ => M) (fun p => ?_) (fun p => ?_)
      (integrable_const _) (Filter.Eventually.of_forall fun w => ?_)
    · exact (Continuous.aestronglyMeasurable (by
        have : Continuous fun w => h p.1 p.2 (ζ p.1 w) :=
          hc.comp (continuous_const.prodMk (continuous_const.prodMk
            (hζ.comp (continuous_const.prodMk continuous_id))))
        exact this))
    · exact Filter.Eventually.of_forall fun w => hbn _ _ _
    · exact hc.comp (continuous_fst.prodMk (continuous_snd.prodMk
        (hζ.comp (continuous_fst.prodMk continuous_const))))
  have c4i : Continuous fun p : ℝ × Phase => ∫ w', h p.1 (ζ p.1 p.2) (ζ p.1 w') ∂μ := by
    refine continuous_of_dominated (bound := fun _ => M) (fun p => ?_) (fun p => ?_)
      (integrable_const _) (Filter.Eventually.of_forall fun w => ?_)
    · exact (Continuous.aestronglyMeasurable (by
        have : Continuous fun w => h p.1 (ζ p.1 p.2) (ζ p.1 w) :=
          hc.comp (continuous_const.prodMk (continuous_const.prodMk
            (hζ.comp (continuous_const.prodMk continuous_id))))
        exact this))
    · exact Filter.Eventually.of_forall fun w => hbn _ _ _
    · exact hc.comp (continuous_fst.prodMk ((hζ).comp (continuous_id)|>.prodMk
        (hζ.comp (continuous_fst.prodMk continuous_const))))
  have c4 : Continuous fun s : ℝ => ∫ w, ∫ w', h s (ζ s w) (ζ s w') ∂μ ∂μ := by
    refine continuous_of_dominated (bound := fun _ => M) (fun s => ?_) (fun s => ?_)
      (integrable_const _) (Filter.Eventually.of_forall fun w => ?_)
    · exact (c4i.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun w => ?_
      have := norm_integral_le_of_norm_le_const (μ := μ) (f := fun w' => h s (ζ s w) (ζ s w'))
        (C := M) (Filter.Eventually.of_forall fun w' => hbn _ _ _)
      simpa using this
    · exact c4i.comp (continuous_id.prodMk continuous_const)
  unfold Wabs
  refine (((hc.sub ?_).sub ?_).add ?_)
  · exact c2.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  · exact c3.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  · exact c4.comp continuous_fst

/-- `|Wabs| ≤ 4M` for a kernel bounded by `M`. -/
theorem Wabs_abs_le (μ : Measure Phase) [IsProbabilityMeasure μ] (h : ℝ → Phase → Phase → ℝ)
    (ζ : ℝ → Phase → Phase) {M : ℝ} (hb : ∀ s a b, |h s a b| ≤ M) (s : ℝ) (a b : Phase) :
    |Wabs μ h ζ s a b| ≤ 4 * M := by
  have hbn : ∀ s a b, ‖h s a b‖ ≤ M := fun s a b => by simpa [Real.norm_eq_abs] using hb s a b
  have i1 : |∫ w, h s (ζ s w) b ∂μ| ≤ M := by
    have := norm_integral_le_of_norm_le_const (μ := μ) (f := fun w => h s (ζ s w) b) (C := M)
      (Filter.Eventually.of_forall fun w => hbn _ _ _)
    simpa using this
  have i2 : |∫ w, h s a (ζ s w) ∂μ| ≤ M := by
    have := norm_integral_le_of_norm_le_const (μ := μ) (f := fun w => h s a (ζ s w)) (C := M)
      (Filter.Eventually.of_forall fun w => hbn _ _ _)
    simpa using this
  have i3 : |∫ w, ∫ w', h s (ζ s w) (ζ s w') ∂μ ∂μ| ≤ M := by
    have := norm_integral_le_of_norm_le_const (μ := μ)
      (f := fun w => ∫ w', h s (ζ s w) (ζ s w') ∂μ) (C := M)
      (Filter.Eventually.of_forall fun w => by
        have := norm_integral_le_of_norm_le_const (μ := μ) (f := fun w' => h s (ζ s w) (ζ s w'))
          (C := M) (Filter.Eventually.of_forall fun w' => hbn _ _ _)
        simpa using this)
    simpa using this
  have := hb s a b
  unfold Wabs
  rw [abs_le] at *
  constructor <;> linarith [i1.1, i1.2, i2.1, i2.2, i3.1, i3.2, this.1, this.2]

/-- The time-dependent pair function with clamped time, `h^Q_{t + clamp s}`. -/
noncomputable def hhC (c : AvgCtx) (t l : ℝ) (Q : Pos → Pos) (s : ℝ) (a b : Phase) : ℝ :=
  hQ (c.ψ (t + clampT l s)) Q a b

/-- The path with clamped time. -/
noncomputable def zetaC (c : AvgCtx) (t l : ℝ) (s : ℝ) (w : Phase) : Phase :=
  c.pathAt t (clampT l s) w

/-- `hhC` is jointly continuous in `(s, a, b)`. -/
theorem hhC_continuous {c : AvgCtx} {T c' C Ψ ω : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) (hcω : c.ω = ω)
    (adm : c.Admissible T c' C Ψ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) {l : ℝ} (hl0 : 0 ≤ l)
    (hl1 : l ≤ 1) {Q : Pos → Pos} (hQc : Continuous Q) :
    Continuous fun p : ℝ × Phase × Phase => hhC c t l Q p.1 p.2.1 p.2.2 := by
  have hτm : ∀ s, t + clampT l s ∈ Set.Icc (-1 : ℝ) (T + 1) := fun s => by
    have := clampT_mem hl0 s
    exact ⟨by linarith [ht.1, this.1], by linarith [ht.2, this.2]⟩
  have hψc : Continuous fun p : ℝ × Phase => c.ψ (t + clampT l p.1) p.2 :=
    adm.psi.continuousOn.comp_continuous
      ((continuous_const.add ((continuous_clampT l).comp continuous_fst)).prodMk continuous_snd)
      (fun p => ⟨hτm p.1, Set.mem_univ _⟩)
  unfold hhC hQ
  have h1 : Continuous fun p : ℝ × Phase × Phase => c.ψ (t + clampT l p.1) p.2.1 :=
    hψc.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have h2 : Continuous fun p : ℝ × Phase × Phase => c.ψ (t + clampT l p.1) p.2.2 :=
    hψc.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  exact (h1.sub h2).inner (hQc.comp ((continuous_fst.comp (continuous_fst.comp continuous_snd)).sub
    (continuous_fst.comp (continuous_snd.comp continuous_snd))))

/-- The clamped path is jointly continuous in `(s, w)`. -/
theorem zetaC_continuous {c : AvgCtx} {T c' C Ψ ω : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) (hcω : c.ω = ω)
    (adm : c.Admissible T c' C Ψ) (t l : ℝ) :
    Continuous fun p : ℝ × Phase => zetaC c t l p.1 p.2 := by
  unfold zetaC
  exact (AvgCtx.continuous_pathAt_joint hω hcω adm t).comp
    (((continuous_clampT l).comp continuous_fst).prodMk continuous_snd)

/-- `|hhC| ≤ 2ΨB`. -/
theorem hhC_abs_le {c : AvgCtx} {T c' C Ψ : ℝ} (adm : c.Admissible T c' C Ψ) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) T) {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) {Q : Pos → Pos} {B : ℝ}
    (hQb : ∀ x, ‖Q x‖ ≤ B) (s : ℝ) (a b : Phase) :
    |hhC c t l Q s a b| ≤ (Ψ + Ψ) * B := by
  have := clampT_mem hl0 s
  have hmem : t + clampT l s ∈ Set.Icc (-1 : ℝ) (T + 1) :=
    ⟨by linarith [ht.1, this.1], by linarith [ht.2, this.2]⟩
  exact abs_hQ_le _ Q (adm.psi.bound _ hmem) hQb a b

/-- `U^Q_{t+s} = Wabs` on `[0,l]`: the centring measure `μ_{t+s}` is `μ_t` transported along the path (`AvgCtx.map_pathAt`). -/
theorem Ukernel_eq_Wabs {c : AvgCtx} {T c' C Ψ ω : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) (hcω : c.ω = ω)
    (adm : c.Admissible T c' C Ψ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) {l : ℝ} (hl0 : 0 ≤ l)
    (hl1 : l ≤ 1) {Q : Pos → Pos} (hQc : Continuous Q) {s : ℝ} (hs : s ∈ Set.Icc 0 l)
    (a b : Phase) :
    c.Ukernel Q (t + s) a b =
      Wabs (vlasovMeasure c.f t) (hhC c t l Q) (zetaC c t l) s a b := by
  have hω' : c.ω = 1 ∨ c.ω = -1 := by rw [hcω]; simpa using hω
  have htm : t ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hts : t + s ∈ Set.Icc (-1 : ℝ) (T + 1) :=
    ⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.2]⟩
  have hmap := AvgCtx.map_pathAt hω' adm htm hts
  have hcl : clampT l s = s := clampT_of_mem hs
  have hψc : Continuous (c.ψ (t + s)) := (adm.psi.contDiff _ hts).continuous
  have hpc : Continuous (c.pathAt t s) := AvgCtx.continuous_pathAt adm t |> fun _ => by
    exact (AvgCtx.continuous_pathAt_joint hω hcω adm t).comp (continuous_const.prodMk continuous_id)
  have hm : Measurable (fun p : Phase × Phase => hQ (c.ψ (t + s)) Q p.1 p.2) :=
    measurable_hQ _ Q hψc.measurable hQc.measurable
  have hcontr : Continuous fun p : Phase × Phase => hQ (c.ψ (t + s)) Q p.1 p.2 := by
    unfold hQ
    exact ((hψc.comp continuous_fst).sub (hψc.comp continuous_snd)).inner
      (hQc.comp ((continuous_fst.comp continuous_fst).sub (continuous_fst.comp continuous_snd)))
  unfold AvgCtx.Ukernel UQ projFirst projSecond Wabs hhC zetaC
  rw [hcl, ← hmap]
  haveI : IsProbabilityMeasure ((vlasovMeasure c.f t).map (c.pathAt t s)) := by
    rw [hmap]; exact vlasovMeasure_isProbability (adm.bounds _ hts)
  have e1 : ∀ F : Phase → ℝ, AEStronglyMeasurable F ((vlasovMeasure c.f t).map (c.pathAt t s)) →
      ∫ w, F w ∂((vlasovMeasure c.f t).map (c.pathAt t s)) =
        ∫ w, F (c.pathAt t s w) ∂(vlasovMeasure c.f t) := fun F hF =>
    integral_map hpc.aemeasurable hF
  have m1 : AEStronglyMeasurable (fun w => hQ (c.ψ (t + s)) Q w b)
      ((vlasovMeasure c.f t).map (c.pathAt t s)) :=
    (hcontr.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  have m2 : AEStronglyMeasurable (fun w => hQ (c.ψ (t + s)) Q a w)
      ((vlasovMeasure c.f t).map (c.pathAt t s)) :=
    (hcontr.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have m3 : AEStronglyMeasurable (fun w => ∫ w', hQ (c.ψ (t + s)) Q w w'
      ∂((vlasovMeasure c.f t).map (c.pathAt t s)))
      ((vlasovMeasure c.f t).map (c.pathAt t s)) := by
    have := hm.stronglyMeasurable.integral_prod_right'
      (ν := (vlasovMeasure c.f t).map (c.pathAt t s))
    exact this.aestronglyMeasurable
  have e4 : ∀ w, ∫ w', hQ (c.ψ (t + s)) Q (c.pathAt t s w) w'
      ∂((vlasovMeasure c.f t).map (c.pathAt t s)) =
      ∫ w', hQ (c.ψ (t + s)) Q (c.pathAt t s w) (c.pathAt t s w') ∂(vlasovMeasure c.f t) := by
    intro w
    exact e1 (fun w' => hQ (c.ψ (t + s)) Q (c.pathAt t s w) w')
      ((hcontr.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
  rw [e1 _ m1, e1 _ m2, e1 _ m3]
  simp only [e4]

/-- The weighted time integral `∫_0^l w(s) U^Q_{t+s}(z_s, z'_s) ds`. -/
noncomputable def AvgCtx.weighted (c : AvgCtx) (Q : Pos → Pos) (w : ℝ → ℝ) (l t : ℝ)
    (z z' : Phase) : ℝ :=
  ∫ s in (0 : ℝ)..l, w s * c.Ukernel Q (t + s) (c.pathAt t s z) (c.pathAt t s z')

/-- The weighted integral through `Wabs`. -/
theorem weighted_eq {c : AvgCtx} {T c' C Ψ ω : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) (hcω : c.ω = ω)
    (adm : c.Admissible T c' C Ψ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) {l : ℝ} (hl0 : 0 ≤ l)
    (hl1 : l ≤ 1) {Q : Pos → Pos} (hQc : Continuous Q) (w : ℝ → ℝ) (z z' : Phase) :
    c.weighted Q w l t z z' = ∫ s in (0 : ℝ)..l, w s *
      Wabs (vlasovMeasure c.f t) (hhC c t l Q) (zetaC c t l) s (zetaC c t l s z) (zetaC c t l s z') := by
  unfold AvgCtx.weighted
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [Set.uIcc_of_le hl0] at hs
  rw [Ukernel_eq_Wabs hω hcω adm ht hl0 hl1 hQc hs]
  simp only [zetaC, clampT_of_mem hs]

/-- `(z,z') ↦ ∫_0^l w(s) U^Q_{t+s}(z_s,z'_s) ds` is jointly continuous. -/
theorem weighted_continuous {c : AvgCtx} {T c' C Ψ ω : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ))
    (hcω : c.ω = ω) (adm : c.Admissible T c' C Ψ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) {l : ℝ}
    (hl0 : 0 ≤ l) (hl1 : l ≤ 1) {Q : Pos → Pos} (hQc : Continuous Q) {B : ℝ}
    (hQb : ∀ x, ‖Q x‖ ≤ B) {w : ℝ → ℝ} (hw : Continuous w) :
    Continuous fun p : Phase × Phase => c.weighted Q w l t p.1 p.2 := by
  have htm : t ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  haveI := vlasovMeasure_isProbability (adm.bounds t htm)
  have hWc := Wabs_continuous (vlasovMeasure c.f t) (hhC c t l Q) (zetaC c t l)
    (hhC_continuous hω hcω adm ht hl0 hl1 hQc) (zetaC_continuous hω hcω adm t l)
    (hhC_abs_le adm ht hl0 hl1 hQb)
  have hζ := zetaC_continuous hω hcω adm t l
  obtain ⟨F, hF⟩ : ∃ F : Phase × Phase → ℝ → ℝ, F = fun p s => w s *
      Wabs (vlasovMeasure c.f t) (hhC c t l Q) (zetaC c t l) s (zetaC c t l s p.1)
        (zetaC c t l s p.2) := ⟨_, rfl⟩
  have hFc : Continuous (Function.uncurry F) := by
    have h1 : Continuous fun q : (Phase × Phase) × ℝ => w q.2 := hw.comp continuous_snd
    have hmap : Continuous fun q : (Phase × Phase) × ℝ =>
        (q.2, (zetaC c t l q.2 q.1.1, zetaC c t l q.2 q.1.2)) :=
      continuous_snd.prodMk ((hζ.comp (continuous_snd.prodMk
        (continuous_fst.comp continuous_fst))).prodMk
        (hζ.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))))
    have h2 := hWc.comp hmap
    refine (h1.mul h2).congr fun q => ?_
    subst hF
    rfl
  have heq : (fun p : Phase × Phase => c.weighted Q w l t p.1 p.2) =
      fun p => ∫ s in (0 : ℝ)..l, F p s := by
    funext p; rw [hF]; exact weighted_eq hω hcω adm ht hl0 hl1 hQc w p.1 p.2
  rw [heq]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hFc 0 l

/-- `|U^Q_{t+s}| ≤ 8ΨB` (`UQ_abs_le`). -/
theorem Ukernel_abs_le {c : AvgCtx} {T c' C Ψ : ℝ} (adm : c.Admissible T c' C Ψ) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) T) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) {Q : Pos → Pos} {B : ℝ}
    (hQb : ∀ x, ‖Q x‖ ≤ B) (a b : Phase) : |c.Ukernel Q (t + s) a b| ≤ 8 * Ψ * B := by
  have hmem : t + s ∈ Set.Icc (-1 : ℝ) (T + 1) :=
    ⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.2]⟩
  haveI := vlasovMeasure_isProbability (adm.bounds _ hmem)
  exact UQ_abs_le (vlasovMeasure c.f (t + s)) (adm.psi.bound _ hmem) hQb a b

/-- Sup bound of the weighted time integral. -/
theorem weighted_abs_le {c : AvgCtx} {T c' C Ψ : ℝ} (adm : c.Admissible T c' C Ψ) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) T) {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) {Q : Pos → Pos} {B : ℝ}
    (hQb : ∀ x, ‖Q x‖ ≤ B) {w : ℝ → ℝ} (hw : ∀ s ∈ Set.Icc (0 : ℝ) l, |w s| ≤ 1) (z z' : Phase) :
    |c.weighted Q w l t z z'| ≤ 8 * Ψ * B * l := by
  have hΨ : 0 ≤ 8 * Ψ * B := by
    have h0 := (norm_nonneg _).trans (hQb 0)
    have h1 : 0 ≤ Ψ := (norm_nonneg _).trans (adm.psi.bound t ⟨by linarith [ht.1], by linarith [ht.2]⟩ 0)
    positivity
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := l)
    (f := fun s => w s * c.Ukernel Q (t + s) (c.pathAt t s z) (c.pathAt t s z'))
    (C := 8 * Ψ * B) (fun s hs => by
      rw [Set.uIoc_of_le hl0] at hs
      have hs' : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.trans hl1⟩
      rw [Real.norm_eq_abs, abs_mul]
      calc |w s| * |c.Ukernel Q (t + s) (c.pathAt t s z) (c.pathAt t s z')|
          ≤ 1 * (8 * Ψ * B) :=
            mul_le_mul (hw s ⟨hs.1.le, hs.2⟩) (Ukernel_abs_le adm ht hs' hQb _ _) (abs_nonneg _)
              zero_le_one
        _ = _ := one_mul _)
  rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : (0:ℝ) ≤ l - 0)] at this
  unfold AvgCtx.weighted
  simpa [mul_comm] using this

/-- The weighted time integral is symmetric for odd `Q`. -/
theorem weighted_symm {c : AvgCtx} {Q : Pos → Pos} (hQo : ∀ x, Q (-x) = -Q x) (w : ℝ → ℝ)
    (l t : ℝ) (z z' : Phase) : c.weighted Q w l t z z' = c.weighted Q w l t z' z := by
  unfold AvgCtx.weighted AvgCtx.Ukernel
  refine intervalIntegral.integral_congr fun s _ => ?_
  rw [UQ_symm _ _ _ hQo]

/-- The weighted time integral is centred in `z'` against `μ_t` (Fubini and transport of `μ_t` to `μ_{t+s}`). -/
theorem weighted_centred {c : AvgCtx} {T c' C Ψ ω : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ))
    (hcω : c.ω = ω) (adm : c.Admissible T c' C Ψ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) {l : ℝ}
    (hl0 : 0 < l) (hl1 : l ≤ 1) {Q : Pos → Pos} (hQc : Continuous Q) {B : ℝ}
    (hQb : ∀ x, ‖Q x‖ ≤ B) {w : ℝ → ℝ} (hw : Continuous w) (z : Phase) :
    ∫ z', c.weighted Q w l t z z' ∂(vlasovMeasure c.f t) = 0 := by
  have hω' : c.ω = 1 ∨ c.ω = -1 := by rw [hcω]; simpa using hω
  have htm : t ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  haveI := vlasovMeasure_isProbability (adm.bounds t htm)
  set μ := vlasovMeasure c.f t with hμ
  have hWc := Wabs_continuous μ (hhC c t l Q) (zetaC c t l)
    (hhC_continuous hω hcω adm ht hl0.le hl1 hQc) (zetaC_continuous hω hcω adm t l)
    (hhC_abs_le adm ht hl0.le hl1 hQb)
  have hζ := zetaC_continuous hω hcω adm t l
  set M := (Ψ + Ψ) * B
  -- the integrand as a jointly continuous function of `(z', s)`
  obtain ⟨F, hF⟩ : ∃ F : Phase → ℝ → ℝ, F = fun z' s => w (clampT l s) *
      Wabs μ (hhC c t l Q) (zetaC c t l) s (zetaC c t l s z) (zetaC c t l s z') := ⟨_, rfl⟩
  have hFc : Continuous (Function.uncurry F) := by
    have h1 : Continuous fun q : Phase × ℝ => w (clampT l q.2) :=
      hw.comp ((continuous_clampT l).comp continuous_snd)
    have hmap : Continuous fun q : Phase × ℝ =>
        (q.2, (zetaC c t l q.2 z, zetaC c t l q.2 q.1)) :=
      continuous_snd.prodMk ((hζ.comp (continuous_snd.prodMk continuous_const)).prodMk
        (hζ.comp (continuous_snd.prodMk continuous_fst)))
    have h2 := hWc.comp hmap
    refine (h1.mul h2).congr fun q => ?_
    subst hF
    rfl
  have heq : ∀ z', c.weighted Q w l t z z' = ∫ s in Set.Ioc 0 l, F z' s := by
    intro z'
    rw [weighted_eq hω hcω adm ht hl0.le hl1 hQc, intervalIntegral.integral_of_le hl0.le, hF]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    simp only [clampT_of_mem (⟨hs.1.le, hs.2⟩ : s ∈ Set.Icc 0 l), hμ]
  simp_rw [heq]
  -- Fubini
  haveI : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) l)) :=
    ⟨by rw [Measure.restrict_apply_univ]; simp⟩
  obtain ⟨Kw, hKw⟩ : ∃ Kw : ℝ, ∀ s ∈ Set.Icc (0 : ℝ) l, ‖w s‖ ≤ Kw :=
    (isCompact_Icc (a := (0 : ℝ)) (b := l)).exists_bound_of_continuousOn hw.continuousOn
  have hbd : ∀ z' s, ‖Function.uncurry F (z', s)‖ ≤ Kw * (4 * M) := by
    intro z' s
    have h1 := hKw (clampT l s) (clampT_mem hl0.le s)
    have h2 := Wabs_abs_le μ (hhC c t l Q) (zetaC c t l) (hhC_abs_le adm ht hl0.le hl1 hQb) s
      (zetaC c t l s z) (zetaC c t l s z')
    simp only [Function.uncurry, hF, norm_mul, Real.norm_eq_abs]
    have h1' : |w (clampT l s)| ≤ Kw := by simpa using h1
    exact mul_le_mul h1' h2 (abs_nonneg _) ((norm_nonneg _).trans h1)
  have hint : Integrable (Function.uncurry F) (μ.prod (volume.restrict (Set.Ioc (0 : ℝ) l))) :=
    Integrable.of_bound hFc.aestronglyMeasurable (Kw * (4 * M))
      (Filter.Eventually.of_forall fun q => hbd q.1 q.2)
  rw [integral_integral_swap hint]
  have hz : ∀ s ∈ Set.Ioc (0 : ℝ) l, ∫ z', F z' s ∂μ = 0 := by
    intro s hs
    have hsI : s ∈ Set.Icc 0 l := ⟨hs.1.le, hs.2⟩
    have hs1 : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.trans hl1⟩
    have hts : t + s ∈ Set.Icc (-1 : ℝ) (T + 1) :=
      ⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs1.2]⟩
    have hmap := AvgCtx.map_pathAt hω' adm htm hts
    haveI : IsProbabilityMeasure (vlasovMeasure c.f (t + s)) :=
      vlasovMeasure_isProbability (adm.bounds _ hts)
    have hpc : Continuous (c.pathAt t s) :=
      (AvgCtx.continuous_pathAt_joint hω hcω adm t).comp (continuous_const.prodMk continuous_id)
    have hψc : Continuous (c.ψ (t + s)) := (adm.psi.contDiff _ hts).continuous
    have hQmeas := measurable_UQ (vlasovMeasure c.f (t + s)) (c.ψ (t + s)) Q hψc.measurable
      hQc.measurable
    have hFs : ∀ z', F z' s = w s * c.Ukernel Q (t + s) (c.pathAt t s z) (c.pathAt t s z') := by
      intro z'
      simp only [hF, clampT_of_mem hsI]
      rw [Ukernel_eq_Wabs hω hcω adm ht hl0.le hl1 hQc hsI]
      simp only [zetaC, clampT_of_mem hsI, hμ]
    simp_rw [hFs]
    rw [integral_const_mul]
    have : ∫ z', c.Ukernel Q (t + s) (c.pathAt t s z) (c.pathAt t s z') ∂μ = 0 := by
      have e := integral_map (μ := μ) (φ := c.pathAt t s) hpc.aemeasurable
        (f := fun w' => c.Ukernel Q (t + s) (c.pathAt t s z) w')
        ((hQmeas.comp (measurable_prodMk_left (x := c.pathAt t s z))).aestronglyMeasurable.mono_ac
          (by rw [hmap]))
      rw [← e, hmap]
      exact UQ_integral_second (vlasovMeasure c.f (t + s)) (c.ψ (t + s)) Q hψc.measurable
        (adm.psi.bound _ hts) hQc.measurable hQb _
    rw [this, mul_zero]
  rw [setIntegral_congr_fun measurableSet_Ioc hz]
  simp

/-- `z' ↦ ∇_v F(z, z')` is measurable for jointly continuous `F` (`measurable_fderiv_with_param`). -/
theorem measurable_gradV_second {F : Phase → Phase → ℝ}
    (hF : Continuous fun p : Phase × Phase => F p.1 p.2) (z : Phase) :
    Measurable fun z' => gradV F z z' := by
  have hc : Continuous (Function.uncurry fun (z' : Phase) (v : Pos) => F (z.1, v) z') :=
    hF.comp ((continuous_const.prodMk (continuous_snd)).prodMk continuous_fst)
  have h := measurable_fderiv_with_param ℝ hc
  have h2 : Measurable fun p : Phase × Pos => (InnerProductSpace.toDual ℝ Pos).symm
      (fderiv ℝ (fun v : Pos => F (z.1, v) p.1) p.2) :=
    (InnerProductSpace.toDual ℝ Pos).symm.continuous.measurable.comp h
  exact h2.comp (measurable_id.prodMk measurable_const)

/-- `z ↦ ∇_v F(z, z')` is measurable for jointly continuous `F`. -/
theorem measurable_gradV_first {F : Phase → Phase → ℝ}
    (hF : Continuous fun p : Phase × Phase => F p.1 p.2) (z' : Phase) :
    Measurable fun z => gradV F z z' := by
  have hc : Continuous (Function.uncurry fun (x : Pos) (v : Pos) => F (x, v) z') :=
    hF.comp ((continuous_fst.prodMk continuous_snd).prodMk continuous_const)
  have h := measurable_fderiv_with_param ℝ hc
  have h2 : Measurable fun p : Pos × Pos => (InnerProductSpace.toDual ℝ Pos).symm
      (fderiv ℝ (fun v : Pos => F (p.1, v) z') p.2) :=
    (InnerProductSpace.toDual ℝ Pos).symm.continuous.measurable.comp h
  exact h2

/-- `K_ρ` is continuous for `ρ > 0`. -/
theorem maxCutoffKernel_continuous (ω : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    Continuous (maxCutoffKernel ω ρ) := by
  unfold maxCutoffKernel
  have hi : Continuous fun x : Pos => (max ‖x‖ ρ ^ 3)⁻¹ := by
    refine Continuous.inv₀ ((continuous_norm.max continuous_const).pow 3) (fun x => ?_)
    have := lt_of_lt_of_le hρ (le_max_right ‖x‖ ρ); positivity
  exact (continuous_const.mul hi).smul continuous_id

/-- `K^τ` is continuous. -/
theorem Ktau_continuous {χ : ℝ → ℝ} (hχ : IsCutoffProfile χ) {c : AvgCtx} (hc : c.χ = χ) {N : ℕ}
    (hN : 1 ≤ N) : Continuous (c.Ktau N) := by
  have hτ := tauScale_pos hN
  unfold AvgCtx.Ktau
  rw [hc]
  exact (hχ.contDiff.continuous.comp (continuous_norm.div_const _)).smul
    (maxCutoffKernel_continuous c.ω (shortCutoff_pos hN))

/-- `K^τ` is odd. -/
theorem Ktau_odd (c : AvgCtx) (N : ℕ) (x : Pos) : c.Ktau N (-x) = -c.Ktau N x := by
  unfold AvgCtx.Ktau
  rw [norm_neg, maxCutoffKernel_neg, smul_neg]

/-- `P^l` through the weighted time integral. -/
theorem primP_eq (c : AvgCtx) (N : ℕ) (l t : ℝ) (z z' : Phase) :
    c.primP N l t z z' = (N : ℝ)⁻¹ * c.weighted (c.Ktau N) (fun s => 1 - s / l) l t z z' := rfl

/-- `B^l` through the weighted time integral. -/
theorem primB_eq (c : AvgCtx) (N : ℕ) (l t : ℝ) (z z' : Phase) :
    c.primB N l t z z' = ((N : ℝ) * l)⁻¹ * c.weighted (c.Ktau N) (fun _ => 1) l t z z' := by
  unfold AvgCtx.primB AvgCtx.primBQ AvgCtx.weighted
  simp only [one_mul]

/-- Structure of `P^τ`, `B^τ`: jointly measurable, symmetric (`Q` odd, `U^Q` symmetric, the path
map is the same in both variables), centred (`∫ P(z,z') dμ_t(z') = 0`: `z' ↦ z'_s` pushes `μ_t` to
`μ_{t+s}` by `Infra/VP/Transport`, and `U_{t+s}` is centred for `μ_{t+s}`), and the integrand of
`eq:rows` is integrable in each variable (`‖g^τ‖` is measurable as `fderiv` of a jointly continuous
family, `measurable_fderiv_with_param`, and bounded by `gP_crude_bound`).  `P^τ`, `B^τ` are jointly
continuous: the time integrand is `w(s) W(s, z_s, z'_s)` with `W` the doubly centred kernel written
through the transported measure `μ_t` (`Wabs`), continuous by dominated convergence. -/
theorem primPB_struct :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ →
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      (Measurable (Function.uncurry (c.primP N (tauScale N) t)) ∧
        (∀ z z', c.primP N (tauScale N) t z z' = c.primP N (tauScale N) t z' z) ∧
        (∀ z, ∫ z', c.primP N (tauScale N) t z z' ∂(vlasovMeasure c.f t) = 0)) ∧
      (Measurable (Function.uncurry (c.primB N (tauScale N) t)) ∧
        (∀ z z', c.primB N (tauScale N) t z z' = c.primB N (tauScale N) t z' z) ∧
        (∀ z, ∫ z', c.primB N (tauScale N) t z z' ∂(vlasovMeasure c.f t) = 0)) ∧
      (∀ z, Integrable (fun z' => |c.primP N (tauScale N) t z z'| +
          tauScale N * |c.primB N (tauScale N) t z z'| + ‖c.gP N (tauScale N) t z z'‖)
          (vlasovMeasure c.f t)) ∧
      (∀ z', Integrable (fun z => |c.primP N (tauScale N) t z z'| +
          tauScale N * |c.primB N (tauScale N) t z z'| + ‖c.gP N (tauScale N) t z z'‖)
          (vlasovMeasure c.f t)) := by
  intro χ hχ ω hω T hT c' hc' C Ψ
  obtain ⟨κ, N₁, hg⟩ := gP_crude_bound χ hχ ω hω T hT c' hc' C Ψ
  refine ⟨max 1 N₁, ?_⟩
  intro N hN c hc t ht
  obtain ⟨hc1, hc2, adm⟩ := hc
  have hN1 : 1 ≤ N := (le_max_left _ _).trans hN
  have hN2 : N₁ ≤ N := (le_max_right _ _).trans hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hτ := tauScale_pos hN1
  have hτ1 := tauScale_le_one hN1
  have htm : t ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  haveI := vlasovMeasure_isProbability (adm.bounds t htm)
  set l := tauScale N with hl
  have hQc := Ktau_continuous hχ hc1 hN1
  have hQo := Ktau_odd c N
  obtain ⟨hKb, -⟩ := Ktau_bound_lipschitz hχ |>.choose_spec.2 c hc1 ω hω hc2 N hN1
  set B := 1 / shortCutoff N ^ 2 with hB
  have hw1 : Continuous fun s : ℝ => 1 - s / l := continuous_const.sub (continuous_id.div_const _)
  have hw1b : ∀ s ∈ Set.Icc (0 : ℝ) l, |1 - s / l| ≤ 1 := by
    intro s hs
    rw [abs_le]
    have : s / l ≤ 1 := (div_le_one hτ).2 hs.2
    have : 0 ≤ s / l := div_nonneg hs.1 hτ.le
    constructor <;> linarith
  have hwc : ∀ (w : ℝ → ℝ), Continuous w → Continuous fun p : Phase × Phase =>
      c.weighted (c.Ktau N) w l t p.1 p.2 := fun w hw =>
    weighted_continuous hω hc2 adm ht hτ.le hτ1 hQc hKb hw
  have hPc : Continuous fun p : Phase × Phase => c.primP N l t p.1 p.2 := by
    simp_rw [primP_eq]
    exact continuous_const.mul (hwc _ hw1)
  have hBc : Continuous fun p : Phase × Phase => c.primB N l t p.1 p.2 := by
    simp_rw [primB_eq]
    exact continuous_const.mul (hwc _ continuous_const)
  have hPsym : ∀ z z', c.primP N l t z z' = c.primP N l t z' z := by
    intro z z'; rw [primP_eq, primP_eq, weighted_symm hQo]
  have hBsym : ∀ z z', c.primB N l t z z' = c.primB N l t z' z := by
    intro z z'; rw [primB_eq, primB_eq, weighted_symm hQo]
  have hPcen : ∀ z, ∫ z', c.primP N l t z z' ∂(vlasovMeasure c.f t) = 0 := by
    intro z
    simp_rw [primP_eq]
    rw [integral_const_mul, weighted_centred hω hc2 adm ht hτ hτ1 hQc hKb hw1 z, mul_zero]
  have hBcen : ∀ z, ∫ z', c.primB N l t z z' ∂(vlasovMeasure c.f t) = 0 := by
    intro z
    simp_rw [primB_eq]
    rw [integral_const_mul, weighted_centred hω hc2 adm ht hτ hτ1 hQc hKb continuous_const z,
      mul_zero]
  -- bounds
  have hPb : ∀ z z', |c.primP N l t z z'| ≤ (N : ℝ)⁻¹ * (8 * Ψ * B * l) := by
    intro z z'
    rw [primP_eq, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (weighted_abs_le adm ht hτ.le hτ1 hKb hw1b z z') (by positivity)
  have hBb : ∀ z z', |c.primB N l t z z'| ≤ ((N : ℝ) * l)⁻¹ * (8 * Ψ * B * l) := by
    intro z z'
    rw [primB_eq, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (weighted_abs_le adm ht hτ.le hτ1 hKb
      (fun s _ => by simp) z z') (by positivity)
  have hgb := hg N hN2 c ⟨hc1, hc2, adm⟩ t ht l (Or.inr rfl)
  refine ⟨⟨hPc.measurable, hPsym, hPcen⟩, ⟨hBc.measurable, hBsym, hBcen⟩, ?_, ?_⟩
  · intro z
    have hP : Measurable fun z' => c.primP N l t z z' :=
      (hPc.comp (continuous_const.prodMk continuous_id)).measurable
    have hBm : Measurable fun z' => c.primB N l t z z' :=
      (hBc.comp (continuous_const.prodMk continuous_id)).measurable
    have hG : Measurable fun z' => c.gP N l t z z' :=
      measurable_gradV_second hPc z
    refine Integrable.add (Integrable.add ?_ ?_) ?_
    · exact Integrable.of_bound hP.abs.aestronglyMeasurable _
        (Filter.Eventually.of_forall fun z' => by
          rw [Real.norm_eq_abs, abs_abs]; exact hPb z z')
    · exact (Integrable.of_bound hBm.abs.aestronglyMeasurable _
        (Filter.Eventually.of_forall fun z' => by
          rw [Real.norm_eq_abs, abs_abs]; exact hBb z z')).const_mul _
    · exact Integrable.of_bound hG.norm.aestronglyMeasurable _
        (Filter.Eventually.of_forall fun z' => by rw [norm_norm]; exact hgb z z')
  · intro z'
    have hP : Measurable fun z => c.primP N l t z z' :=
      (hPc.comp (continuous_id.prodMk continuous_const)).measurable
    have hBm : Measurable fun z => c.primB N l t z z' :=
      (hBc.comp (continuous_id.prodMk continuous_const)).measurable
    have hG : Measurable fun z => c.gP N l t z z' :=
      measurable_gradV_first hPc z'
    refine Integrable.add (Integrable.add ?_ ?_) ?_
    · exact Integrable.of_bound hP.abs.aestronglyMeasurable _
        (Filter.Eventually.of_forall fun z => by
          rw [Real.norm_eq_abs, abs_abs]; exact hPb z z')
    · exact (Integrable.of_bound hBm.abs.aestronglyMeasurable _
        (Filter.Eventually.of_forall fun z => by
          rw [Real.norm_eq_abs, abs_abs]; exact hBb z z')).const_mul _
    · exact Integrable.of_bound hG.norm.aestronglyMeasurable _
        (Filter.Eventually.of_forall fun z => by rw [norm_norm]; exact hgb z z')


/-- Structure and bounds of `U^{K_ε - K^τ}`: measurable, symmetric, centred, row/column `L¹` norms
`≲ 1`, row `L²` norm squared `≲ 1/τ`, sup `≲ τ⁻²`.  Hint: `|h^Q(z,z')| ≤ 2|Ψ| ‖Q(x - x')‖`,
`‖K_ε - K^τ‖ ≤ |x|⁻² 1_{|x| ≥ τ}`; `∫ |x - y|⁻² 1_{|x-y| ≥ τ} dμ(y) ≲ ∫_{|w| ≤ 1} |w|⁻² (density
`≤ C₀`) dw + 1 ≲ 1`, `∫ |x-y|⁻⁴ 1_{|x-y| ≥ τ} dμ(y) ≲ 1/τ`; the projections in `UQ` obey the
same bounds. -/
theorem U_facts :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∃ CU : ℝ, 0 < CU ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ →
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      let H := UQ (vlasovMeasure c.f t) (c.ψ t)
        (fun x => maxCutoffKernel c.ω (shortCutoff N) x - c.Ktau N x)
      Measurable (Function.uncurry H) ∧ (∀ z z', H z z' = H z' z) ∧
      (∀ z, ∫ z', H z z' ∂(vlasovMeasure c.f t) = 0) ∧
      (∀ z, ∫ z', |H z z'| ∂(vlasovMeasure c.f t) ≤ CU) ∧
      (∀ z', ∫ z, |H z z'| ∂(vlasovMeasure c.f t) ≤ CU) ∧
      (∀ z, ∫ z', H z z' ^ 2 ∂(vlasovMeasure c.f t) ≤ CU / tauScale N) ∧
      (∀ z z', |H z z'| ≤ CU / tauScale N ^ 2) := by
  intro χ hχ ω hω T hT c' hc' C Ψ
  obtain ⟨C₁, hC₁, hU⟩ := UQ_bounds (C := C) hc'
  refine ⟨C₁ * (1 + |Ψ|) ^ 2 + 8 * |Ψ| + 1, by positivity, 1, ?_⟩
  intro N hN c hc t ht
  obtain ⟨hc1, hc2, adm⟩ := hc
  have hmem : t ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hb := adm.bounds t hmem
  haveI := vlasovMeasure_isProbability hb
  have hτ := tauScale_pos hN
  have hτ1 := tauScale_le_one hN
  obtain ⟨hQc, hQo, hQ0, hQ1, hQb⟩ := Qhi_facts hχ hc1 hω hc2 hN
  have hψc : Continuous (c.ψ t) := (adm.psi.contDiff t hmem).continuous
  have hψb := adm.psi.bound t hmem
  have hΨ : 0 ≤ Ψ := (norm_nonneg _).trans (hψb 0)
  have hQ0' : ∀ x : Pos, ‖x‖ ≤ tauScale N → (fun x => maxCutoffKernel c.ω (shortCutoff N) x - c.Ktau N x) x = 0 :=
    hQ0
  show Measurable (Function.uncurry (UQ (vlasovMeasure c.f t) (c.ψ t) (c.Qhi N))) ∧ _
  obtain ⟨u1, u2, u3⟩ := hU c.ω c.f t hb (c.ψ t) hψc.measurable hψb (c.Qhi N) (tauScale N) hτ hτ1
    hQc.measurable hQ0 hQ1 hQo
  have hτ2 : 1 ≤ 1 / tauScale N ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have hτ3 : 1 ≤ 1 / tauScale N := by
    rw [le_div_iff₀ hτ]; linarith
  refine ⟨measurable_UQ _ _ _ hψc.measurable hQc.measurable, fun z z' => UQ_symm _ _ _ hQo z z',
    fun z => UQ_integral_second _ _ _ hψc.measurable hψb hQc.measurable hQb z, fun z => ?_,
    fun z' => ?_, fun z => ?_, fun z z' => ?_⟩
  · refine (u1 z).trans ?_
    have h1 : (1 + Ψ) ≤ (1 + |Ψ|) ^ 2 := by
      have := le_abs_self Ψ; nlinarith [abs_nonneg Ψ]
    have := mul_le_mul_of_nonneg_left h1 hC₁
    nlinarith [abs_nonneg Ψ]
  · refine (u2 z').trans ?_
    have h1 : (1 + Ψ) ≤ (1 + |Ψ|) ^ 2 := by
      have := le_abs_self Ψ; nlinarith [abs_nonneg Ψ]
    have := mul_le_mul_of_nonneg_left h1 hC₁
    nlinarith [abs_nonneg Ψ]
  · refine (u3 z).trans ?_
    refine div_le_div_of_nonneg_right ?_ hτ.le
    have h1 : (1 + Ψ) ^ 2 ≤ (1 + |Ψ|) ^ 2 := by
      have := le_abs_self Ψ
      exact pow_le_pow_left₀ (by linarith) (by linarith) 2
    have := mul_le_mul_of_nonneg_left h1 hC₁
    nlinarith [abs_nonneg Ψ]
  · have := UQ_abs_le (vlasovMeasure c.f t) hψb hQb (z) (z')
    refine this.trans ?_
    rw [div_eq_mul_inv]
    have : 8 * Ψ ≤ C₁ * (1 + |Ψ|) ^ 2 + 8 * |Ψ| + 1 := by
      have := le_abs_self Ψ
      nlinarith [mul_nonneg hC₁ (sq_nonneg (1 + |Ψ|))]
    exact mul_le_mul_of_nonneg_right this (by positivity)



/-- Scaled kernel `k W` satisfies the bounds of `eq:glz` from `L¹`, `L²`, sup bounds of `W`. -/
theorem glz_scaled (μ : Measure Phase) [IsProbabilityMeasure μ] (W : Phase → Phase → ℝ)
    (mW : Measurable (Function.uncurry W)) (sW : ∀ z z', W z z' = W z' z)
    (cW : ∀ z, ∫ z', W z z' ∂μ = 0) (k : ℝ) (hk : 0 ≤ k) {A R S : ℝ} (hA0 : 0 ≤ A)
    (hR0 : 0 ≤ R) (hS0 : 0 ≤ S)
    (hA : ∀ z, k * ∫ z', |W z z'| ∂μ ≤ A) (hA' : ∀ z', k * ∫ z, |W z z'| ∂μ ≤ A)
    (hR : ∀ z, k ^ 2 * ∫ z', W z z' ^ 2 ∂μ ≤ R) (hS : ∀ z z', k * |W z z'| ≤ S) :
    GLZBounds μ (fun z z' => k * W z z') (Real.sqrt R) A (Real.sqrt R) S := by
  have hm : Measurable (Function.uncurry fun z z' => k * W z z') :=
    (measurable_const.mul mW : Measurable fun p : Phase × Phase => k * W p.1 p.2)
  obtain ⟨n1, n2, n3, n4⟩ := glz_norms_of_bounds μ (fun z z' => k * W z z') hm hA0
    (fun z => by
      have : ∫ z', |k * W z z'| ∂μ = k * ∫ z', |W z z'| ∂μ := by
        simp_rw [abs_mul, abs_of_nonneg hk]; exact integral_const_mul _ _
      rw [this]; exact hA z)
    (fun z' => by
      have : ∫ z, |k * W z z'| ∂μ = k * ∫ z, |W z z'| ∂μ := by
        simp_rw [abs_mul, abs_of_nonneg hk]; exact integral_const_mul _ _
      rw [this]; exact hA' z')
    (fun z => by
      have : ∫ z', (k * W z z') ^ 2 ∂μ = k ^ 2 * ∫ z', W z z' ^ 2 ∂μ := by
        simp_rw [mul_pow]; exact integral_const_mul _ _
      rw [this]; exact hR z)
    (fun z z' => by rw [abs_mul, abs_of_nonneg hk]; exact hS z z')
  refine ⟨hm, fun z z' => by simp only [sW z z'], fun z => ?_, Real.sqrt_nonneg _, hA0,
    Real.sqrt_nonneg _, hS0, n1, n2, n3, n4⟩
  show ∫ z', k * W z z' ∂μ = 0
  rw [integral_const_mul, cW z, mul_zero]

/-- Transfer of the combined `L¹`/`L²` bounds of `eq:rows` to the two summands. -/
theorem rows_transfer {α : Type*} [MeasurableSpace α] (μ : Measure α) (u v g : α → ℝ)
    (hu0 : ∀ x, 0 ≤ u x) (hv0 : ∀ x, 0 ≤ v x) (hg0 : ∀ x, 0 ≤ g x)
    (hG : Integrable (fun x => u x + v x + g x) μ) (hsq : Integrable (fun x => (u x + v x) ^ 2) μ)
    (N Λ₁ Λ₂ : ℝ) (hN : 0 ≤ N) (h1 : N * ∫ x, (u x + v x + g x) ∂μ ≤ Λ₁)
    (h2 : N ^ 2 * ∫ x, (u x + v x) ^ 2 ∂μ ≤ Λ₂) :
    N * ∫ x, u x ∂μ ≤ Λ₁ ∧ N * ∫ x, v x ∂μ ≤ Λ₁ ∧ N ^ 2 * ∫ x, u x ^ 2 ∂μ ≤ Λ₂ ∧
      N ^ 2 * ∫ x, v x ^ 2 ∂μ ≤ Λ₂ := by
  have m1 : ∀ w : α → ℝ, (∀ x, 0 ≤ w x) → (∀ x, w x ≤ u x + v x + g x) →
      N * ∫ x, w x ∂μ ≤ Λ₁ := fun w hw0 hw =>
    (mul_le_mul_of_nonneg_left (integral_mono_of_nonneg (Filter.Eventually.of_forall hw0) hG
      (Filter.Eventually.of_forall hw)) hN).trans h1
  have m2 : ∀ w : α → ℝ, (∀ x, 0 ≤ w x) → (∀ x, w x ≤ (u x + v x) ^ 2) →
      N ^ 2 * ∫ x, w x ∂μ ≤ Λ₂ := fun w hw0 hw =>
    (mul_le_mul_of_nonneg_left (integral_mono_of_nonneg (Filter.Eventually.of_forall hw0) hsq
      (Filter.Eventually.of_forall hw)) (by positivity)).trans h2
  refine ⟨m1 u hu0 fun x => by linarith [hv0 x, hg0 x], m1 v hv0 fun x => by linarith [hu0 x, hg0 x],
    m2 _ (fun x => sq_nonneg _) fun x => ?_, m2 _ (fun x => sq_nonneg _) fun x => ?_⟩
  · nlinarith [hu0 x, hv0 x]
  · nlinarith [hu0 x, hv0 x]


/-- Sections of a jointly measurable kernel are measurable (row). -/
theorem meas_row (F : Phase → Phase → ℝ) (h : Measurable (Function.uncurry F)) (z : Phase) :
    Measurable (fun z' => F z z') :=
  h.comp (measurable_const.prodMk measurable_id)

/-- Sections of a jointly measurable kernel are measurable (column). -/
theorem meas_col (F : Phase → Phase → ℝ) (h : Measurable (Function.uncurry F)) (z' : Phase) :
    Measurable (fun z => F z z') :=
  h.comp (measurable_id.prodMk measurable_const)

/-- `GLZBounds` data of `N P^τ/τ` and `N B^τ` (from `rows_bound`, `primPB_sup`, `primPB_struct`). -/
theorem pairs_data_PB :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∃ M κ C' : ℝ, 0 ≤ M ∧ 0 ≤ C' ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ c : AvgCtx,
    c.Fits χ ω T c' C Ψ → ∀ t ∈ Set.Icc (0 : ℝ) T,
      GLZBounds (vlasovMeasure c.f t) (fun z z' => (N : ℝ) / tauScale N * c.primP N (tauScale N) t z z')
        (Real.sqrt (M * Real.log N ^ κ / tauScale N)) (M * Real.log N ^ κ * tauScale N)
        (Real.sqrt (M * Real.log N ^ κ / tauScale N)) (C' / (tauScale N * shortCutoff N)) ∧
      GLZBounds (vlasovMeasure c.f t) (fun z z' => (N : ℝ) * c.primB N (tauScale N) t z z')
        (Real.sqrt (M * Real.log N ^ κ / tauScale N)) (M * Real.log N ^ κ * tauScale N)
        (Real.sqrt (M * Real.log N ^ κ / tauScale N)) (C' / (tauScale N * shortCutoff N)) := by
  intro χ hχ ω hω T hT c' hc' C Ψ
  obtain ⟨C₅, κ, N₅, h5⟩ := rows_bound χ hχ ω hω T hT c' hc' C Ψ
  obtain ⟨C', N', hsup⟩ := primPB_sup χ hχ ω hω T hT c' hc' C Ψ
  obtain ⟨Ns, hst⟩ := primPB_struct χ hχ ω hω T hT c' hc' C Ψ
  refine ⟨|C₅|, κ, |C'|, abs_nonneg _, abs_nonneg _, max 3 (max N₅ (max N' Ns)), ?_⟩
  intro N hN c hc t ht
  simp only [max_le_iff] at hN
  obtain ⟨hN3, hN5, hN', hNs⟩ := hN
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hmem : t ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hprob : IsProbabilityMeasure (vlasovMeasure c.f t) :=
    vlasovMeasure_isProbability (hc.2.2.bounds t hmem)
  have hτ := tauScale_pos hN1
  have hε := shortCutoff_pos hN1
  have hτ1 := tauScale_le_one hN1
  have hlog0 : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN1)
  have hLL : 0 ≤ Real.log N ^ κ := Real.rpow_nonneg hlog0 _
  set LL := Real.log N ^ κ with hLLdef
  set τ := tauScale N with hτdef
  have hrow := h5 N hN5 c hc t ht τ (Or.inr rfl)
  obtain ⟨hmP, hsP, hcP⟩ := (hst N hNs c hc t ht).1
  obtain ⟨hmB, hsB, hcB⟩ := (hst N hNs c hc t ht).2.1
  have hintR := (hst N hNs c hc t ht).2.2.1
  have hintC := (hst N hNs c hc t ht).2.2.2
  have hsupN := hsup N hN' c hc t ht
  have hC₅ : C₅ * LL * (τ * τ) ≤ |C₅| * LL * (τ * τ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hLL) (by positivity)
  have hC₅' : C₅ * LL * τ ≤ |C₅| * LL * τ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hLL) hτ.le
  -- measurability / boundedness of the squares
  have hbdd : ∀ z z', |c.primP N τ t z z'| + τ * |c.primB N τ t z z'| ≤ |C'| / shortCutoff N / N := by
    intro z z'
    have := hsupN z z'
    rw [le_div_iff₀ hNpos]
    calc _ ≤ C' / shortCutoff N := by linarith
      _ ≤ |C'| / shortCutoff N := div_le_div_of_nonneg_right (le_abs_self _) hε.le
  have hsqint_row : ∀ z, Integrable (fun z' => (|c.primP N τ t z z'| +
      τ * |c.primB N τ t z z'|) ^ 2) (vlasovMeasure c.f t) := by
    intro z
    have mP' : Measurable fun z' => c.primP N τ t z z' :=
      meas_row _ hmP z
    have mB' : Measurable fun z' => c.primB N τ t z z' :=
      meas_row _ hmB z
    refine Integrable.of_bound (((mP'.abs).add (mB'.abs.const_mul τ)).pow_const 2).aestronglyMeasurable
      ((|C'| / shortCutoff N / N) ^ 2) (Filter.Eventually.of_forall fun z' => ?_)
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (by
      rw [abs_of_nonneg (by positivity)]; exact hbdd z z') 2
  have hsqint_col : ∀ z', Integrable (fun z => (|c.primP N τ t z z'| +
      τ * |c.primB N τ t z z'|) ^ 2) (vlasovMeasure c.f t) := by
    intro z'
    have mP' : Measurable fun z => c.primP N τ t z z' :=
      meas_col _ hmP z'
    have mB' : Measurable fun z => c.primB N τ t z z' :=
      meas_col _ hmB z'
    refine Integrable.of_bound (((mP'.abs).add (mB'.abs.const_mul τ)).pow_const 2).aestronglyMeasurable
      ((|C'| / shortCutoff N / N) ^ 2) (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (by
      rw [abs_of_nonneg (by positivity)]; exact hbdd z z') 2
  -- transferred bounds
  have trow := fun z => rows_transfer (vlasovMeasure c.f t)
    (fun z' => |c.primP N τ t z z'|) (fun z' => τ * |c.primB N τ t z z'|)
    (fun z' => ‖c.gP N τ t z z'‖) (fun _ => abs_nonneg _) (fun _ => by positivity)
    (fun _ => norm_nonneg _) (hintR z) (hsqint_row z) N (|C₅| * LL * (τ * τ)) (|C₅| * LL * τ)
    hNpos.le ((hrow.1 z).trans hC₅) ((hrow.2.2.1 z).trans hC₅')
  have tcol := fun z' => rows_transfer (vlasovMeasure c.f t)
    (fun z => |c.primP N τ t z z'|) (fun z => τ * |c.primB N τ t z z'|)
    (fun z => ‖c.gP N τ t z z'‖) (fun _ => abs_nonneg _) (fun _ => by positivity)
    (fun _ => norm_nonneg _) (hintC z') (hsqint_col z') N (|C₅| * LL * (τ * τ)) (|C₅| * LL * τ)
    hNpos.le ((hrow.2.1 z').trans hC₅) ((hrow.2.2.2 z').trans hC₅')
  have hA0 : 0 ≤ |C₅| * LL * τ := by positivity
  have hR0 : 0 ≤ |C₅| * LL / τ := by positivity
  have hS0 : 0 ≤ |C'| / (τ * shortCutoff N) := by positivity
  have hτne : τ ≠ 0 := hτ.ne'
  -- the identity `N/τ * (τ * M) = N * M`-type conversions are handled inline
  refine ⟨glz_scaled _ _ hmP hsP hcP ((N : ℝ) / τ) (by positivity) hA0 hR0 hS0 ?_ ?_ ?_ ?_,
    glz_scaled _ _ hmB hsB hcB (N : ℝ) hNpos.le hA0 hR0 hS0 ?_ ?_ ?_ ?_⟩
  · intro z
    have h := (trow z).1
    calc (N : ℝ) / τ * ∫ z', |c.primP N τ t z z'| ∂(vlasovMeasure c.f t) =
        (N * ∫ z', |c.primP N τ t z z'| ∂(vlasovMeasure c.f t)) / τ := by ring
      _ ≤ (|C₅| * LL * (τ * τ)) / τ := div_le_div_of_nonneg_right h hτ.le
      _ = _ := by field_simp
  · intro z'
    have h := (tcol z').1
    calc (N : ℝ) / τ * ∫ z, |c.primP N τ t z z'| ∂(vlasovMeasure c.f t) =
        (N * ∫ z, |c.primP N τ t z z'| ∂(vlasovMeasure c.f t)) / τ := by ring
      _ ≤ (|C₅| * LL * (τ * τ)) / τ := div_le_div_of_nonneg_right h hτ.le
      _ = _ := by field_simp
  · intro z
    have h := (trow z).2.2.1
    calc ((N : ℝ) / τ) ^ 2 * ∫ z', c.primP N τ t z z' ^ 2 ∂(vlasovMeasure c.f t) =
        (N ^ 2 * ∫ z', |c.primP N τ t z z'| ^ 2 ∂(vlasovMeasure c.f t)) / τ ^ 2 := by
          simp_rw [sq_abs]; ring
      _ ≤ (|C₅| * LL * τ) / τ ^ 2 := div_le_div_of_nonneg_right h (by positivity)
      _ = _ := by field_simp
  · intro z z'
    have := hsupN z z'
    calc (N : ℝ) / τ * |c.primP N τ t z z'| = (N * |c.primP N τ t z z'|) / τ := by ring
      _ ≤ (C' / shortCutoff N) / τ := by
          refine div_le_div_of_nonneg_right ?_ hτ.le
          nlinarith [mul_nonneg hNpos.le (mul_nonneg hτ.le (abs_nonneg (c.primB N τ t z z'))),
            mul_nonneg hNpos.le (abs_nonneg (c.primP N τ t z z'))]
      _ ≤ |C'| / shortCutoff N / τ := by
          refine div_le_div_of_nonneg_right ?_ hτ.le
          exact div_le_div_of_nonneg_right (le_abs_self _) hε.le
      _ = _ := by field_simp
  · intro z
    have h := (trow z).2.1
    have e : (N : ℝ) * ∫ z', |c.primB N τ t z z'| ∂(vlasovMeasure c.f t) =
        (N * ∫ z', τ * |c.primB N τ t z z'| ∂(vlasovMeasure c.f t)) / τ := by
      rw [integral_const_mul]; field_simp
    rw [e]
    calc _ ≤ (|C₅| * LL * (τ * τ)) / τ := div_le_div_of_nonneg_right h hτ.le
      _ = _ := by field_simp
  · intro z'
    have h := (tcol z').2.1
    have e : (N : ℝ) * ∫ z, |c.primB N τ t z z'| ∂(vlasovMeasure c.f t) =
        (N * ∫ z, τ * |c.primB N τ t z z'| ∂(vlasovMeasure c.f t)) / τ := by
      rw [integral_const_mul]; field_simp
    rw [e]
    calc _ ≤ (|C₅| * LL * (τ * τ)) / τ := div_le_div_of_nonneg_right h hτ.le
      _ = _ := by field_simp
  · intro z
    have h := (trow z).2.2.2
    have e : (N : ℝ) ^ 2 * ∫ z', c.primB N τ t z z' ^ 2 ∂(vlasovMeasure c.f t) =
        (N ^ 2 * ∫ z', (τ * |c.primB N τ t z z'|) ^ 2 ∂(vlasovMeasure c.f t)) / τ ^ 2 := by
      simp_rw [mul_pow, sq_abs]; rw [integral_const_mul]; field_simp
    rw [e]
    calc _ ≤ (|C₅| * LL * τ) / τ ^ 2 := div_le_div_of_nonneg_right h (by positivity)
      _ = _ := by field_simp
  · intro z z'
    have := hsupN z z'
    calc (N : ℝ) * |c.primB N τ t z z'| = (N * (τ * |c.primB N τ t z z'|)) / τ := by field_simp
      _ ≤ (C' / shortCutoff N) / τ := by
          refine div_le_div_of_nonneg_right ?_ hτ.le
          nlinarith [mul_nonneg hNpos.le (abs_nonneg (c.primP N τ t z z'))]
      _ ≤ |C'| / shortCutoff N / τ := by
          refine div_le_div_of_nonneg_right ?_ hτ.le
          exact div_le_div_of_nonneg_right (le_abs_self _) hε.le
      _ = _ := by field_simp


/-- `x^q ≤ e^{-q}` when `0 ≤ x ≤ e^{-1}`. -/
theorem rpow_le_exp_neg {x q : ℝ} (hx : 0 ≤ x) (hxe : x ≤ Real.exp (-1)) (hq : 0 ≤ q) :
    x ^ q ≤ Real.exp (-q) := by
  calc x ^ q ≤ (Real.exp (-1)) ^ q := Real.rpow_le_rpow hx hxe hq
    _ = Real.exp (-q) := by rw [← Real.exp_mul]; ring_nf

/-- `1 ≤ p`. -/
theorem one_le_pScale {N : ℕ} (hN : 1 ≤ N) : 1 ≤ pScale N :=
  Real.one_le_rpow (by exact_mod_cast hN) (by norm_num)

/-- **`eq:pairs`** (A.S4.6; R4.4.6; Q9). -/
theorem pairs_bound :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∃ C₆ : ℝ, ∀ A : ℝ, 1 ≤ A →
      (∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ →
        ∀ t ∈ Set.Icc (0 : ℝ) T,
          ParamExceptional A N (vlasovMeasure c.f t)
            {Z | C₆ * A * pScale N <
              (N : ℝ)⁻¹ * |pairwiseSum (UQ (vlasovMeasure c.f t) (c.ψ t)
                (fun x => maxCutoffKernel c.ω (shortCutoff N) x - c.Ktau N x)) Z|}) ∧
      ∀ δ : ℝ, 0 < δ → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ →
        ∀ t ∈ Set.Icc (0 : ℝ) T,
          ParamExceptional A N (vlasovMeasure c.f t)
            {Z | δ * pScale N <
              |pairwiseSum (c.primP N (tauScale N) t) Z| + |pairwiseSum (c.primB N (tauScale N) t) Z|} := by
  intro χ hχ ω hω T hT c' hc' C Ψ
  obtain ⟨Cg, hCg, hglz⟩ := glz_tail
  obtain ⟨CU, hCU, NU, hU⟩ := U_facts χ hχ ω hω T hT c' hc' C Ψ
  obtain ⟨M, κ, C', hM, hC', NPB, hPB⟩ := pairs_data_PB χ hχ ω hω T hT c' hc' C Ψ
  refine ⟨8 * Real.exp 1 * Cg * CU, fun A hA => ⟨?_, ?_⟩⟩
  · obtain ⟨Na, ha⟩ := arith_U Cg CU A hCg hCU hA
    refine ⟨max 3 (max NU Na), fun N hN c hc t ht => ?_⟩
    simp only [max_le_iff] at hN
    obtain ⟨hN3, hNU, hNa⟩ := hN
    have hN1 : 1 ≤ N := by omega
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
    have hmem : t ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hprob : IsProbabilityMeasure (vlasovMeasure c.f t) :=
      vlasovMeasure_isProbability (hc.2.2.bounds t hmem)
    have hτ := tauScale_pos hN1
    have hp1 := one_le_pScale hN1
    have hp : 0 < pScale N := by linarith
    obtain ⟨hm, hs, hcen, hA1, hA2, hR, hS⟩ := hU N hNU c hc t ht
    obtain ⟨n1, n2, n3, n4⟩ := glz_norms_of_bounds (vlasovMeasure c.f t) _ hm hCU.le hA1 hA2 hR hS
    have hq : 2 ≤ 2 * A * pScale N := by nlinarith
    have hu : 0 < (8 * Real.exp 1 * Cg * CU) * A * pScale N := by positivity
    have htail := hglz (vlasovMeasure c.f t) _ hm hs hcen (a := Real.sqrt (CU / tauScale N))
      (b := CU) (c := Real.sqrt (CU / tauScale N)) (d := CU / tauScale N ^ 2)
      (Real.sqrt_nonneg _) hCU.le (Real.sqrt_nonneg _) (by positivity) n1 n2 n3 n4 N hN1
      (2 * A * pScale N) hq _ hu
    unfold ParamExceptional
    refine (measure_mono ?_).trans (htail.trans ?_)
    · intro Z hZ
      simp only [Set.mem_ofPred_eq] at hZ ⊢
      unfold pairwiseSum at hZ
      rw [abs_mul, abs_of_pos (inv_pos.2 hNpos)]
      exact hZ.le
    · refine ENNReal.ofReal_le_ofReal ?_
      have hE := ha N hNa
      have hE0 : 0 ≤ Cg * (Real.sqrt (2 * A * pScale N) * Real.sqrt (CU / tauScale N) +
          (2 * A * pScale N) * CU +
          (2 * A * pScale N) ^ (3 / 2 : ℝ) / Real.sqrt N * Real.sqrt (CU / tauScale N) +
          (2 * A * pScale N) ^ 2 / N * (CU / tauScale N ^ 2)) /
          ((8 * Real.exp 1 * Cg * CU) * A * pScale N) := by positivity
      refine (rpow_le_exp_neg hE0 hE (by positivity)).trans ?_
      apply Real.exp_le_exp.2
      nlinarith [mul_pos (by linarith : (0:ℝ) < A) hp]
  · intro δ hδ
    obtain ⟨Nb, hb⟩ := arith_PB Cg M κ C' δ A hCg hM hC' hδ hA
    refine ⟨max 3 (max NPB Nb), fun N hN c hc t ht => ?_⟩
    simp only [max_le_iff] at hN
    obtain ⟨hN3, hNP, hNb⟩ := hN
    have hN1 : 1 ≤ N := by omega
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
    have hmem : t ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hprob : IsProbabilityMeasure (vlasovMeasure c.f t) :=
      vlasovMeasure_isProbability (hc.2.2.bounds t hmem)
    have hτ := tauScale_pos hN1
    have hτ1 := tauScale_le_one hN1
    have hp1 := one_le_pScale hN1
    have hp : 0 < pScale N := by linarith
    obtain ⟨F1, F2⟩ := hPB N hNP c hc t ht
    have hq : 2 ≤ 2 * A * pScale N := by nlinarith
    have hu : 0 < δ * pScale N / 2 := by positivity
    have hE := hb N hNb
    have hE0 : 0 ≤ Cg * (Real.sqrt (2 * A * pScale N) *
        Real.sqrt (M * Real.log N ^ κ / tauScale N) +
        (2 * A * pScale N) * (M * Real.log N ^ κ * tauScale N) +
        (2 * A * pScale N) ^ (3 / 2 : ℝ) / Real.sqrt N *
          Real.sqrt (M * Real.log N ^ κ / tauScale N) +
        (2 * A * pScale N) ^ 2 / N * (C' / (tauScale N * shortCutoff N))) /
        (δ * pScale N / 2) := by
      have hlog : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN1)
      have : 0 ≤ Real.log N ^ κ := Real.rpow_nonneg hlog _
      have hε := shortCutoff_pos hN1
      positivity
    have hexp : ∀ x, 0 ≤ x → x ≤ Real.exp (-1) →
        ENNReal.ofReal (x ^ (2 * A * pScale N)) ≤ ENNReal.ofReal (Real.exp (-(2 * A * pScale N))) :=
      fun x h0 h1 => ENNReal.ofReal_le_ofReal (rpow_le_exp_neg h0 h1 (by positivity))
    obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11⟩ := F1
    obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11⟩ := F2
    have tP := hglz (vlasovMeasure c.f t) _ m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 N hN1
      (2 * A * pScale N) hq _ hu
    have tB := hglz (vlasovMeasure c.f t) _ k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 N hN1
      (2 * A * pScale N) hq _ hu
    have hAp : 1 ≤ A * pScale N := by nlinarith
    have hexp1 : Real.exp (-(A * pScale N)) ≤ 1 / 2 := by
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by
        have := Real.add_one_le_exp (1 : ℝ); linarith
      have h3 : Real.exp (-(A * pScale N)) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
      have h4 : Real.exp (-1) = (Real.exp 1)⁻¹ := Real.exp_neg 1
      have : (Real.exp 1)⁻¹ ≤ 1 / 2 := by
        rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) h2
      linarith
    have hsplit : Real.exp (-(2 * A * pScale N)) + Real.exp (-(2 * A * pScale N)) ≤
        Real.exp (-(A * pScale N)) := by
      have e : Real.exp (-(2 * A * pScale N)) =
          Real.exp (-(A * pScale N)) * Real.exp (-(A * pScale N)) := by
        rw [← Real.exp_add]; ring_nf
      rw [e]
      have : 0 ≤ Real.exp (-(A * pScale N)) := (Real.exp_pos _).le
      nlinarith
    unfold ParamExceptional
    have hsub : {Z : Fin N → Phase | δ * pScale N <
        |pairwiseSum (c.primP N (tauScale N) t) Z| + |pairwiseSum (c.primB N (tauScale N) t) Z|} ⊆
        {Z | δ * pScale N / 2 ≤ |(N : ℝ)⁻¹ * ∑ i, ∑ j ∈ Finset.Ioi i,
            (fun z z' => (N : ℝ) / tauScale N * c.primP N (tauScale N) t z z') (Z i) (Z j)|} ∪
        {Z | δ * pScale N / 2 ≤ |(N : ℝ)⁻¹ * ∑ i, ∑ j ∈ Finset.Ioi i,
            (fun z z' => (N : ℝ) * c.primB N (tauScale N) t z z') (Z i) (Z j)|} := by
      intro Z hZ
      simp only [Set.mem_ofPred_eq, Set.mem_union] at hZ ⊢
      unfold pairwiseSum at hZ
      have eP : (N : ℝ)⁻¹ * ∑ i, ∑ j ∈ Finset.Ioi i,
          (fun z z' => (N : ℝ) / tauScale N * c.primP N (tauScale N) t z z') (Z i) (Z j) =
          (∑ i, ∑ j ∈ Finset.Ioi i, c.primP N (tauScale N) t (Z i) (Z j)) / tauScale N := by
        simp only [← Finset.mul_sum]
        field_simp
      have eB : (N : ℝ)⁻¹ * ∑ i, ∑ j ∈ Finset.Ioi i,
          (fun z z' => (N : ℝ) * c.primB N (tauScale N) t z z') (Z i) (Z j) =
          ∑ i, ∑ j ∈ Finset.Ioi i, c.primB N (tauScale N) t (Z i) (Z j) := by
        simp only [← Finset.mul_sum]
        field_simp
      rw [eP, eB]
      by_contra hcon
      push_neg at hcon
      obtain ⟨c1, c2⟩ := hcon
      rw [abs_div, abs_of_pos hτ] at c1
      have : |∑ i, ∑ j ∈ Finset.Ioi i, c.primP N (tauScale N) t (Z i) (Z j)| ≤
          |∑ i, ∑ j ∈ Finset.Ioi i, c.primP N (tauScale N) t (Z i) (Z j)| / tauScale N := by
        rw [le_div_iff₀ hτ]
        nlinarith [abs_nonneg (∑ i, ∑ j ∈ Finset.Ioi i, c.primP N (tauScale N) t (Z i) (Z j))]
      linarith
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    refine (add_le_add tP tB).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have b1 := rpow_le_exp_neg hE0 hE (show 0 ≤ 2 * A * pScale N by positivity)
    linarith

end CoulombCutoff
