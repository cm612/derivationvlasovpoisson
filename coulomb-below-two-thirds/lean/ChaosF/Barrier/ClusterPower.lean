module

public import ChaosF.MathlibImports
public import ChaosF.Barrier.Defs
public import ChaosF.Barrier.ClusterMono

/-! # Section 13, helper for `tail_barrier_of` / `gaussian_barrier_of`: `ClusterScales` for the power scales

`p N = N^a`, `ε N = N^{-β}` (`coreRadius β`), `μ N = N^b`, `R N = N^{-γ}`, with `γ = (2-b)/3`.
Every field is an eventual identity `N^e (log N)^k` for `N ≥ 1`, so each limit is `cm_rpow_log_tendsto`.
Helpers prefixed `cp_`. -/

@[expose] public section

namespace ChaosF.BarrierProofs

open MeasureTheory Set Filter Topology

theorem cp_sqrt_rpow {x : ℝ} (hx : 0 ≤ x) (y : ℝ) : Real.sqrt (x ^ y) = x ^ (y / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx]
  congr 1
  ring

theorem cp_pow_rpow {x : ℝ} (hx : 0 ≤ x) (s : ℝ) (n : ℕ) : (x ^ s) ^ n = x ^ (s * n) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]

theorem cp_pow2 {x : ℝ} (hx : 0 ≤ x) (s : ℝ) : (x ^ s) ^ 2 = x ^ (s * 2) := by
  rw [cp_pow_rpow hx]
  norm_num

theorem cp_pow3 {x : ℝ} (hx : 0 ≤ x) (s : ℝ) : (x ^ s) ^ 3 = x ^ (s * 3) := by
  rw [cp_pow_rpow hx]
  norm_num

theorem cp_ratio {N : ℕ} (hN : 1 ≤ N) (b β : ℝ) :
    (N : ℝ) ^ b / ((N : ℝ) * (N : ℝ) ^ (-β)) = (N : ℝ) ^ (b + β - 1) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  rw [Real.rpow_sub hN0, Real.rpow_add hN0, Real.rpow_neg hN0.le, Real.rpow_one]
  field_simp

theorem cp_S {N : ℕ} (hN : 1 ≤ N) (b β : ℝ) :
    Real.sqrt ((N : ℝ) ^ b / ((N : ℝ) * (N : ℝ) ^ (-β))) = (N : ℝ) ^ ((b + β - 1) / 2) := by
  rw [cp_ratio hN, cp_sqrt_rpow (by positivity)]

theorem cp_eS {N : ℕ} (hN : 1 ≤ N) (b β : ℝ) :
    (N : ℝ) ^ (-β) / Real.sqrt ((N : ℝ) ^ b / ((N : ℝ) * (N : ℝ) ^ (-β)))
      = (N : ℝ) ^ (-(β + (b + β - 1) / 2)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  rw [cp_S hN, ← Real.rpow_sub hN0]
  congr 1
  ring

theorem cp_tendsto_zero {f : ℕ → ℝ} {e : ℝ} (he : e < 0) (k : ℕ)
    (hf : ∀ N : ℕ, 1 ≤ N → f N = (N : ℝ) ^ e * Real.log N ^ k) : Tendsto f atTop (𝓝 0) := by
  refine (cm_rpow_log_tendsto e he k).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  exact (hf N hN).symm

theorem cp_tendsto_top {f : ℕ → ℝ} {e : ℝ} (he : 0 < e) (hf : ∀ N : ℕ, 1 ≤ N → f N = (N : ℝ) ^ e) :
    Tendsto f atTop atTop := by
  refine ((tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  exact (hf N hN).symm

/-- `ClusterScales` for the power scales, from exponent inequalities. -/
theorem cp_scales (θ : ℕ) (hθ : θ = 1 ∨ θ = 2) (a β b γ : ℝ) (ha : 0 < a) (hβ : 1 / 2 ≤ β) (hb : 0 ≤ b)
    (hγ : γ = (2 - b) / 3) (hgain : b + (θ : ℝ) * ((b + β - 1) / 2) = a)
    (hspeed : 0 < b + β - 1) (hbm : b - 1 < 0) (hγ3 : 1 / 3 ≤ γ)
    (hcost : 1 - (β + (b + β - 1) / 2) - a < 0)
    (hdrift : γ - (β + (b + β - 1) / 2) < 0)
    (haf : -2 * (β + (b + β - 1) / 2) - 2 / 3 + 3 * γ < 0)
    (han : -2 * (β + (b + β - 1) / 2) + b - 1 / 3 + γ < 0)
    (hes1 : -(β + (b + β - 1) / 2) - 2 / 3 + 2 * γ < 0)
    (hes2 : -(β + (b + β - 1) / 2) + b - 1 / 3 < 0) :
    ClusterScales θ (fun N : ℕ => ((max N 1 : ℕ) : ℝ) ^ a) (coreRadius β)
      (fun N : ℕ => (N : ℝ) ^ b) (fun N : ℕ => (N : ℝ) ^ (-γ)) := by
  have hNle : ∀ N : ℕ, 1 ≤ N → (1 : ℝ) ≤ N := fun N hN => by exact_mod_cast hN
  have hNpos : ∀ N : ℕ, 1 ≤ N → (0 : ℝ) < N := fun N hN => by linarith [hNle N hN]
  have hmax : ∀ N : ℕ, 1 ≤ N → max N 1 = N := fun N hN => max_eq_left hN
  refine
    { p_pos := ?_, eps_pos := ?_, mu_one := ?_, R_pos := ?_, R_le := ?_, gain := ?_, speed := ?_,
      mu_small := ?_, eps_small := ?_, R_small := ?_, cost := ?_, drift := ?_, accel_far := ?_,
      accel_near := ?_, exterior_speed := ?_ }
  · intro N
    exact Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < max N 1 by omega)) a
  · intro N hN
    exact Real.rpow_pos_of_pos (hNpos N hN) _
  · intro N hN
    exact Real.one_le_rpow (hNle N hN) hb
  · intro N hN
    exact Real.rpow_pos_of_pos (hNpos N hN) _
  · intro N hN
    exact Real.rpow_le_rpow_of_exponent_le (hNle N hN) (by linarith)
  · refine ⟨1, one_pos, fun N hN => ?_⟩
    have key : (N : ℝ) ^ b * (Real.sqrt ((N : ℝ) ^ b / ((N : ℝ) * (N : ℝ) ^ (-β)))) ^ θ = (N : ℝ) ^ a := by
      rw [cp_S hN, cp_pow_rpow (hNpos N hN).le, ← Real.rpow_add (hNpos N hN)]
      congr 1
      linear_combination hgain
    show 1 * ((max N 1 : ℕ) : ℝ) ^ a ≤ (N : ℝ) ^ b * (Real.sqrt ((N : ℝ) ^ b / ((N : ℝ) * (N : ℝ) ^ (-β)))) ^ θ
    rw [hmax N hN, one_mul]
    exact key.symm.le
  · apply cp_tendsto_top hspeed
    intro N hN
    exact cp_ratio hN b β
  · refine cp_tendsto_zero (e := b - 1) (k := 0) hbm (fun N hN => ?_)
    show (N : ℝ) ^ b / (N : ℝ) = (N : ℝ) ^ (b - 1) * Real.log N ^ 0
    rw [pow_zero, mul_one, Real.rpow_sub_one (hNpos N hN).ne']
  · refine cp_tendsto_zero (e := -β + 1 / 3) (k := 0) (by linarith) (fun N hN => ?_)
    show (N : ℝ) ^ (-β) * (N : ℝ) ^ (1 / 3 : ℝ) = (N : ℝ) ^ (-β + 1 / 3) * Real.log N ^ 0
    rw [pow_zero, mul_one, Real.rpow_add (hNpos N hN)]
  · refine cp_tendsto_zero (e := 1 + -γ * 3) (k := 0) (by linarith) (fun N hN => ?_)
    show (N : ℝ) * ((N : ℝ) ^ (-γ)) ^ 3 = (N : ℝ) ^ (1 + -γ * 3) * Real.log N ^ 0
    rw [pow_zero, mul_one, Real.rpow_add (hNpos N hN), Real.rpow_one, cp_pow3 (hNpos N hN).le]
  · rcases hθ with rfl | rfl
    · refine cp_tendsto_zero (e := 1 - (β + (b + β - 1) / 2) - a) (k := 0) hcost (fun N hN => ?_)
      show (N : ℝ) * ((N : ℝ) ^ (-β) / Real.sqrt ((N : ℝ) ^ b / ((N : ℝ) * (N : ℝ) ^ (-β))))
          * (Real.log N ^ 2) ^ (1 - 1) / ((max N 1 : ℕ) : ℝ) ^ a
          = (N : ℝ) ^ (1 - (β + (b + β - 1) / 2) - a) * Real.log N ^ 0
      rw [cp_eS hN, hmax N hN]
      have h1 : (N : ℝ) * (N : ℝ) ^ (-(β + (b + β - 1) / 2))
          = (N : ℝ) ^ (1 + -(β + (b + β - 1) / 2)) := by
        rw [Real.rpow_add (hNpos N hN), Real.rpow_one]
      simp only [Nat.sub_self, pow_zero, mul_one]
      rw [h1, ← Real.rpow_sub (hNpos N hN)]
      congr 1
    · refine cp_tendsto_zero (e := 1 - (β + (b + β - 1) / 2) - a) (k := 2) hcost (fun N hN => ?_)
      show (N : ℝ) * ((N : ℝ) ^ (-β) / Real.sqrt ((N : ℝ) ^ b / ((N : ℝ) * (N : ℝ) ^ (-β))))
          * (Real.log N ^ 2) ^ (2 - 1) / ((max N 1 : ℕ) : ℝ) ^ a
          = (N : ℝ) ^ (1 - (β + (b + β - 1) / 2) - a) * Real.log N ^ 2
      rw [cp_eS hN, hmax N hN]
      have h1 : (N : ℝ) * (N : ℝ) ^ (-(β + (b + β - 1) / 2))
          = (N : ℝ) ^ (1 + -(β + (b + β - 1) / 2)) := by
        rw [Real.rpow_add (hNpos N hN), Real.rpow_one]
      simp only [show (2 : ℕ) - 1 = 1 from rfl, pow_one]
      rw [h1, mul_div_right_comm, ← Real.rpow_sub (hNpos N hN)]
      congr 2
  · refine cp_tendsto_zero (e := -(β + (b + β - 1) / 2) - -γ) (k := 2) (by linarith) (fun N hN => ?_)
    show (N : ℝ) ^ (-β) / Real.sqrt ((N : ℝ) ^ b / ((N : ℝ) * (N : ℝ) ^ (-β))) * Real.log N ^ 2 / (N : ℝ) ^ (-γ)
      = (N : ℝ) ^ (-(β + (b + β - 1) / 2) - -γ) * Real.log N ^ 2
    rw [cp_eS hN, mul_div_right_comm, Real.rpow_sub (hNpos N hN)]
  · refine cp_tendsto_zero (e := -(β + (b + β - 1) / 2) * 2 + -(2 / 3) - -γ * 3) (k := 0)
      (by linarith) (fun N hN => ?_)
    show ((N : ℝ) ^ (-β) / Real.sqrt ((N : ℝ) ^ b / ((N : ℝ) * (N : ℝ) ^ (-β)))) ^ 2 * (N : ℝ) ^ (-(2 / 3 : ℝ))
        / ((N : ℝ) ^ (-γ)) ^ 3
      = (N : ℝ) ^ (-(β + (b + β - 1) / 2) * 2 + -(2 / 3) - -γ * 3) * Real.log N ^ 0
    rw [cp_eS hN, cp_pow2 (hNpos N hN).le, cp_pow3 (hNpos N hN).le, ← Real.rpow_add (hNpos N hN),
      ← Real.rpow_sub (hNpos N hN), pow_zero, mul_one]
  · refine cp_tendsto_zero (e := -(β + (b + β - 1) / 2) * 2 + b + -(1 / 3) - -γ) (k := 0)
      (by linarith) (fun N hN => ?_)
    show ((N : ℝ) ^ (-β) / Real.sqrt ((N : ℝ) ^ b / ((N : ℝ) * (N : ℝ) ^ (-β)))) ^ 2 * (N : ℝ) ^ b
        * (N : ℝ) ^ (-(1 / 3 : ℝ)) / (N : ℝ) ^ (-γ)
      = (N : ℝ) ^ (-(β + (b + β - 1) / 2) * 2 + b + -(1 / 3) - -γ) * Real.log N ^ 0
    rw [cp_eS hN, cp_pow2 (hNpos N hN).le, ← Real.rpow_add (hNpos N hN), ← Real.rpow_add (hNpos N hN),
      ← Real.rpow_sub (hNpos N hN), pow_zero, mul_one]
  · have h1 : Tendsto (fun N : ℕ => (N : ℝ) ^ (-(β + (b + β - 1) / 2) + -(2 / 3) - -γ * 2) * Real.log N ^ 0)
        atTop (𝓝 0) := cm_rpow_log_tendsto _ (by linarith) 0
    have h2 : Tendsto (fun N : ℕ => (N : ℝ) ^ (-(β + (b + β - 1) / 2) + b + -(1 / 3)) * Real.log N ^ 0)
        atTop (𝓝 0) := cm_rpow_log_tendsto _ (by linarith) 0
    have h := h1.add h2
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have e1 : (N : ℝ) ^ (-β) / Real.sqrt ((N : ℝ) ^ b / ((N : ℝ) * (N : ℝ) ^ (-β))) *
        ((N : ℝ) ^ (-(2 / 3 : ℝ)) / ((N : ℝ) ^ (-γ)) ^ 2)
        = (N : ℝ) ^ (-(β + (b + β - 1) / 2) + -(2 / 3) - -γ * 2) := by
      rw [cp_eS hN, cp_pow2 (hNpos N hN).le, ← Real.rpow_sub (hNpos N hN), ← Real.rpow_add (hNpos N hN)]
      congr 1
      ring
    have e2 : (N : ℝ) ^ (-β) / Real.sqrt ((N : ℝ) ^ b / ((N : ℝ) * (N : ℝ) ^ (-β))) *
        ((N : ℝ) ^ b * (N : ℝ) ^ (-(1 / 3 : ℝ)))
        = (N : ℝ) ^ (-(β + (b + β - 1) / 2) + b + -(1 / 3)) := by
      rw [cp_eS hN, ← Real.rpow_add (hNpos N hN), ← Real.rpow_add (hNpos N hN)]
      congr 1
      ring
    show (N : ℝ) ^ (-(β + (b + β - 1) / 2) + -(2 / 3) - -γ * 2) * Real.log N ^ 0
        + (N : ℝ) ^ (-(β + (b + β - 1) / 2) + b + -(1 / 3)) * Real.log N ^ 0
      = (N : ℝ) ^ (-β) / Real.sqrt ((N : ℝ) ^ b / ((N : ℝ) * (N : ℝ) ^ (-β))) *
          ((N : ℝ) ^ (-(2 / 3 : ℝ)) / ((N : ℝ) ^ (-γ)) ^ 2 + (N : ℝ) ^ b * (N : ℝ) ^ (-(1 / 3 : ℝ)))
    rw [mul_add, e1, e2]
    simp only [pow_zero, mul_one]

/-- Theta = 1: `b = (2a+1-β)/3`, `γ = (2-b)/3`, for `β ≤ 1 + 2a`. -/
theorem cp_scales_one (a β : ℝ) (ha : 0 < a) (ha1 : a < 1) (hβ : 1 / 2 ≤ β) (hab : 1 < a + β)
    (hβa : β ≤ 1 + 2 * a) :
    ClusterScales 1 (fun N : ℕ => ((max N 1 : ℕ) : ℝ) ^ a) (coreRadius β)
      (fun N : ℕ => (N : ℝ) ^ ((2 * a + 1 - β) / 3)) (fun N : ℕ => (N : ℝ) ^ (-((2 - (2 * a + 1 - β) / 3) / 3))) :=
  cp_scales 1 (Or.inl rfl) a β ((2 * a + 1 - β) / 3) ((2 - (2 * a + 1 - β) / 3) / 3) ha hβ (by linarith)
    rfl (by push_cast; ring) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith)

/-- Theta = 2: `b = (a+1-β)/2`, `γ = (2-b)/3`, for `β ≤ 1 + a`. -/
theorem cp_scales_two (a β : ℝ) (ha : 0 < a) (ha1 : a < 1) (hβ : 1 / 2 ≤ β) (hab : 1 < a + β)
    (hβa : β ≤ 1 + a) :
    ClusterScales 2 (fun N : ℕ => ((max N 1 : ℕ) : ℝ) ^ a) (coreRadius β)
      (fun N : ℕ => (N : ℝ) ^ ((a + 1 - β) / 2)) (fun N : ℕ => (N : ℝ) ^ (-((2 - (a + 1 - β) / 2) / 3))) :=
  cp_scales 2 (Or.inr rfl) a β ((a + 1 - β) / 2) ((2 - (a + 1 - β) / 2) / 3) ha hβ (by linarith)
    rfl (by push_cast; ring) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith)

end ChaosF.BarrierProofs
