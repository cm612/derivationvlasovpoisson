module

public import ChaosF.MathlibImports
public import ChaosF.Barrier.ClusterTailMain
public import ChaosF.Barrier.PairTailMain
public import ChaosF.Barrier.ProbCluster
public import ChaosF.Barrier.LaunchData
public import ChaosF.Barrier.Label
public import ChaosF.Barrier.Flow.Assembly
public import ChaosF.Barrier.Flow.Kernel
public import ChaosF.Barrier.ClusterMono
public import ChaosF.Barrier.ClusterPower
public import ChaosF.Barrier.PairTailTime
public import ChaosF.Barrier.ClosePairUncut

/-! # Section 13, B7: `tail_barrier_of` and `gaussian_barrier_of`, the two tail theorems for general data.

Case `β ≤ 1 + 2a` (resp. `β ≤ 1 + a`): the cluster bound `cluster_tail_of` with the power scales of `ClusterPower.lean`.
Case `1 + 2a < β` (resp. `1 + a < β`): the single-pair bound `pair_tail_of`.  Helpers prefixed `tb_`. -/

@[expose] public section

namespace ChaosF.BarrierProofs

open MeasureTheory Set Filter Topology
open ChaosF

/-! ## Hypotheses of the general lemmas -/

theorem tb_flow (σ : ℝ) (hσ : 0 < σ) (hσ' : σ < 1) (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (ε : ℕ → ℝ)
    (hε : ∀ N, 0 ≤ ε N) :
    ∀ N : ℕ, 1 ≤ N →
      MeasurableSet (General.goodInitial (N := N) (barrierForce σ ζ (ε N))) ∧
      volume (General.goodInitial (N := N) (barrierForce σ ζ (ε N)))ᶜ = 0 ∧
      (∀ Z : Config N, Z ∈ General.goodInitial (barrierForce σ ζ (ε N)) →
        ∃! γ, General.IsEntire (barrierForce σ ζ (ε N)) Z γ) ∧
      Measurable (fun q : ℝ × Config N => General.flow (barrierForce σ ζ (ε N)) q.1 q.2) ∧
      (∀ s t (Z : Config N), General.flow (barrierForce σ ζ (ε N)) s
        (General.flow (barrierForce σ ζ (ε N)) t Z) = General.flow (barrierForce σ ζ (ε N)) (s + t) Z) ∧
      ∀ t, MeasurePreserving (General.flow (N := N) (barrierForce σ ζ (ε N)) t) volume volume :=
  fun N hN => bf_flow_general _
    (bf_barrierForce_of_formula (barrierForce σ ζ (ε N)) σ hσ hσ' ζ hζ (ε N) (hε N) (fun _ => rfl)) N hN

theorem tb_hpos_c {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad C c f) :
    ∀ t ∈ Icc 0 T, ∀ z, 0 < f t z := by
  intro t ht z
  apply hf.positive t
  exact ⟨by linarith [ht.1, hf.pad_pos], by linarith [ht.2, hf.pad_pos]⟩

theorem tb_hpos_t {γ T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ThermalData γ T pad C c f) :
    ∀ t ∈ Icc 0 T, ∀ z, 0 < f t z := by
  intro t ht z
  apply hf.positive t
  exact ⟨by linarith [ht.1, hf.pad_pos], by linarith [ht.2, hf.pad_pos]⟩

/-! ## Exponent bounds for the cluster tail -/

theorem tb_N2R3 {N : ℕ} (hN : 1 ≤ N) (b γ : ℝ) (hγ : 3 * γ = 2 - b) :
    (N : ℝ) ^ 2 * ((N : ℝ) ^ (-γ)) ^ 3 = (N : ℝ) ^ b := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  rw [cp_pow3 hN0.le, ← Real.rpow_natCast ((N : ℝ)) 2, ← Real.rpow_add hN0]
  congr 1
  push_cast
  linarith

theorem tb_abs_log {N : ℕ} (hN : 1 ≤ N) (β : ℝ) (hβ : 0 ≤ β) :
    |Real.log (coreRadius β N)| = β * Real.log N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hL : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  unfold coreRadius
  rw [Real.log_rpow hN0, abs_of_nonpos (by nlinarith)]
  ring

theorem tb_exp_bound {N : ℕ} (hN : 3 ≤ N) (C β b γ : ℝ) (hC : 0 < C) (hβ : 0 ≤ β) (hb : 0 ≤ b)
    (hγ : 3 * γ = 2 - b) :
    C * (1 + (N : ℝ) ^ b * (Real.log N + |Real.log (coreRadius β N)|) + (N : ℝ) ^ 2 * ((N : ℝ) ^ (-γ)) ^ 3)
      ≤ C * (3 + β) * (N : ℝ) ^ b * Real.log N := by
  have hN1 : 1 ≤ N := by omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hL : 1 ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le hN0]
    linarith [Real.exp_one_lt_three]
  have hu : 1 ≤ (N : ℝ) ^ b := Real.one_le_rpow (by exact_mod_cast hN1) hb
  rw [tb_abs_log hN1 β hβ, tb_N2R3 hN1 b γ hγ]
  have h1 : 1 ≤ (N : ℝ) ^ b * Real.log N := by nlinarith
  have h2 : (N : ℝ) ^ b ≤ (N : ℝ) ^ b * Real.log N := by nlinarith
  have h3 : 0 ≤ β * ((N : ℝ) ^ b * Real.log N) := mul_nonneg hβ (by nlinarith)
  have key : 1 + (N : ℝ) ^ b * (Real.log N + β * Real.log N) + (N : ℝ) ^ b
      ≤ (3 + β) * (N : ℝ) ^ b * Real.log N := by
    nlinarith
  calc C * (1 + (N : ℝ) ^ b * (Real.log N + β * Real.log N) + (N : ℝ) ^ b)
      ≤ C * ((3 + β) * (N : ℝ) ^ b * Real.log N) := mul_le_mul_of_nonneg_left key hC.le
    _ = C * (3 + β) * (N : ℝ) ^ b * Real.log N := by ring

/-- The cluster exponent `b` is `< a` gives a linear-in-`N^a` bound. -/
theorem tb_linear (a b C κ : ℝ) (ha : 0 < a) (hba : b < a) (hC : 0 < C) (hκ : 0 < κ) :
    ∃ N₂ : ℕ, ∀ N : ℕ, N₂ ≤ N → C * (N : ℝ) ^ b * Real.log N ≤ κ * (N : ℝ) ^ a := by
  have h := (cm_rpow_log_tendsto (b - a) (by linarith) 1).const_mul C
  have hev := h.eventually (Iio_mem_nhds (show C * 0 < κ by rw [mul_zero]; exact hκ))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 hev
  refine ⟨max N₂ 1, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hN2 : N₂ ≤ N := le_trans (le_max_left _ _) hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hX := hN₂ N hN2
  have hqpos : (0 : ℝ) < (N : ℝ) ^ a := Real.rpow_pos_of_pos hN0 a
  have hid : C * (N : ℝ) ^ b * Real.log N = (N : ℝ) ^ a * (C * ((N : ℝ) ^ (b - a) * Real.log N ^ 1)) := by
    rw [Real.rpow_sub hN0, pow_one]
    field_simp
  rw [hid]
  have := mul_le_mul_of_nonneg_left hX.le hqpos.le
  linarith

/-! ## The power-law times -/

/-- Strictly decreasing power time `K N^e`, `K > 0`, `e < 0`, is a `TimesToZero`. -/
theorem tb_ttz_power (K e : ℝ) (hK : 0 < K) (he : e < 0) :
    TimesToZero (fun N : ℕ => K * (N : ℝ) ^ e) := by
  refine ⟨fun N hN => ?_, ?_, ?_⟩
  · have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    exact mul_pos hK (Real.rpow_pos_of_pos hN0 _)
  · intro x hx y hy hxy
    have hx1 : 1 ≤ x := Set.mem_Ici.1 hx
    have hx0 : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
    have hxy' : (x : ℝ) < y := by exact_mod_cast hxy
    exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_neg hx0 hxy' he) hK
  · have h := (cm_rpow_log_tendsto e he 0).const_mul K
    simp only [pow_zero, mul_one, mul_zero] at h
    exact h

/-- Pair time for `P = (N^a)^2`: `c₀ (c₂/(N P))^{3/2} √N = c₀ c₂ √c₂ N^{-(1+3a)}`. -/
theorem tb_time_one (c₀ c₂ a : ℝ) (hc₂ : 0 < c₂) (N : ℕ) (hN : 1 ≤ N) :
    c₀ * (c₂ / ((N : ℝ) * ((N : ℝ) ^ a) ^ 2)) ^ (3 / 2 : ℝ) * Real.sqrt N
      = c₀ * c₂ * Real.sqrt c₂ * (N : ℝ) ^ (-(1 + a * 3)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hq : (0 : ℝ) < (N : ℝ) ^ a := Real.rpow_pos_of_pos hN0 a
  have h := pt_time_eq c₂ N (((N : ℝ) ^ a) ^ 2) hc₂.le hN0 (by positivity)
  have e : c₀ * (c₂ / ((N : ℝ) * ((N : ℝ) ^ a) ^ 2)) ^ (3 / 2 : ℝ) * Real.sqrt N
      = c₀ * ((c₂ / ((N : ℝ) * ((N : ℝ) ^ a) ^ 2)) ^ (3 / 2 : ℝ) * Real.sqrt N) := by ring
  have e2 : (N : ℝ) ^ (-(1 + a * 3)) = ((N : ℝ) * ((N : ℝ) ^ a) ^ 3)⁻¹ := by
    rw [Real.rpow_neg hN0.le, Real.rpow_add hN0, Real.rpow_one, cp_pow3 hN0.le]
  rw [e, h, Real.sqrt_div hc₂.le, Real.sqrt_sq hq.le, e2]
  have hN' : (N : ℝ) ≠ 0 := hN0.ne'
  have hq' : (N : ℝ) ^ a ≠ 0 := hq.ne'
  field_simp

/-- Pair time for `P = N^a`: `c₀ (c₂/(N P))^{3/2} √N = c₀ c₂ √c₂ N^{-(1+3a/2)}`. -/
theorem tb_time_two (c₀ c₂ a : ℝ) (hc₂ : 0 < c₂) (N : ℕ) (hN : 1 ≤ N) :
    c₀ * (c₂ / ((N : ℝ) * (N : ℝ) ^ a)) ^ (3 / 2 : ℝ) * Real.sqrt N
      = c₀ * c₂ * Real.sqrt c₂ * (N : ℝ) ^ (-(1 + a * 3 / 2)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hq : (0 : ℝ) < (N : ℝ) ^ a := Real.rpow_pos_of_pos hN0 a
  have h := pt_time_eq c₂ N ((N : ℝ) ^ a) hc₂.le hN0 hq
  have e : c₀ * (c₂ / ((N : ℝ) * (N : ℝ) ^ a)) ^ (3 / 2 : ℝ) * Real.sqrt N
      = c₀ * ((c₂ / ((N : ℝ) * (N : ℝ) ^ a)) ^ (3 / 2 : ℝ) * Real.sqrt N) := by ring
  have e2 : (N : ℝ) ^ (-(1 + a * 3 / 2)) = ((N : ℝ) * (N : ℝ) ^ a * (N : ℝ) ^ (a / 2))⁻¹ := by
    rw [Real.rpow_neg hN0.le, show (1 + a * 3 / 2) = 1 + a + a / 2 by ring, Real.rpow_add hN0,
      Real.rpow_add hN0, Real.rpow_one]
  rw [e, h, Real.sqrt_div hc₂.le, cp_sqrt_rpow hN0.le a, e2]
  have hN' : (N : ℝ) ≠ 0 := hN0.ne'
  have hq' : (N : ℝ) ^ a ≠ 0 := hq.ne'
  have hh : (N : ℝ) ^ (a / 2) ≠ 0 := (Real.rpow_pos_of_pos hN0 _).ne'
  field_simp

/-! ## The exponential beats a power -/

theorem tb_exp_tail (a κ c : ℝ) (ha : 0 < a) (hκ : 0 < κ) (hc : 0 < c) :
    ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N →
      Real.exp (-(κ * (N : ℝ) ^ a)) ≤ c * (N : ℝ)⁻¹ * ((N : ℝ) ^ a) ^ (-6 : ℤ) := by
  set s : ℝ := (1 + a * 6) / a with hs
  have hF : Tendsto (fun x : ℝ => x ^ s * Real.exp (-κ * x)) atTop (𝓝 0) :=
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s κ hκ
  have hqT : Tendsto (fun N : ℕ => (N : ℝ) ^ a) atTop atTop :=
    (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  have hev := (hF.comp hqT).eventually (Iio_mem_nhds hc)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 hev
  refine ⟨max N₁ 1, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hNN : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have h := hN₁ N hNN
  simp only [Function.comp_def] at h
  rw [neg_mul] at h
  have hq : (0 : ℝ) < (N : ℝ) ^ a := Real.rpow_pos_of_pos hN0 a
  have hI : ((N : ℝ) ^ a) ^ s = (N : ℝ) * ((N : ℝ) ^ a) ^ 6 := by
    rw [← Real.rpow_mul hN0.le, show a * s = 1 + a * 6 by rw [hs]; field_simp, Real.rpow_add hN0,
      Real.rpow_one, cp_pow_rpow hN0.le a 6]
    norm_num
  rw [hI] at h
  have hpos : (0 : ℝ) < (N : ℝ) * ((N : ℝ) ^ a) ^ 6 := by positivity
  have hz6 : ((N : ℝ) ^ a) ^ (-6 : ℤ) = (((N : ℝ) ^ a) ^ 6)⁻¹ := by
    rw [← zpow_natCast, ← zpow_neg]
    norm_num
  rw [hz6]
  have e : c * (N : ℝ)⁻¹ * (((N : ℝ) ^ a) ^ 6)⁻¹ = c / ((N : ℝ) * ((N : ℝ) ^ a) ^ 6) := by
    field_simp
  rw [e, le_div_iff₀ hpos]
  linarith [mul_comm ((N : ℝ) * ((N : ℝ) ^ a) ^ 6) (Real.exp (-(κ * (N : ℝ) ^ a)))]

/-! ## Pair cases -/

/-- The single-pair bound with `θ = 1`, `P = (N^a)^2`, `1 + 2a < β`, chaos data. -/
theorem tb_pair_one (σ : ℝ) (hσ : 0 < σ) (hσ' : σ < 1) (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (a β : ℝ)
    (ha : 0 < a) (hβ : 1 / 2 ≤ β) (hcase : 1 + 2 * a < β) (T pad C₀ c₀ : ℝ) (f : ℝ → Phase → ℝ)
    (hf : ChaosData T pad C₀ c₀ f) (A : ℝ) (hA : 0 < A) :
    ∃ (t : ℕ → ℝ) (c : ℝ) (N₀ : ℕ), TimesToZero t ∧ 0 < c ∧ ∀ N : ℕ, N₀ ≤ N →
      LikelihoodTail N (barrierForce σ ζ (coreRadius β N)) f (t N) (A * (N : ℝ) ^ a)
        (c * (N : ℝ)⁻¹ * ((N : ℝ) ^ a) ^ (-6 : ℤ)) := by
  have hqT : Tendsto (fun N : ℕ => (N : ℝ) ^ a) atTop atTop :=
    (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  have hPinf : Tendsto (fun N : ℕ => ((N : ℝ) ^ a) ^ 2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).comp hqT
  have hε : ∀ N : ℕ, 0 ≤ coreRadius β N := fun N => Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hεlim : Tendsto (fun N : ℕ => coreRadius β N * N * ((N : ℝ) ^ a) ^ 2) atTop (𝓝 0) := by
    refine cp_tendsto_zero (e := 1 + a * 2 - β) (k := 0) (by linarith) (fun N hN => ?_)
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    show coreRadius β N * (N : ℝ) * ((N : ℝ) ^ a) ^ 2 = (N : ℝ) ^ (1 + a * 2 - β) * Real.log N ^ 0
    rw [pow_zero, mul_one, cp_pow2 hN0.le, coreRadius,
      show (1 + a * 2 - β) = (-β + 1) + a * 2 by ring, Real.rpow_add hN0, Real.rpow_add hN0,
      Real.rpow_one]
  have hcost : Tendsto (fun N : ℕ => (Real.log N ^ 2 + 1) ^ (1 - 1) / Real.sqrt (((N : ℝ) ^ a) ^ 2) ^ 1)
      atTop (𝓝 0) := by
    refine cp_tendsto_zero (e := -a) (k := 0) (by linarith) (fun N hN => ?_)
    show (Real.log N ^ 2 + 1) ^ (1 - 1) / Real.sqrt (((N : ℝ) ^ a) ^ 2) ^ 1
      = (N : ℝ) ^ (-a) * Real.log N ^ 0
    rw [Real.sqrt_sq (Real.rpow_nonneg (Nat.cast_nonneg N) a), Real.rpow_neg (Nat.cast_nonneg N)]
    simp
  obtain ⟨c₀q, c₂, c, N₀, hc₀, hc₂, hc, hkey⟩ := pair_tail_of 1 (Or.inl rfl) σ hσ hσ' ζ hζ T hf.T_pos f
    (launch_of_chaos hf) (tb_hpos_c hf) (labelBounds_chaos hf) (fun N : ℕ => ((N : ℝ) ^ a) ^ 2)
    (coreRadius β) hPinf hε hεlim hcost A hA (tb_flow σ hσ hσ' ζ hζ (coreRadius β) hε)
  have hK : 0 < c₀q * c₂ * Real.sqrt c₂ := mul_pos (mul_pos hc₀ hc₂) (Real.sqrt_pos.2 hc₂)
  refine ⟨fun N : ℕ => c₀q * c₂ * Real.sqrt c₂ * (N : ℝ) ^ (-(1 + a * 3)), c, max N₀ 1,
    tb_ttz_power _ _ hK (by linarith), hc, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hNN : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have key : LikelihoodTail N (barrierForce σ ζ (coreRadius β N)) f
      (c₀q * (c₂ / ((N : ℝ) * ((N : ℝ) ^ a) ^ 2)) ^ (3 / 2 : ℝ) * Real.sqrt N)
      (A * Real.sqrt (((N : ℝ) ^ a) ^ 2) ^ 1) (c * (N : ℝ)⁻¹ * (((N : ℝ) ^ a) ^ 2) ^ (-3 : ℤ)) :=
    hkey N hNN
  have hz : (((N : ℝ) ^ a) ^ 2) ^ (-3 : ℤ) = (((N : ℝ) ^ a) ^ 6)⁻¹ := by
    rw [← zpow_natCast, ← zpow_mul, ← zpow_natCast, ← zpow_neg]
    norm_num
  rw [tb_time_one c₀q c₂ a hc₂ N hN1, Real.sqrt_sq (Real.rpow_nonneg (Nat.cast_nonneg N) a),
    pow_one, hz] at key
  rw [show ((N : ℝ) ^ a) ^ 6 = ((N : ℝ) ^ a) ^ (6 : ℕ) from rfl] at key
  exact key

/-- The single-pair bound with `θ = 2`, `P = N^a`, `1 + a < β`, thermal data. -/
theorem tb_pair_two (σ : ℝ) (hσ : 0 < σ) (hσ' : σ < 1) (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (a β : ℝ)
    (ha : 0 < a) (hcase : 1 + a < β) (γ : ℝ) (hγ : 0 < γ) (T pad C₀ c₀ : ℝ) (f : ℝ → Phase → ℝ)
    (hf : ThermalData γ T pad C₀ c₀ f) (A : ℝ) (hA : 0 < A) :
    ∃ (t : ℕ → ℝ) (c : ℝ) (N₀ : ℕ), TimesToZero t ∧ 0 < c ∧ ∀ N : ℕ, N₀ ≤ N →
      LikelihoodTail N (barrierForce σ ζ (coreRadius β N)) f (t N) (A * (N : ℝ) ^ a)
        (c * (N : ℝ)⁻¹ * ((N : ℝ) ^ a) ^ (-3 : ℤ)) := by
  have hqT : Tendsto (fun N : ℕ => (N : ℝ) ^ a) atTop atTop :=
    (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  have hε : ∀ N : ℕ, 0 ≤ coreRadius β N := fun N => Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hεlim : Tendsto (fun N : ℕ => coreRadius β N * N * (N : ℝ) ^ a) atTop (𝓝 0) := by
    refine cp_tendsto_zero (e := 1 + a - β) (k := 0) (by linarith) (fun N hN => ?_)
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    show coreRadius β N * (N : ℝ) * (N : ℝ) ^ a = (N : ℝ) ^ (1 + a - β) * Real.log N ^ 0
    rw [pow_zero, mul_one, coreRadius, show (1 + a - β) = (-β + 1) + a by ring, Real.rpow_add hN0,
      Real.rpow_add hN0, Real.rpow_one]
  have hcost : Tendsto (fun N : ℕ => (Real.log N ^ 2 + 1) ^ (2 - 1) / Real.sqrt ((N : ℝ) ^ a) ^ 2)
      atTop (𝓝 0) := by
    refine Tendsto.congr (fun N => ?_) (pt_logpow_a a ha)
    have hN0 : (0 : ℝ) ≤ (N : ℝ) ^ a := Real.rpow_nonneg (Nat.cast_nonneg N) a
    norm_num [Real.sq_sqrt hN0]
  obtain ⟨c₀q, c₂, c, N₀, hc₀, hc₂, hc, hkey⟩ := pair_tail_of 2 (Or.inr rfl) σ hσ hσ' ζ hζ T hf.T_pos f
    (launch_of_thermal hf) (tb_hpos_t hf) (labelBounds_thermal hγ hf) (fun N : ℕ => (N : ℝ) ^ a)
    (coreRadius β) hqT hε hεlim hcost A hA (tb_flow σ hσ hσ' ζ hζ (coreRadius β) hε)
  have hK : 0 < c₀q * c₂ * Real.sqrt c₂ := mul_pos (mul_pos hc₀ hc₂) (Real.sqrt_pos.2 hc₂)
  refine ⟨fun N : ℕ => c₀q * c₂ * Real.sqrt c₂ * (N : ℝ) ^ (-(1 + a * 3 / 2)), c, max N₀ 1,
    tb_ttz_power _ _ hK (by linarith), hc, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hNN : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have key : LikelihoodTail N (barrierForce σ ζ (coreRadius β N)) f
      (c₀q * (c₂ / ((N : ℝ) * (N : ℝ) ^ a)) ^ (3 / 2 : ℝ) * Real.sqrt N) (A * Real.sqrt ((N : ℝ) ^ a) ^ 2)
      (c * (N : ℝ)⁻¹ * ((N : ℝ) ^ a) ^ (-3 : ℤ)) := hkey N hNN
  rw [Real.sq_sqrt (Real.rpow_nonneg (Nat.cast_nonneg N) a), tb_time_two c₀q c₂ a hc₂ N hN1] at key
  exact key

/-! ## The cluster case -/

/-- The cluster bound with the power scales, as a `TimesToZero` time and an explicit exponent. -/
theorem tb_cluster_main (θ : ℕ) (hθ : θ = 1 ∨ θ = 2) (σ : ℝ) (hσ : 0 < σ) (hσ' : σ < 1) (ζ : ℝ → ℝ)
    (hζ : Cutoff ζ) (T : ℝ) (hT : 0 < T) (f : ℝ → Phase → ℝ) (hf : LaunchDensity (f 0))
    (hpos : ∀ t ∈ Icc 0 T, ∀ z, 0 < f t z) (hL : LabelBounds θ T f) (a β b γ : ℝ) (hβ : 1 / 2 ≤ β)
    (hb : 0 ≤ b) (hγ3 : 3 * γ = 2 - b)
    (hs : ClusterScales θ (fun N : ℕ => ((max N 1 : ℕ) : ℝ) ^ a) (coreRadius β)
      (fun N : ℕ => (N : ℝ) ^ b) (fun N : ℕ => (N : ℝ) ^ (-γ)))
    (A : ℝ) (hA : 0 < A) :
    ∃ (t : ℕ → ℝ) (C : ℝ) (N₀ : ℕ), TimesToZero t ∧ 0 < C ∧ ∀ N : ℕ, N₀ ≤ N →
      LikelihoodTail N (barrierForce σ ζ (coreRadius β N)) f (t N) (A * (N : ℝ) ^ a)
        (Real.exp (-(C * (N : ℝ) ^ b * Real.log N))) := by
  obtain ⟨c₀, B, Cc, N₀, hc₀, hB1, hCc, hmain⟩ := cluster_tail_of θ hθ σ hσ hσ' ζ hζ T hT f hf hpos hL
    (fun N : ℕ => ((max N 1 : ℕ) : ℝ) ^ a) (coreRadius β) (fun N : ℕ => (N : ℝ) ^ b)
    (fun N : ℕ => (N : ℝ) ^ (-γ)) hs A hA
    (tb_flow σ hσ hσ' ζ hζ (coreRadius β) (fun N => Real.rpow_nonneg (Nat.cast_nonneg N) _))
    (cluster_event_probability (f 0) hf)
  have hBpos : 0 < B := by linarith
  refine ⟨fun N => clusterTime c₀ B (fun N : ℕ => (N : ℝ) ^ b) (coreRadius β) N, Cc * (3 + β),
    max N₀ 3, cm_time_timesToZero c₀ B β b hc₀ hBpos hb hβ, mul_pos hCc (by linarith), fun N hN => ?_⟩
  have hN0 : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hN3 : 3 ≤ N := le_trans (le_max_right _ _) hN
  have hN1 : 1 ≤ N := by omega
  have hm := hmain N hN0
  have hcoef : ((max N 1 : ℕ) : ℝ) = (N : ℝ) := by rw [max_eq_left hN1]
  rw [hcoef] at hm
  have hb' := tb_exp_bound hN3 Cc β b γ hCc (by linarith) hb hγ3
  exact cm_likelihood_mono N _ f _ _ _ _ hm (Real.exp_le_exp.2 (by linarith))

theorem tail_barrier_of (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (σ : ℝ) (hσ : 0 < σ) (hσ' : σ < 1) (a β : ℝ) (ha : 0 < a) (ha' : a < 1)
    (hβ : 1 / 2 ≤ β) (hab : 1 < a + β) (T pad C₀ c₀ : ℝ) (f : ℝ → Phase → ℝ) (hf : ChaosData T pad C₀ c₀ f)
    (A : ℝ) (hA : 0 < A) :
    ∃ (t : ℕ → ℝ) (C c : ℝ) (N₀ : ℕ), TimesToZero t ∧ 0 < C ∧ 0 < c ∧
      (∀ N : ℕ, N₀ ≤ N →
        (β ≤ 1 + 2 * a → LikelihoodTail N (barrierForce σ ζ (coreRadius β N)) f (t N) (A * (N : ℝ) ^ a)
          (Real.exp (-(C * (N : ℝ) ^ ((2 * a + 1 - β) / 3) * Real.log N)))) ∧
        (1 + 2 * a < β → LikelihoodTail N (barrierForce σ ζ (coreRadius β N)) f (t N) (A * (N : ℝ) ^ a)
          (c * (N : ℝ)⁻¹ * ((N : ℝ) ^ a) ^ (-6 : ℤ)))) ∧
      ∀ κ : ℝ, 0 < κ → ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N →
        LikelihoodTail N (barrierForce σ ζ (coreRadius β N)) f (t N) (A * (N : ℝ) ^ a) (Real.exp (-(κ * (N : ℝ) ^ a))) := by

  by_cases hcase : β ≤ 1 + 2 * a
  · obtain ⟨t, C, N₀, ht, hC, hmain⟩ := tb_cluster_main 1 (Or.inl rfl) σ hσ hσ' ζ hζ T hf.T_pos f
      (launch_of_chaos hf) (tb_hpos_c hf) (labelBounds_chaos hf) a β ((2 * a + 1 - β) / 3)
      ((2 - (2 * a + 1 - β) / 3) / 3) hβ (by linarith) (by ring) (cp_scales_one a β ha ha' hβ hab hcase) A hA
    refine ⟨t, C, 1, N₀, ht, hC, one_pos, fun N hN => ⟨fun _ => hmain N hN,
      fun h => absurd h (not_lt.2 hcase)⟩, ?_⟩
    intro κ hκ
    obtain ⟨N₂, hN₂⟩ := tb_linear a ((2 * a + 1 - β) / 3) C κ ha (by linarith) hC hκ
    refine ⟨max N₀ N₂, fun N hN => ?_⟩
    have hN1 : N₀ ≤ N := le_trans (le_max_left _ _) hN
    have hN2 : N₂ ≤ N := le_trans (le_max_right _ _) hN
    exact cm_likelihood_mono N _ f _ _ _ _ (hmain N hN1) (Real.exp_le_exp.2 (by linarith [hN₂ N hN2]))
  · obtain ⟨t, c, N₀, ht, hc, hkey⟩ := tb_pair_one σ hσ hσ' ζ hζ a β ha hβ (not_le.1 hcase) T pad C₀ c₀ f hf A hA
    refine ⟨t, 1, c, N₀, ht, one_pos, hc, fun N hN => ⟨fun h => absurd h hcase, fun _ => hkey N hN⟩, ?_⟩
    intro κ hκ
    obtain ⟨N₁, hN₁⟩ := tb_exp_tail a κ c ha hκ hc
    refine ⟨max N₀ N₁, fun N hN => ?_⟩
    have hN1 : N₀ ≤ N := le_trans (le_max_left _ _) hN
    have hN2 : N₁ ≤ N := le_trans (le_max_right _ _) hN
    exact cm_likelihood_mono N _ f _ _ _ _ (hkey N hN1) (hN₁ N hN2)

theorem gaussian_barrier_of (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (σ : ℝ) (hσ : 0 < σ) (hσ' : σ < 1) (a β : ℝ) (ha : 0 < a) (ha' : a < 1)
    (hβ : 1 / 2 ≤ β) (hab : 1 < a + β) (γ : ℝ) (hγ : 0 < γ) (T pad C₀ c₀ : ℝ) (f : ℝ → Phase → ℝ)
    (hf : ThermalData γ T pad C₀ c₀ f) (A : ℝ) (hA : 0 < A) :
    ∃ (t : ℕ → ℝ) (C c : ℝ) (N₀ : ℕ), TimesToZero t ∧ 0 < C ∧ 0 < c ∧
      ∀ N : ℕ, N₀ ≤ N →
        (β ≤ 1 + a → LikelihoodTail N (barrierForce σ ζ (coreRadius β N)) f (t N) (A * (N : ℝ) ^ a)
          (Real.exp (-(C * (N : ℝ) ^ ((a + 1 - β) / 2) * Real.log N)))) ∧
        (1 + a < β → LikelihoodTail N (barrierForce σ ζ (coreRadius β N)) f (t N) (A * (N : ℝ) ^ a)
          (c * (N : ℝ)⁻¹ * ((N : ℝ) ^ a) ^ (-3 : ℤ))) := by
  by_cases hcase : β ≤ 1 + a
  · obtain ⟨t, C, N₀, ht, hC, hmain⟩ := tb_cluster_main 2 (Or.inr rfl) σ hσ hσ' ζ hζ T hf.T_pos f
      (launch_of_thermal hf) (tb_hpos_t hf) (labelBounds_thermal hγ hf) a β ((a + 1 - β) / 2)
      ((2 - (a + 1 - β) / 2) / 3) hβ (by linarith) (by ring) (cp_scales_two a β ha ha' hβ hab hcase) A hA
    refine ⟨t, C, 1, N₀, ht, hC, one_pos, fun N hN => ⟨fun _ => hmain N hN,
      fun h => absurd h (not_lt.2 hcase)⟩⟩
  · obtain ⟨t, c, N₀, ht, hc, hkey⟩ := tb_pair_two σ hσ hσ' ζ hζ a β ha (not_le.1 hcase) γ hγ T pad C₀ c₀ f hf A hA
    refine ⟨t, 1, c, N₀, ht, one_pos, hc, fun N hN => ⟨fun h => absurd h hcase, fun _ => hkey N hN⟩⟩

end ChaosF.BarrierProofs
