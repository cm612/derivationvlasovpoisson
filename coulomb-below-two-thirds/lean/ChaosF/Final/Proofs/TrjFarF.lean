module

public import ChaosF.Final.Proofs.TrjFarA
public import ChaosF.Final.Proofs.TrjFarD

/-! # Part F, `F3`, helper file F: vector colour identity and numerics (prefix `trf_`)

* `trf_colour_identity_vec`: the vector version of `trf_colour_identity` (`TrjFarA`): for an array of vectors
  `a i j` in `Pos`, `∑_i ‖∑_{j≠i} a i j‖ ≤ 4 · 2^{-N} ∑_c ∑_{i : c i} ‖∑_{j : ¬ c j} a i j‖`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical Finset

lemma trf_ind_vec_sum {N : ℕ} (i : Fin N) (c : Fin N → Bool) (b : Fin N → ChaosF.Pos) :
    (if c i = true then (1 : ℝ) else 0) • ∑ j ∈ univ.filter (fun j => c j = false), b j
      = ∑ j, trfInd i j true false c • b j := by
  rw [Finset.sum_filter, Finset.smul_sum]
  refine sum_congr rfl fun j _ => ?_
  unfold trfInd
  by_cases h : c i = true <;> by_cases h' : c j = false <;> simp [h, h']

/-- Vector row identity: an off-diagonal sum is the colour average of the source sums. -/
lemma trf_row_colour_vec {N : ℕ} (i : Fin N) (a : Fin N → ChaosF.Pos) :
    ∑ j ∈ univ.erase i, a j = ∑ c : Fin N → Bool,
      (4 * ((2 : ℝ) ^ N)⁻¹) • ∑ j, trfInd i j true false c • a j := by
  classical
  have hw : ∀ j : Fin N, ∑ c : Fin N → Bool, 4 * ((2 : ℝ) ^ N)⁻¹ * trfInd i j true false c
      = if j = i then 0 else 1 := by
    intro j
    rw [← Finset.mul_sum]
    by_cases hji : j = i
    · subst hji
      simp [trfInd]
    · have hq := trf_quarter (Ne.symm hji)
      have hs : ∑ c, trfInd i j true false c = 2 ^ N / 4 := by linarith
      rw [hs, if_neg hji]
      field_simp
  calc ∑ j ∈ univ.erase i, a j = ∑ j, (if j = i then (0 : ℝ) else 1) • a j := by
        have hterm : ∀ j : Fin N, (if j = i then (0 : ℝ) else 1) • a j
            = if j ∈ univ.erase i then a j else 0 := by
          intro j
          by_cases h : j = i <;> simp [h]
        simp only [hterm]
        rw [Finset.sum_ite_mem, Finset.univ_inter]
    _ = ∑ j, ∑ c : Fin N → Bool, (4 * ((2 : ℝ) ^ N)⁻¹ * trfInd i j true false c) • a j :=
        sum_congr rfl fun j _ => by rw [← hw j, Finset.sum_smul]
    _ = ∑ c : Fin N → Bool, ∑ j, (4 * ((2 : ℝ) ^ N)⁻¹) • (trfInd i j true false c • a j) :=
        Finset.sum_comm.trans (sum_congr rfl fun c _ => sum_congr rfl fun j _ => by
          rw [mul_smul])
    _ = ∑ c : Fin N → Bool, (4 * ((2 : ℝ) ^ N)⁻¹) • ∑ j, trfInd i j true false c • a j :=
        sum_congr rfl fun c _ => by rw [Finset.smul_sum]

/-- **Vector colour averaging** (the norm version of `trf_colour_identity`). -/
lemma trf_colour_identity_vec {N : ℕ} (a : Fin N → Fin N → ChaosF.Pos) :
    ∑ i, ‖∑ j ∈ univ.erase i, a i j‖ ≤
      4 * ((2 : ℝ) ^ N)⁻¹ * ∑ c : Fin N → Bool,
        ∑ i ∈ univ.filter (fun i => c i = true), ‖∑ j ∈ univ.filter (fun j => c j = false), a i j‖ := by
  classical
  have hw : 0 ≤ 4 * ((2 : ℝ) ^ N)⁻¹ := by positivity
  have hrow : ∀ i, ∑ j ∈ univ.erase i, a i j = ∑ c : Fin N → Bool,
      (4 * ((2 : ℝ) ^ N)⁻¹) • ((if c i = true then (1 : ℝ) else 0) •
        ∑ j ∈ univ.filter (fun j => c j = false), a i j) := by
    intro i
    rw [trf_row_colour_vec i (a i)]
    exact sum_congr rfl fun c _ => by rw [trf_ind_vec_sum]
  calc ∑ i, ‖∑ j ∈ univ.erase i, a i j‖
      = ∑ i, ‖∑ c : Fin N → Bool, (4 * ((2 : ℝ) ^ N)⁻¹) • ((if c i = true then (1 : ℝ) else 0) •
          ∑ j ∈ univ.filter (fun j => c j = false), a i j)‖ :=
        sum_congr rfl fun i _ => by rw [hrow i]
    _ ≤ ∑ i, ∑ c : Fin N → Bool, (4 * ((2 : ℝ) ^ N)⁻¹) * ((if c i = true then (1 : ℝ) else 0) *
          ‖∑ j ∈ univ.filter (fun j => c j = false), a i j‖) := by
        refine sum_le_sum fun i _ => (norm_sum_le _ _).trans (sum_le_sum fun c _ => ?_)
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hw]
        have h1 : |(if c i = true then (1 : ℝ) else 0)| = (if c i = true then (1 : ℝ) else 0) := by
          split_ifs <;> simp
        rw [h1]
    _ = ∑ c : Fin N → Bool, ∑ i, (4 * ((2 : ℝ) ^ N)⁻¹) * ((if c i = true then (1 : ℝ) else 0) *
          ‖∑ j ∈ univ.filter (fun j => c j = false), a i j‖) := Finset.sum_comm
    _ = 4 * ((2 : ℝ) ^ N)⁻¹ * ∑ c : Fin N → Bool,
          ∑ i ∈ univ.filter (fun i => c i = true), ‖∑ j ∈ univ.filter (fun j => c j = false), a i j‖ := by
        rw [Finset.mul_sum]
        refine sum_congr rfl fun c _ => ?_
        rw [Finset.sum_filter, Finset.mul_sum]
        refine sum_congr rfl fun i _ => ?_
        split_ifs <;> simp

/-! ## Numerics: the exponents of `N` written as powers of `u = N^(1/12)` -/

lemma trf_pow12 {u : ℝ} (hu : 0 < u) (q : ℝ) : (u ^ 12 : ℝ) ^ q = u ^ (12 * q) := by
  rw [← Real.rpow_natCast u 12, ← Real.rpow_mul hu.le]
  norm_num

lemma trf_N_neg {u : ℝ} (hu : 0 < u) (q : ℝ) (k : ℕ) (hq : 12 * q = -(k : ℝ)) :
    (u ^ 12 : ℝ) ^ q = (u ^ k)⁻¹ := by
  rw [trf_pow12 hu, hq, Real.rpow_neg hu.le, Real.rpow_natCast]

lemma trf_N_pos {u : ℝ} (hu : 0 < u) (q : ℝ) (k : ℕ) (hq : 12 * q = (k : ℝ)) :
    (u ^ 12 : ℝ) ^ q = u ^ k := by
  rw [trf_pow12 hu, hq, Real.rpow_natCast]

/-- Every `N ≥ 1` is a twelfth power `u^12` with `u = N^(1/12) ≥ 1`, and `N^(100315 η) ≤ u^2`. -/
lemma trf_u (N : ℕ) (hN : 1 ≤ N) :
    ∃ u : ℝ, 1 ≤ u ∧ (N : ℝ) = u ^ 12 ∧ ChaosF.likelihoodScale N ≤ u ^ 2 := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  refine ⟨(N : ℝ) ^ (1 / 12 : ℝ), Real.one_le_rpow hN1 (by norm_num), ?_, ?_⟩
  · rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  · have h1 : ChaosF.likelihoodScale N ≤ (N : ℝ) ^ (1 / 6 : ℝ) := by
      unfold ChaosF.likelihoodScale
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by unfold ChaosF.eta; norm_num)
    have h2 : ((N : ℝ) ^ (1 / 12 : ℝ)) ^ 2 = (N : ℝ) ^ (1 / 6 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [h2]
    exact h1

/-- A polynomial in `N` is beaten by `exp(likelihoodScale N)` (eventually, up to the factor `e^{-p}`). -/
lemma trf_exp_dom (k K : ℝ) (hK : 0 < K) :
    ∀ᶠ N : ℕ in Filter.atTop, K * (N : ℝ) ^ k * Real.exp (-ChaosF.likelihoodScale N) ≤ 1 := by
  have hθ : (0 : ℝ) < 100315 * ChaosF.eta := by unfold ChaosF.eta; norm_num
  have hp : Filter.Tendsto (fun N : ℕ => ChaosF.likelihoodScale N) Filter.atTop Filter.atTop := by
    unfold ChaosF.likelihoodScale
    exact (tendsto_rpow_atTop hθ).comp tendsto_natCast_atTop_atTop
  have hg := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k / (100315 * ChaosF.eta)) 1 one_pos).comp hp
  have hev := (tendsto_order.1 hg).2 (1 / K) (by positivity)
  filter_upwards [hev] with N hN
  have hid : (ChaosF.likelihoodScale N) ^ (k / (100315 * ChaosF.eta)) = (N : ℝ) ^ k := by
    unfold ChaosF.likelihoodScale
    have he : ChaosF.eta ≠ 0 := by unfold ChaosF.eta; norm_num
    rw [← Real.rpow_mul (by positivity)]
    congr 1
    field_simp
  simp only [Function.comp_apply, hid, neg_one_mul] at hN
  have h2 : (N : ℝ) ^ k * Real.exp (-ChaosF.likelihoodScale N) < 1 / K := by
    simpa [neg_one_mul] using hN
  calc K * (N : ℝ) ^ k * Real.exp (-ChaosF.likelihoodScale N)
      = K * ((N : ℝ) ^ k * Real.exp (-ChaosF.likelihoodScale N)) := by ring
    _ ≤ K * (1 / K) := mul_le_mul_of_nonneg_left h2.le hK.le
    _ = 1 := by field_simp

/-- The degenerate threshold at the scale `N = u^12`: all four terms are `≤ const · u^(-8)`. -/
lemma trf_thr_bound (N : ℕ) (u S C s : ℝ) (hu : 1 ≤ u) (hN : (N : ℝ) = u ^ 12) (hC : 0 < C)
    (hS : 0 ≤ S) (hs1 : 1 ≤ s) (hs2 : s ≤ S * u ^ 2) :
    trfThr N (C * (u ^ 20)⁻¹) (C * (u ^ 24)⁻¹) s
      ≤ Real.exp 1 * RepulsiveChaos.pcCg * (16 * (S + S ^ 2) * C) * (u ^ 8)⁻¹ := by
  have hu0 : 0 < u := by linarith
  have hs0 : 0 ≤ s := by linarith
  have hpc : 0 ≤ Real.exp 1 * RepulsiveChaos.pcCg :=
    mul_nonneg (Real.exp_pos 1).le RepulsiveChaos.pcCg_pos.le
  have hBM : Real.sqrt (C * (u ^ 20)⁻¹ * (C * (u ^ 24)⁻¹)) = C * (u ^ 22)⁻¹ := by
    rw [show C * (u ^ 20)⁻¹ * (C * (u ^ 24)⁻¹) = (C * (u ^ 22)⁻¹) ^ 2 by field_simp <;> ring]
    exact Real.sqrt_sq (by positivity)
  have hsN : Real.sqrt (u ^ 12) = u ^ 6 := by
    rw [show u ^ 12 = (u ^ 6) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  have hsq : Real.sqrt s ≤ s := by
    calc Real.sqrt s ≤ Real.sqrt (s ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = s := Real.sqrt_sq hs0
  have hs32 : s ^ (3 / 2 : ℝ) ≤ s ^ 2 := by
    calc s ^ (3 / 2 : ℝ) ≤ s ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hs1 (by norm_num)
      _ = s ^ 2 := by norm_cast
  have hT1 : u ^ 12 * (Real.sqrt s * (C * (u ^ 22)⁻¹)) ≤ S * C * (u ^ 8)⁻¹ := by
    calc u ^ 12 * (Real.sqrt s * (C * (u ^ 22)⁻¹)) ≤ u ^ 12 * (s * (C * (u ^ 22)⁻¹)) := by
          gcongr
      _ ≤ u ^ 12 * ((S * u ^ 2) * (C * (u ^ 22)⁻¹)) := by gcongr
      _ = S * C * (u ^ 8)⁻¹ := by field_simp <;> ring
  have hT2 : u ^ 12 * (s * (C * (u ^ 24)⁻¹)) ≤ S * C * (u ^ 8)⁻¹ := by
    calc u ^ 12 * (s * (C * (u ^ 24)⁻¹)) ≤ u ^ 12 * ((S * u ^ 2) * (C * (u ^ 24)⁻¹)) := by
          gcongr
      _ = S * C * (u ^ 10)⁻¹ := by field_simp <;> ring
      _ ≤ S * C * (u ^ 8)⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (pow_le_pow_right₀ hu (by norm_num)))
            (mul_nonneg hS hC.le)
  have hT3 : u ^ 6 * (s ^ (3 / 2 : ℝ) * (C * (u ^ 22)⁻¹)) ≤ S ^ 2 * C * (u ^ 8)⁻¹ := by
    calc u ^ 6 * (s ^ (3 / 2 : ℝ) * (C * (u ^ 22)⁻¹)) ≤ u ^ 6 * (s ^ 2 * (C * (u ^ 22)⁻¹)) := by
          gcongr
      _ ≤ u ^ 6 * (((S * u ^ 2)) ^ 2 * (C * (u ^ 22)⁻¹)) := by gcongr
      _ = S ^ 2 * C * (u ^ 12)⁻¹ := by field_simp <;> ring
      _ ≤ S ^ 2 * C * (u ^ 8)⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (pow_le_pow_right₀ hu (by norm_num)))
            (mul_nonneg (sq_nonneg S) hC.le)
  have hT4 : s ^ 2 * (C * (u ^ 20)⁻¹) ≤ S ^ 2 * C * (u ^ 8)⁻¹ := by
    calc s ^ 2 * (C * (u ^ 20)⁻¹) ≤ ((S * u ^ 2)) ^ 2 * (C * (u ^ 20)⁻¹) := by gcongr
      _ = S ^ 2 * C * (u ^ 16)⁻¹ := by field_simp <;> ring
      _ ≤ S ^ 2 * C * (u ^ 8)⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (pow_le_pow_right₀ hu (by norm_num)))
            (mul_nonneg (sq_nonneg S) hC.le)
  have hbr : (u ^ 12 : ℝ) * (Real.sqrt s * (C * (u ^ 22)⁻¹)) + u ^ 12 * (s * (C * (u ^ 24)⁻¹))
      + u ^ 6 * (s ^ (3 / 2 : ℝ) * (C * (u ^ 22)⁻¹)) + s ^ 2 * (C * (u ^ 20)⁻¹)
      ≤ (2 * S + 2 * S ^ 2) * C * (u ^ 8)⁻¹ := by
    have : (2 * S + 2 * S ^ 2) * C * (u ^ 8)⁻¹ = S * C * (u ^ 8)⁻¹ + S * C * (u ^ 8)⁻¹
        + S ^ 2 * C * (u ^ 8)⁻¹ + S ^ 2 * C * (u ^ 8)⁻¹ := by ring
    rw [this]
    linarith
  unfold trfThr
  rw [hN, hBM, hsN]
  have h1 : 8 * ((u ^ 12 : ℝ) * (Real.sqrt s * (C * (u ^ 22)⁻¹)) + u ^ 12 * (s * (C * (u ^ 24)⁻¹))
      + u ^ 6 * (s ^ (3 / 2 : ℝ) * (C * (u ^ 22)⁻¹)) + s ^ 2 * (C * (u ^ 20)⁻¹))
      ≤ 8 * ((2 * S + 2 * S ^ 2) * C * (u ^ 8)⁻¹) := by linarith
  have h2 := mul_le_mul_of_nonneg_left h1 RepulsiveChaos.pcCg_pos.le
  have h3 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos 1).le
  calc Real.exp 1 * (RepulsiveChaos.pcCg * (8 * ((u ^ 12 : ℝ) * (Real.sqrt s * (C * (u ^ 22)⁻¹))
        + u ^ 12 * (s * (C * (u ^ 24)⁻¹)) + u ^ 6 * (s ^ (3 / 2 : ℝ) * (C * (u ^ 22)⁻¹))
        + s ^ 2 * (C * (u ^ 20)⁻¹))))
      ≤ Real.exp 1 * (RepulsiveChaos.pcCg * (8 * ((2 * S + 2 * S ^ 2) * C * (u ^ 8)⁻¹))) := h3
    _ = Real.exp 1 * RepulsiveChaos.pcCg * (16 * (S + S ^ 2) * C) * (u ^ 8)⁻¹ := by ring

/-- The force bound at the scale `u`: `√3 (√A + (2/3) β s) ≤ 1` (the hypothesis `hone` of `trf_one_colour`). -/
lemma trf_hone_core {u C S s : ℝ} (hu : 1 ≤ u) (hU : 32 * C * S + 8 * S + 1 ≤ u) (hC : 0 < C)
    (hS : 0 < S) (hs0 : 0 ≤ s) (hs : s ≤ S * u ^ 2) :
    Real.sqrt 3 * (Real.sqrt (2 * (u ^ 12 * (C * (u ^ 20)⁻¹)) * s)
      + 2 / 3 * (2 * (u ^ 4)⁻¹) * s) ≤ 1 := by
  have hu0 : 0 < u := by linarith
  have hu6 : u ≤ u ^ 6 := le_self_pow₀ hu (by norm_num)
  have hu2 : u ≤ u ^ 2 := le_self_pow₀ hu (by norm_num)
  have hA : 2 * (u ^ 12 * (C * (u ^ 20)⁻¹)) * s ≤ 1 / 16 := by
    have h1 : 2 * (u ^ 12 * (C * (u ^ 20)⁻¹)) * s ≤ 2 * (u ^ 12 * (C * (u ^ 20)⁻¹)) * (S * u ^ 2) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    have h2 : 2 * (u ^ 12 * (C * (u ^ 20)⁻¹)) * (S * u ^ 2) = 2 * C * S * (u ^ 6)⁻¹ := by
      field_simp
    have hinv : (u ^ 6)⁻¹ * (32 * C * S) ≤ 1 := by
      rw [inv_mul_le_iff₀ (by positivity)]
      nlinarith
    nlinarith
  have hsqA : Real.sqrt (2 * (u ^ 12 * (C * (u ^ 20)⁻¹)) * s) ≤ 1 / 4 := by
    calc Real.sqrt (2 * (u ^ 12 * (C * (u ^ 20)⁻¹)) * s) ≤ Real.sqrt ((1 / 4) ^ 2) := by
          apply Real.sqrt_le_sqrt
          nlinarith [hA]
      _ = 1 / 4 := Real.sqrt_sq (by norm_num)
  have hB : 2 / 3 * (2 * (u ^ 4)⁻¹) * s ≤ 1 / 4 := by
    have h1 : 2 / 3 * (2 * (u ^ 4)⁻¹) * s ≤ 2 / 3 * (2 * (u ^ 4)⁻¹) * (S * u ^ 2) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    have h2 : 2 / 3 * (2 * (u ^ 4)⁻¹) * (S * u ^ 2) = (1 / 4) * ((u ^ 2)⁻¹ * (16 / 3 * S)) := by
      field_simp
      ring
    have hinv : (u ^ 2)⁻¹ * (16 / 3 * S) ≤ 1 := by
      rw [inv_mul_le_iff₀ (by positivity)]
      nlinarith
    nlinarith
  have h3 : Real.sqrt 3 ≤ 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
  have h4 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  nlinarith

/-- Scale bookkeeping: the trace of `u^12 = N` in the degenerate threshold and the mark sums. -/
lemma trf_sqrt_inv8 {u K : ℝ} (hu : 0 < u) (hK : 0 ≤ K) :
    Real.sqrt (K * (u ^ 8)⁻¹) = Real.sqrt K * (u ^ 4)⁻¹ := by
  rw [Real.sqrt_mul hK, show (u ^ 8)⁻¹ = ((u ^ 4)⁻¹) ^ 2 by field_simp <;> ring,
    Real.sqrt_sq (by positivity)]

/-- The constant of the degenerate threshold. -/
noncomputable def trfKb (a C : ℝ) : ℝ :=
  C + 32 * (Real.exp 1 * RepulsiveChaos.pcCg) * ((a + 4) + (a + 4) ^ 2) * C

lemma trfKb_pos (a C : ℝ) (ha : 0 < a) (hC : 0 < C) : 0 < trfKb a C := by
  have h1 : 0 < Real.exp 1 * RepulsiveChaos.pcCg := mul_pos (Real.exp_pos 1) RepulsiveChaos.pcCg_pos
  have h2 : 0 < (a + 4) + (a + 4) ^ 2 := by positivity
  have h3 : 0 < 32 * (Real.exp 1 * RepulsiveChaos.pcCg) * ((a + 4) + (a + 4) ^ 2) * C :=
    mul_pos (mul_pos (mul_pos (by norm_num) h1) h2) hC
  unfold trfKb
  linarith

/-- **Numerical bundle** for `trf_key`: all the eventual inequalities at the scale `N = u^12`. -/
theorem trf_bundle (a C : ℝ) (ha : 0 < a) (hC : 0 < C) : ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N →
    2 ≤ (a + 4) * ChaosF.likelihoodScale N ∧
    Real.sqrt 3 * (Real.sqrt (2 * ((N : ℝ) * (C * (N : ℝ) ^ (-(5 / 3 : ℝ)))) * ((a + 4) * ChaosF.likelihoodScale N))
      + 2 / 3 * (2 * (N : ℝ) ^ (-(1 / 3 : ℝ))) * ((a + 4) * ChaosF.likelihoodScale N)) ≤ 1 ∧
    2 * (N : ℝ) * Real.sqrt ((N : ℝ) * (C * (N : ℝ) ^ (-(5 / 3 : ℝ)))
      + 2 * trfThr N (C * (N : ℝ) ^ (-(5 / 3 : ℝ))) (C * (N : ℝ) ^ (-(2 : ℝ))) ((a + 4) * ChaosF.likelihoodScale N))
      ≤ 2 * Real.sqrt (trfKb a C) * (N : ℝ) ^ (2 / 3 : ℝ) ∧
    (a + 4) * ChaosF.likelihoodScale N ≤ (N : ℝ) ^ (2 / 3 : ℝ) ∧
    Real.exp (-ChaosF.likelihoodScale N) * ((N : ℝ) * ((N : ℝ) * (2 * (N : ℝ) ^ (-(1 / 3 : ℝ)))))
      ≤ 1 ∧
    (6 * (N : ℝ) + 2) * Real.exp (-((a + 4) * ChaosF.likelihoodScale N)) * Real.exp (ChaosF.likelihoodScale N)
      ≤ Real.exp (-((a + 1) * ChaosF.likelihoodScale N)) ∧
    1 ≤ (N : ℝ) ^ (2 / 3 : ℝ) := by
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.1
    ((trf_exp_dom (5 / 3) 2 two_pos).and (trf_exp_dom 1 8 (by norm_num)))
  refine ⟨max N₂ (⌈(32 * C * (a + 4) + 8 * (a + 4) + 1) ^ 12⌉₊ + 1), fun N hN => ?_⟩
  have hN2 : N₂ ≤ N := le_trans (le_max_left _ _) hN
  have hNbig : ⌈(32 * C * (a + 4) + 8 * (a + 4) + 1) ^ 12⌉₊ + 1 ≤ N := le_trans (le_max_right _ _) hN
  have hN1 : 1 ≤ N := le_trans (Nat.le_add_left 1 _) hNbig
  have hN1r : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hNU : (32 * C * (a + 4) + 8 * (a + 4) + 1) ^ 12 ≤ (N : ℝ) := by
    have h1 : ((⌈(32 * C * (a + 4) + 8 * (a + 4) + 1) ^ 12⌉₊ + 1 : ℕ) : ℝ) ≤ N := by
      exact_mod_cast hNbig
    have h2 := Nat.le_ceil ((32 * C * (a + 4) + 8 * (a + 4) + 1) ^ 12)
    push_cast at h1
    linarith
  obtain ⟨u, hu1, hNu, hpu⟩ := trf_u N hN1
  have hU : 32 * C * (a + 4) + 8 * (a + 4) + 1 ≤ u := by
    have h0 : (0 : ℝ) ≤ u := by linarith
    have : (32 * C * (a + 4) + 8 * (a + 4) + 1) ^ 12 ≤ u ^ 12 := by rw [← hNu]; exact hNU
    exact le_of_pow_le_pow_left₀ (by norm_num) h0 this
  have hu0 : 0 < u := by linarith
  have hp1 : 1 ≤ ChaosF.likelihoodScale N := by
    unfold ChaosF.likelihoodScale
    exact Real.one_le_rpow hN1r (by unfold ChaosF.eta; norm_num)
  have hpS : 0 ≤ ChaosF.likelihoodScale N := by linarith
  have hsle : (a + 4) * ChaosF.likelihoodScale N ≤ (a + 4) * u ^ 2 :=
    mul_le_mul_of_nonneg_left hpu (by linarith)
  have hs1 : 1 ≤ (a + 4) * ChaosF.likelihoodScale N := by
    have : (a + 4) * 1 ≤ (a + 4) * ChaosF.likelihoodScale N :=
      mul_le_mul_of_nonneg_left hp1 (by linarith)
    linarith
  have e5 : (N : ℝ) ^ (-(5 / 3 : ℝ)) = (u ^ 20)⁻¹ := by
    rw [hNu]; exact trf_N_neg hu0 _ 20 (by norm_num)
  have e1 : (N : ℝ) ^ (-(1 / 3 : ℝ)) = (u ^ 4)⁻¹ := by
    rw [hNu]; exact trf_N_neg hu0 _ 4 (by norm_num)
  have e2 : (N : ℝ) ^ (-(2 : ℝ)) = (u ^ 24)⁻¹ := by
    rw [hNu]; exact trf_N_neg hu0 _ 24 (by norm_num)
  have e23 : (N : ℝ) ^ (2 / 3 : ℝ) = u ^ 8 := by
    rw [hNu]; exact trf_N_pos hu0 _ 8 (by norm_num)
  have e53 : (N : ℝ) ^ (5 / 3 : ℝ) = u ^ 20 := by
    rw [hNu]; exact trf_N_pos hu0 _ 20 (by norm_num)
  have hS6 : (a + 4) ≤ u ^ 6 := by
    have : u ≤ u ^ 6 := le_self_pow₀ hu1 (by norm_num)
    have h32 : 0 ≤ 32 * C * (a + 4) := by positivity
    have : a + 4 ≤ u := by linarith
    linarith
  obtain ⟨hA, hB⟩ := hN₂ N hN2
  have hs4 : (a + 4) * 1 ≤ (a + 4) * ChaosF.likelihoodScale N :=
    mul_le_mul_of_nonneg_left hp1 (by linarith)
  refine ⟨by linarith, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e5, e1, hNu]
    exact trf_hone_core hu1 hU hC (by linarith) (by linarith) hsle
  · have hthr := trf_thr_bound N u (a + 4) C ((a + 4) * ChaosF.likelihoodScale N) hu1 hNu hC
      (by linarith) hs1 hsle
    rw [e5, e2, e23, hNu]
    have hm : u ^ 12 * (C * (u ^ 20)⁻¹) = C * (u ^ 8)⁻¹ := by
      field_simp <;> ring
    have hQ : u ^ 12 * (C * (u ^ 20)⁻¹) + 2 * trfThr N (C * (u ^ 20)⁻¹) (C * (u ^ 24)⁻¹)
        ((a + 4) * ChaosF.likelihoodScale N) ≤ trfKb a C * (u ^ 8)⁻¹ := by
      unfold trfKb
      linarith [hthr, hm]
    have hK0 : 0 ≤ trfKb a C := (trfKb_pos a C ha hC).le
    have hsq := Real.sqrt_le_sqrt hQ
    rw [trf_sqrt_inv8 hu0 hK0] at hsq
    have hfin := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 2 * u ^ 12)
    calc 2 * u ^ 12 * Real.sqrt (u ^ 12 * (C * (u ^ 20)⁻¹) + 2 * trfThr N (C * (u ^ 20)⁻¹)
          (C * (u ^ 24)⁻¹) ((a + 4) * ChaosF.likelihoodScale N))
        ≤ 2 * u ^ 12 * (Real.sqrt (trfKb a C) * (u ^ 4)⁻¹) := hfin
      _ = 2 * Real.sqrt (trfKb a C) * u ^ 8 := by field_simp <;> ring
  · rw [e23]
    calc (a + 4) * ChaosF.likelihoodScale N ≤ (a + 4) * u ^ 2 := hsle
      _ ≤ u ^ 6 * u ^ 2 := mul_le_mul_of_nonneg_right hS6 (by positivity)
      _ = u ^ 8 := by ring
  · have hid : (N : ℝ) * ((N : ℝ) * (2 * (N : ℝ) ^ (-(1 / 3 : ℝ)))) = 2 * (N : ℝ) ^ (5 / 3 : ℝ) := by
      rw [e1, e53, hNu]
      field_simp <;> ring
    rw [hid]
    calc Real.exp (-ChaosF.likelihoodScale N) * (2 * (N : ℝ) ^ (5 / 3 : ℝ))
        = 2 * (N : ℝ) ^ (5 / 3 : ℝ) * Real.exp (-ChaosF.likelihoodScale N) := by ring
      _ ≤ 1 := hA
  · rw [Real.rpow_one] at hB
    have hE : Real.exp (-((a + 4) * ChaosF.likelihoodScale N)) * Real.exp (ChaosF.likelihoodScale N)
        = Real.exp (-((a + 1) * ChaosF.likelihoodScale N)) * Real.exp (-ChaosF.likelihoodScale N)
          * Real.exp (-ChaosF.likelihoodScale N) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    have hEle : Real.exp (-ChaosF.likelihoodScale N) ≤ 1 :=
      Real.exp_le_one_iff.2 (by linarith)
    have hEpos : 0 ≤ Real.exp (-ChaosF.likelihoodScale N) := (Real.exp_pos _).le
    have hEE : (6 * (N : ℝ) + 2) * Real.exp (-ChaosF.likelihoodScale N) ≤ 1 := by
      nlinarith [mul_nonneg hEpos (sub_nonneg.2 hN1r)]
    have hX : 0 ≤ Real.exp (-((a + 1) * ChaosF.likelihoodScale N)) := (Real.exp_pos _).le
    have hA : Real.exp (-((a + 4) * ChaosF.likelihoodScale N)) * Real.exp (ChaosF.likelihoodScale N)
        = Real.exp (-((a + 1) * ChaosF.likelihoodScale N)) * Real.exp (-ChaosF.likelihoodScale N)
          * Real.exp (-ChaosF.likelihoodScale N) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    have hEq2 : (6 * (N : ℝ) + 2) * Real.exp (-((a + 4) * ChaosF.likelihoodScale N)) * Real.exp (ChaosF.likelihoodScale N)
        = Real.exp (-((a + 1) * ChaosF.likelihoodScale N)) * Real.exp (-ChaosF.likelihoodScale N)
          * ((6 * (N : ℝ) + 2) * Real.exp (-ChaosF.likelihoodScale N)) := by
      rw [mul_assoc, hA]
      ring
    rw [hEq2]
    have h1 : Real.exp (-((a + 1) * ChaosF.likelihoodScale N)) * Real.exp (-ChaosF.likelihoodScale N)
        * ((6 * (N : ℝ) + 2) * Real.exp (-ChaosF.likelihoodScale N))
        ≤ Real.exp (-((a + 1) * ChaosF.likelihoodScale N)) * Real.exp (-ChaosF.likelihoodScale N) * 1 :=
      mul_le_mul_of_nonneg_left hEE (by positivity)
    have h2 := mul_le_mul_of_nonneg_left hEle hX
    have h3 : Real.exp (-((a + 1) * ChaosF.likelihoodScale N)) * Real.exp (-ChaosF.likelihoodScale N)
        ≤ Real.exp (-((a + 1) * ChaosF.likelihoodScale N)) := by simpa using h2
    have h4 : Real.exp (-((a + 1) * ChaosF.likelihoodScale N)) * Real.exp (-ChaosF.likelihoodScale N) * 1
        ≤ Real.exp (-((a + 1) * ChaosF.likelihoodScale N)) := by simpa using h3
    exact le_trans h1 h4
  · rw [e23]
    exact one_le_pow₀ hu1

/-- Row bound: each target's sum over sources is at most `N β` in norm, so the sum over targets is at most `N (N β)`. -/
lemma trf_row_le {N : ℕ} (X : Fin N → Fin N → ChaosF.Pos) {β : ℝ} (hβ : 0 ≤ β)
    (hX : ∀ i j, ‖X i j‖ ≤ β) (J A : Finset (Fin N)) :
    ∑ i ∈ A, ‖∑ j ∈ J, X i j‖ ≤ N * (N * β) := by
  have hrow : ∀ i : Fin N, ‖∑ j ∈ J, X i j‖ ≤ N * β := by
    intro i
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j ∈ J, ‖X i j‖ ≤ ∑ j ∈ J, β := sum_le_sum fun j _ => hX i j
      _ = (J.card : ℝ) * β := by rw [sum_const, nsmul_eq_mul]
      _ ≤ N * β := by
          apply mul_le_mul_of_nonneg_right _ hβ
          exact_mod_cast (card_le_univ J).trans (le_of_eq (Fintype.card_fin N))
  calc ∑ i ∈ A, ‖∑ j ∈ J, X i j‖ ≤ ∑ i ∈ A, (N * β) := sum_le_sum fun i _ => hrow i
    _ = (A.card : ℝ) * (N * β) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ N * (N * β) := by
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg (Nat.cast_nonneg N) hβ)
        exact_mod_cast (card_le_univ A).trans (le_of_eq (Fintype.card_fin N))

/-- The colour average: if the sums `F c` over the good colourings are below `L` and the others below `P`,
and at most an `ε` fraction of colourings is bad, then the off-diagonal row sums have total `≤ 4 (L + ε P)`. -/
lemma trf_avg {N : ℕ} (X : Fin N → Fin N → ChaosF.Pos) (F : (Fin N → Bool) → ℝ)
    (hF : ∀ c, F c = ∑ i ∈ univ.filter (fun i => c i = true), ‖∑ j ∈ univ.filter (fun j => c j = false), X i j‖)
    (G : Finset (Fin N → Bool)) (L P ε : ℝ) (hL : 0 ≤ L) (hP : 0 ≤ P) (hε : 0 < ε)
    (hG : (G.card : ℝ) ≤ ε * 2 ^ N) (hgood : ∀ c ∉ G, F c ≤ L) (hall : ∀ c, F c ≤ P) :
    ∑ i, ‖∑ j ∈ univ.erase i, X i j‖ ≤ 4 * (L + ε * P) := by
  have hcard : (Fintype.card (Fin N → Bool) : ℝ) = 2 ^ N := by simp [Fintype.card_fun]
  have hid := trf_colour_identity_vec X
  have hsum : ∑ c : Fin N → Bool, F c = ∑ c : Fin N → Bool,
      ∑ i ∈ univ.filter (fun i => c i = true), ‖∑ j ∈ univ.filter (fun j => c j = false), X i j‖ :=
    sum_congr rfl fun c _ => hF c
  have havg := price_colour_average G F L P ε hL hP hgood hall (by rw [hcard]; exact hG)
  rw [hcard] at havg
  have hpos : (0 : ℝ) ≤ 4 * ((2 : ℝ) ^ N)⁻¹ := by positivity
  calc ∑ i, ‖∑ j ∈ univ.erase i, X i j‖
      ≤ 4 * ((2 : ℝ) ^ N)⁻¹ * ∑ c : Fin N → Bool,
          ∑ i ∈ univ.filter (fun i => c i = true), ‖∑ j ∈ univ.filter (fun j => c j = false), X i j‖ := hid
    _ = 4 * (((2 : ℝ) ^ N)⁻¹ * ∑ c, F c) := by rw [hsum]; ring
    _ ≤ 4 * (L + ε * P) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact havg

end ChaosF.Proofs
