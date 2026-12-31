module

public import RieszChaos.ProofsB.MaxwellLayer.MxzA
public import RieszChaos.ProofsB.MaxwellLayer.MxeB
public import RieszChaos.Infra.TV
public import RieszChaos.Setting.Measures
public import RieszChaos.Infra.Asymptotics

/-! # The estimate for one sequence of flows and times (TeX 2162–2233)

From the estimate for one time scale `τ` (`MxzOne`) and the uniform bound for the symbols
(`StepUniform`) we get the conclusion `MxzSeq` for sequences of flows and times. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set Topology
open scoped InnerProductSpace ENNReal

namespace RieszChaos.ProofsB.Mxw

/-- The time scale `τ = max (t, N^(-2ω))` attached to the time `t` and the particle number `N`. -/
noncomputable def mxzTau (t : ℝ) (N : ℕ) : ℝ := max t ((N : ℝ) ^ (-2 * coulombOmega))

/-- The admissible time scale for the index `N`: `mxzTau` when it is positive with `2τ ≤ T+1`,
and a fixed value otherwise. -/
noncomputable def mxzSigma (T : ℝ) (hT : 0 < T) (t : ℕ → ℝ) (N : ℕ) :
    {τ : ℝ // 0 < τ ∧ 2 * τ ≤ T + 1} :=
  if h : 0 < mxzTau (t N) N ∧ 2 * mxzTau (t N) N ≤ T + 1 then ⟨mxzTau (t N) N, h⟩
  else ⟨(T + 1) / 4, by constructor <;> linarith⟩

/-- Reindexing a symbol family along a map of indices gives a symbol family. -/
theorem mxz_reindex {ι κ : Type} {T : ℝ} {a : κ → ℝ → Phase → Pos} (ha : SymbolFamily T a)
    (σ : ι → κ) : SymbolFamily T (fun i => a (σ i)) := by
  refine ⟨fun i => ha.each (σ i), fun n => ?_⟩
  obtain ⟨k, C, hC, h⟩ := ha.bound n
  exact ⟨k, C, hC, fun i => h (σ i)⟩

theorem mxz_omega_val : coulombOmega = 19 / 400 := by norm_num [coulombOmega]

/-- Powers of a real power: `(x^a)^n = x^(n a)` for `x ≥ 0`. -/
theorem mxz_rpow_natmul (x : ℝ) (hx : 0 ≤ x) (a : ℝ) (n : ℕ) :
    (x ^ a) ^ n = x ^ ((n : ℝ) * a) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, mul_comm]

/-- The square root of the maximum is at most the sum of the square roots. -/
theorem mxz_sqrt_max (t : ℝ) (ht : 0 ≤ t) (N : ℝ) (hN : 0 ≤ N) (ω : ℝ) :
    Real.sqrt (max t (N ^ (-2 * ω))) ≤ Real.sqrt t + N ^ (-ω) := by
  have hb : 0 ≤ N ^ (-ω) := Real.rpow_nonneg hN _
  have hsq : N ^ (-2 * ω) = (N ^ (-ω)) ^ 2 := by
    rw [mxz_rpow_natmul N hN]; congr 1; push_cast; ring
  rcases max_choice t (N ^ (-2 * ω)) with h | h <;> rw [h]
  · linarith [Real.sqrt_nonneg t]
  · rw [hsq, Real.sqrt_sq hb]; linarith [Real.sqrt_nonneg t]

/-- The cube of a maximum is at most the sum of the cubes. -/
theorem mxz_cube_max (t b : ℝ) (ht : 0 ≤ t) (hb : 0 ≤ b) :
    max t b ^ 3 ≤ t ^ 3 + b ^ 3 := by
  rcases max_choice t b with h | h <;> rw [h]
  · linarith [pow_nonneg hb 3]
  · linarith [pow_nonneg ht 3]

/-- The cube of `N^(-2ω)` times `N^ω` is at most `N^(-ω)`, for `N ≥ 1`. -/
theorem mxz_cube_mul (N : ℝ) (hN : 1 ≤ N) (ω : ℝ) (hω : 0 < ω) :
    (N ^ (-2 * ω)) ^ 3 * N ^ ω ≤ N ^ (-ω) := by
  have hN0 : 0 ≤ N := by linarith
  have hNp : 0 < N := by linarith
  rw [mxz_rpow_natmul N hN0, ← Real.rpow_add hNp]
  apply Real.rpow_le_rpow_of_exponent_le hN
  push_cast; linarith

/-- The purely algebraic core of the estimate of one time scale. -/
theorem mxz_alg (C1 A P a s u q w b3 : ℝ) (hC : 0 ≤ C1) (hA : 1 ≤ A) (hP : 0 ≤ P)
    (ha : 0 ≤ a) (hs : 0 ≤ s) (hu : 0 ≤ u) (hq : q ≤ s + a) (hw : w ≤ u + b3) (hw0 : 0 ≤ w)
    (hb3 : 0 ≤ b3) (hbP : b3 * P ≤ a) :
    C1 * (q + w * (P * A)) ≤ 2 * C1 * A * (a + s + u * P) := by
  have hA0 : 0 ≤ A := by linarith
  have hAP : 0 ≤ P * A := mul_nonneg hP hA0
  have e1 : w * (P * A) ≤ (u + b3) * (P * A) := mul_le_mul_of_nonneg_right hw hAP
  have e2 : b3 * P * A ≤ a * A := mul_le_mul_of_nonneg_right hbP hA0
  have e3 : a ≤ a * A := by nlinarith
  have e4 : s ≤ s * A := by nlinarith
  have e5 : 0 ≤ u * (P * A) := mul_nonneg hu hAP
  have e6 : C1 * q ≤ C1 * (s + a) := mul_le_mul_of_nonneg_left hq hC
  have e7 : C1 * (w * (P * A)) ≤ C1 * ((u + b3) * (P * A)) := mul_le_mul_of_nonneg_left e1 hC
  have e8 : C1 * (b3 * P * A) ≤ C1 * (a * A) := mul_le_mul_of_nonneg_left e2 hC
  have e9 : C1 * a ≤ C1 * (a * A) := mul_le_mul_of_nonneg_left e3 hC
  have e10 : C1 * s ≤ C1 * (s * A) := mul_le_mul_of_nonneg_left e4 hC
  have e11 : 0 ≤ C1 * (u * (P * A)) := mul_nonneg hC e5
  have e12 : 0 ≤ C1 * (a * A) := mul_nonneg hC (mul_nonneg ha hA0)
  have e13 : 0 ≤ C1 * (s * A) := mul_nonneg hC (mul_nonneg hs hA0)
  nlinarith [e6, e7, e8, e9, e10, e11, e12, e13]

/-- The estimate of one time scale in the form needed for `MxzSeq`, with the `τ`-terms expanded. -/
theorem mxz_final_A (C1 ε ω N t τ b : ℝ) (hC : 0 ≤ C1) (hε : 0 ≤ ε) (hN : 1 ≤ N) (ht : 0 ≤ t)
    (hτ : 0 ≤ τ) (hb : 0 ≤ b) (hs : Real.sqrt τ ≤ Real.sqrt t + N ^ (-ω))
    (hc : τ ^ 3 ≤ t ^ 3 + b ^ 3) (hcm : b ^ 3 * N ^ ω ≤ N ^ (-ω)) :
    C1 * (Real.sqrt τ + τ ^ 3 * N ^ (ω + ε)) ≤
      2 * C1 * N ^ ε * (N ^ (-ω) + Real.sqrt t + t ^ 3 * N ^ ω) := by
  have hN0 : 0 < N := by linarith
  have hA : 1 ≤ N ^ ε := Real.one_le_rpow hN hε
  have hP : 0 ≤ N ^ ω := Real.rpow_nonneg hN0.le _
  have ha : 0 ≤ N ^ (-ω) := Real.rpow_nonneg hN0.le _
  have key := mxz_alg C1 (N ^ ε) (N ^ ω) (N ^ (-ω)) (Real.sqrt t) (t ^ 3) (Real.sqrt τ) (τ ^ 3)
    (b ^ 3) hC hA hP ha (Real.sqrt_nonneg t) (pow_nonneg ht 3) hs hc (pow_nonneg hτ 3)
    (pow_nonneg hb 3) (by linarith [hcm, mul_comm (b ^ 3) (N ^ ω)])
  rw [Real.rpow_add hN0]
  exact key

/-- The cut-off `N^(-ω/3)` is eventually small. -/
theorem mxz_small_eventually (T : ℝ) (hT : 0 < T) :
    ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (-coulombOmega / 3) < (T + 1) / 2 := by
  have hω : 0 < coulombOmega / 3 := by have := coulombOmega_pos; linarith
  have h1 : Tendsto (fun x : ℝ => x ^ (-(coulombOmega / 3))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop hω
  have h2 := h1.comp tendsto_natCast_atTop_atTop
  have h3 := h2.eventually (gt_mem_nhds (show (0 : ℝ) < (T + 1) / 2 by linarith))
  filter_upwards [h3] with N hN
  rw [neg_div]
  exact hN

/-- The exponent `1 - 3ω` is positive, so `N^(1-3ω)` is eventually at least two. -/
theorem mxz_large_eventually : ∀ᶠ N : ℕ in atTop, (2 : ℝ) ≤ (N : ℝ) ^ (1 + -(3 * coulombOmega)) := by
  have hpos : 0 < 1 + -(3 * coulombOmega) := by rw [mxz_omega_val]; norm_num
  have h1 : Tendsto (fun x : ℝ => x ^ (1 + -(3 * coulombOmega))) atTop atTop :=
    tendsto_rpow_atTop hpos
  have h2 := h1.comp tendsto_natCast_atTop_atTop
  filter_upwards [h2.eventually_ge_atTop 2] with N hN
  exact hN

/-- The condition `2 r ≤ τ` of the estimate for one time scale, when `τ ≥ N^(-2ω)`. -/
theorem mxz_rad_le (N : ℕ) (hN : 1 ≤ N) (τ : ℝ) (hτ : (N : ℝ) ^ (-2 * coulombOmega) ≤ τ)
    (hE : 2 ≤ (N : ℝ) ^ (1 + -(3 * coulombOmega))) : 2 * rad N τ ≤ τ := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : 0 < (N : ℝ) := by linarith
  have hx : 0 < (N : ℝ) ^ (-coulombOmega) := Real.rpow_pos_of_pos hN0 _
  have hx2 : ((N : ℝ) ^ (-coulombOmega)) ^ 2 ≤ τ := by
    have e : ((N : ℝ) ^ (-coulombOmega)) ^ 2 = (N : ℝ) ^ (-2 * coulombOmega) := by
      rw [mxz_rpow_natmul _ hN0.le]; congr 1; push_cast; ring
    rw [e]; exact hτ
  have hsx : (N : ℝ) ^ (-coulombOmega) ≤ Real.sqrt τ := by
    have := Real.sqrt_le_sqrt hx2
    rwa [Real.sqrt_sq hx.le] at this
  have hcube : ((N : ℝ) ^ (-coulombOmega)) ^ 3 ≤ τ * Real.sqrt τ := by
    have h0 : ((N : ℝ) ^ (-coulombOmega)) ^ 3 =
        ((N : ℝ) ^ (-coulombOmega)) ^ 2 * (N : ℝ) ^ (-coulombOmega) := by ring
    rw [h0]; exact mul_le_mul hx2 hsx hx.le (le_trans (sq_nonneg _) hx2)
  have hE' : (N : ℝ) ^ (1 + -(3 * coulombOmega)) = (N : ℝ) * ((N : ℝ) ^ (-coulombOmega)) ^ 3 := by
    rw [Real.rpow_add hN0, Real.rpow_one, mxz_rpow_natmul _ hN0.le,
      show -(3 * coulombOmega) = ((3 : ℕ) : ℝ) * (-coulombOmega) by push_cast; ring]
  rw [hE'] at hE
  have hkey : 2 ≤ τ * ((N : ℝ) * Real.sqrt τ) := by
    have := mul_le_mul_of_nonneg_left hcube hN0.le
    nlinarith [this, hE]
  have hsτ : 0 < Real.sqrt τ := lt_of_lt_of_le hx hsx
  have hden : 0 < (N : ℝ) * Real.sqrt τ := mul_pos hN0 hsτ
  unfold rad
  rw [show 2 * ((N : ℝ) * Real.sqrt τ)⁻¹ = 2 / ((N : ℝ) * Real.sqrt τ) by ring,
    div_le_iff₀ hden]
  linarith [hkey]

/-- The conclusion for sequences of flows and times, from one time scale. -/
theorem mxz_seq (h0 : StepProfile) (h1 : StepTaylor) (h2 : StepUniform) (ho : MxzOne) : MxzSeq := by
  intro β T ρ₀ f hM hSI ε hε S hS t ht
  have hT : 0 < T := hM.hT
  have hP : PolyProfile T f := h0 hM
  obtain ⟨c, hc, hcb, a, ha, hexp⟩ := h1 hM
  obtain ⟨G, hG0, hG⟩ :=
    h2 hP hSI (fun N => a (mxzSigma T hT t N)) (mxz_reindex ha (fun N => mxzSigma T hT t N))
      S hS ε hε
  obtain ⟨C1, hC1, hCb⟩ := ho hM c a hc hcb ha hexp G hG0 ε hε
  refine ⟨max (2 * C1) 1, le_trans zero_le_one (le_max_right _ _), ?_⟩
  filter_upwards [hG, eventually_ge_atTop 1, mxz_small_eventually T hT, mxz_large_eventually]
    with N hGN hN1 hE3 hE4
  have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hN0 : (0 : ℝ) ≤ N := by linarith
  have hω := coulombOmega_pos
  have hb_pos : 0 < (N : ℝ) ^ (-2 * coulombOmega) := Real.rpow_pos_of_pos (by linarith) _
  have hτ_ge_b : (N : ℝ) ^ (-2 * coulombOmega) ≤ mxzTau (t N) N := le_max_right _ _
  have hτpos : 0 < mxzTau (t N) N := lt_of_lt_of_le hb_pos hτ_ge_b
  have htτ : t N ≤ mxzTau (t N) N := le_max_left _ _
  have ht0 : 0 ≤ t N := (ht N).1
  have htT : t N ≤ T := (ht N).2
  have hR0 : 0 ≤ (N : ℝ) ^ (-coulombOmega) + Real.sqrt (t N) +
      t N ^ 3 * (N : ℝ) ^ coulombOmega :=
    add_nonneg (add_nonneg (Real.rpow_nonneg hN0 _) (Real.sqrt_nonneg _))
      (mul_nonneg (pow_nonneg ht0 3) (Real.rpow_nonneg hN0 _))
  have hεpos : 0 ≤ ε := hε.le
  have hNε : 0 ≤ (N : ℝ) ^ ε := Real.rpow_nonneg hN0 _
  by_cases hA : mxzTau (t N) N ≤ (N : ℝ) ^ (-coulombOmega / 3)
  · -- Case A: the time scale is small, and the estimate of one time scale applies.
    have hle1 : (N : ℝ) ^ (-coulombOmega / 3) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hN1' (by linarith)
    have hτ1 : mxzTau (t N) N ≤ 1 := hA.trans hle1
    have h2τ : 2 * mxzTau (t N) N ≤ T + 1 := by linarith
    have hσ : mxzSigma T hT t N = ⟨mxzTau (t N) N, hτpos, h2τ⟩ := by
      unfold mxzSigma; rw [dif_pos ⟨hτpos, h2τ⟩]
    have hGN' : Good T f ε (S N) (a (mxzSigma T hT t N)) G := hGN
    rw [hσ] at hGN'
    have hrad : 2 * rad N (mxzTau (t N) N) ≤ mxzTau (t N) N :=
      mxz_rad_le N hN1 _ hτ_ge_b hE4
    have hD := hCb N (S N) (hS N) ⟨mxzTau (t N) N, hτpos, h2τ⟩ hN1 hτ1 hA hrad hGN'
      (t N) ht0 htT htτ
    have hs := mxz_sqrt_max (t N) ht0 (N : ℝ) hN0 coulombOmega
    have hc := mxz_cube_max (t N) ((N : ℝ) ^ (-2 * coulombOmega)) ht0 (Real.rpow_nonneg hN0 _)
    have hcm := mxz_cube_mul (N : ℝ) hN1' coulombOmega hω
    have hfin := mxz_final_A C1 ε coulombOmega (N : ℝ) (t N) (mxzTau (t N) N)
      ((N : ℝ) ^ (-2 * coulombOmega)) hC1 hεpos hN1' ht0 hτpos.le (Real.rpow_nonneg hN0 _)
      hs hc hcm
    refine le_trans hD (le_trans hfin ?_)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hNε) hR0
  · -- Case B: the time scale is large, the distance is at most one.
    push Not at hA
    have hb_le : (N : ℝ) ^ (-2 * coulombOmega) ≤ (N : ℝ) ^ (-coulombOmega / 3) :=
      Real.rpow_le_rpow_of_exponent_le hN1' (by linarith)
    have ht_eq : mxzTau (t N) N = t N := by
      rcases max_choice (t N) ((N : ℝ) ^ (-2 * coulombOmega)) with h | h
      · unfold mxzTau; rw [h]
      · exfalso
        have h' : mxzTau (t N) N = (N : ℝ) ^ (-2 * coulombOmega) := by unfold mxzTau; exact h
        linarith
    rw [ht_eq] at hA
    have hx0 : 0 ≤ (N : ℝ) ^ (-coulombOmega / 3) := Real.rpow_nonneg hN0 _
    have hcube3 : ((N : ℝ) ^ (-coulombOmega / 3)) ^ 3 = (N : ℝ) ^ (-coulombOmega) := by
      rw [mxz_rpow_natmul _ hN0]; congr 1; push_cast; ring
    have hlt : (N : ℝ) ^ (-coulombOmega) < t N ^ 3 := by
      rw [← hcube3]; exact pow_lt_pow_left₀ hA hx0 (by norm_num)
    have hprod : (N : ℝ) ^ (-coulombOmega) * (N : ℝ) ^ coulombOmega = 1 := by
      rw [← Real.rpow_add (by linarith)]; simp
    have hR1 : 1 ≤ (N : ℝ) ^ (-coulombOmega) + Real.sqrt (t N) +
        t N ^ 3 * (N : ℝ) ^ coulombOmega := by
      have : 1 < t N ^ 3 * (N : ℝ) ^ coulombOmega := by
        have hpos : 0 < (N : ℝ) ^ coulombOmega := Real.rpow_pos_of_pos (by linarith) _
        nlinarith [hlt, hprod, hpos]
      linarith [Real.sqrt_nonneg (t N), Real.rpow_nonneg hN0 (-coulombOmega)]
    have hprob0 : IsProbabilityMeasure (oneParticleMeasure (f 0)) := mxe_prob_zero hP
    have : IsProbabilityMeasure (initialProductLaw (f 0) N) :=
      isProbabilityMeasure_initialProductLaw hprob0
    have hpart : IsProbabilityMeasure (particleLaw (S N) (f 0) (t N)) :=
      isProbabilityMeasure_particleLaw inferInstance (S N) (t N)
    obtain ⟨Φ, hΦ⟩ := mxe_frame hP
    have hmem : t N ∈ profileTimeInterval T := ⟨ht0, by linarith⟩
    have hone : IsProbabilityMeasure (oneParticleMeasure (f (t N))) :=
      mxe_prob hP hΦ hmem
    have : IsProbabilityMeasure (productLaw f (t N) N) := isProbabilityMeasure_productLaw hone
    have h1le := tvDistPaper_le_one (particleLaw (S N) (f 0) (t N)) (productLaw f (t N) N)
    have hA1 : 1 ≤ (N : ℝ) ^ ε := Real.one_le_rpow hN1' hε.le
    have hK : 1 ≤ max (2 * C1) 1 := le_max_right _ _
    have hbig := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hK hA1) hR1
    exact h1le.trans hbig

end RieszChaos.ProofsB.Mxw
