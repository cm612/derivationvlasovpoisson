module

public import RieszChaos.Soft.TheoremSoft
public import RieszChaos.ProofsB.VarCor.VarCorSoftA

/-! # The soft full-law equivalence (TeX 3043-3045, `soft_full_law_iff`) -/

@[expose] public section
open MeasureTheory Filter Set Topology

namespace RieszChaos.ProofsB

lemma vcor_conc_eq (x : ℝ) :
    RieszChaos.Concentration.standardNormalCDF x = standardNormalCDF x := rfl

lemma vcor_logScale_nonneg {σ : ℝ} (hσ : 0 < σ) (N : ℕ) : 0 ≤ softLogScale σ N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [softLogScale, softCutoffScale, Real.zero_rpow (neg_ne_zero.2 hσ.ne')]
  · rw [vcor_logScale σ hN]
    exact mul_nonneg hσ.le (Real.log_natCast_nonneg N)

/-- Two-sided linear comparison transfers vanishing: `a x_N ≤ y_N ≤ b x_N` eventually. -/
lemma vcor_sandwich_zero {x y : ℕ → ℝ} {a b : ℝ} (ha : 0 < a)
    (hx0 : ∀ N, 0 ≤ x N) (hs : ∀ᶠ N in atTop, a * x N ≤ y N ∧ y N ≤ b * x N) :
    Tendsto y atTop (𝓝 0) ↔ Tendsto x atTop (𝓝 0) := by
  constructor
  · intro hy
    have h1 : Tendsto (fun N => a⁻¹ * y N) atTop (𝓝 0) := by
      simpa using hy.const_mul a⁻¹
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
      (Eventually.of_forall hx0) ?_
    filter_upwards [hs] with N hN
    have := mul_le_mul_of_nonneg_left hN.1 (inv_nonneg.2 ha.le)
    rwa [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul] at this
  · intro hx
    have h1 : Tendsto (fun N => b * x N) atTop (𝓝 0) := by
      simpa using hx.const_mul b
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
    · filter_upwards [hs] with N hN
      exact le_trans (mul_nonneg ha.le (hx0 N)) hN.1
    · filter_upwards [hs] with N hN
      exact hN.2

lemma vcor_const_mul_zero_iff {z u : ℕ → ℝ} {κ : ℝ} (hκ : 0 < κ)
    (h : ∀ᶠ N in atTop, z N = κ * u N) :
    Tendsto z atTop (𝓝 0) ↔ Tendsto u atTop (𝓝 0) := by
  constructor
  · intro hz
    have h1 : Tendsto (fun N => κ⁻¹ * z N) atTop (𝓝 0) := by
      simpa using hz.const_mul κ⁻¹
    refine Tendsto.congr' ?_ h1
    filter_upwards [h] with N hN
    rw [hN, ← mul_assoc, inv_mul_cancel₀ hκ.ne', one_mul]
  · intro hu
    have h1 : Tendsto (fun N => κ * u N) atTop (𝓝 0) := by
      simpa using hu.const_mul κ
    exact Tendsto.congr' (h.mono fun N hN => hN.symm) h1

lemma vcor_const_mul_atTop_iff {z u : ℕ → ℝ} {κ : ℝ} (hκ : 0 < κ)
    (h : ∀ᶠ N in atTop, z N = κ * u N) :
    Tendsto z atTop atTop ↔ Tendsto u atTop atTop := by
  constructor
  · intro hz
    refine Tendsto.congr' ?_ (hz.const_mul_atTop (inv_pos.2 hκ))
    filter_upwards [h] with N hN
    rw [hN, ← mul_assoc, inv_mul_cancel₀ hκ.ne', one_mul]
  · intro hu
    exact Tendsto.congr' (h.mono fun N hN => hN.symm) (hu.const_mul_atTop hκ)

/-- The main term at `k = N` (`t` fixed in the sequence): `→ 0` iff `t_N log N → 0`. -/
lemma vcor_main_zero_iff {σ T c C : ℝ} {β : ℝ → ℝ} {t : ℕ → ℝ} (hσ : 0 < σ) (hc : 0 < c)
    (hβ : ∀ s ∈ Icc (0 : ℝ) T, c * s ≤ β s ∧ β s ≤ C * s) (ht : ∀ N, t N ∈ Icc (0 : ℝ) T) :
    Tendsto (fun N => softTVMainTerm σ β N N (t N)) atTop (𝓝 0) ↔
      Tendsto (fun N : ℕ => t N * Real.log N) atTop (𝓝 0) := by
  have heq : (fun N : ℕ => softTVMainTerm σ β N N (t N)) =ᶠ[atTop]
      (fun N : ℕ => 2 * standardNormalCDF (Real.sqrt (softLogScale σ N * β (t N) / 2)) - 1) := by
    filter_upwards [eventually_gt_atTop 0] with N hN
    unfold softTVMainTerm
    rw [vcor_conc_eq, div_self (Nat.cast_ne_zero.2 hN.ne'), one_mul]
  have hu0 : ∀ N, 0 ≤ softLogScale σ N * β (t N) / 2 := fun N => by
    have hb0 : 0 ≤ β (t N) := le_trans (mul_nonneg hc.le (ht N).1) (hβ _ (ht N)).1
    exact div_nonneg (mul_nonneg (vcor_logScale_nonneg hσ N) hb0) (by norm_num)
  refine (tendsto_congr' heq).trans ((vcor_twoPhi_zero_iff
    (z := fun N => Real.sqrt (softLogScale σ N * β (t N) / 2))
    (fun N => Real.sqrt_nonneg _)).trans ?_)
  refine (vcor_sqrt_zero_iff (u := fun N => softLogScale σ N * β (t N) / 2) hu0).trans ?_
  refine vcor_sandwich_zero (x := fun N : ℕ => t N * Real.log N)
    (y := fun N : ℕ => softLogScale σ N * β (t N) / 2)
    (a := σ * c / 2) (b := σ * C / 2) (div_pos (mul_pos hσ hc) two_pos)
    (fun N => mul_nonneg (ht N).1 (Real.log_natCast_nonneg N)) ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  obtain ⟨h1, h2⟩ := hβ (t N) (ht N)
  have hL := Real.log_natCast_nonneg N
  rw [vcor_logScale σ hN]
  constructor
  · nlinarith [mul_nonneg (mul_nonneg hσ.le hL) (sub_nonneg.2 h1)]
  · nlinarith [mul_nonneg (mul_nonneg hσ.le hL) (sub_nonneg.2 h2)]

/-- The main term at fixed positive `t` and `k ≤ N`: `z_N = κ · k√(log N)/N` with `κ > 0`. -/
lemma vcor_fixed_eventually {σ : ℝ} {β : ℝ → ℝ} {t : ℝ}
    (k : ℕ → ℕ) :
    ∀ᶠ N : ℕ in atTop, (k N : ℝ) / N * Real.sqrt (softLogScale σ N * β t / 2) =
      Real.sqrt (σ * β t / 2) * ((k N : ℝ) * Real.sqrt (Real.log N) / N) := by
  filter_upwards [eventually_gt_atTop 0] with N hN
  rw [vcor_logScale σ hN]
  have e : σ * Real.log N * β t / 2 = Real.log N * (σ * β t / 2) := by ring
  rw [e, Real.sqrt_mul (Real.log_natCast_nonneg N)]
  ring

lemma vcor_fixed_nonneg {σ : ℝ} {β : ℝ → ℝ} {t : ℝ} (k : ℕ → ℕ) (N : ℕ) :
    0 ≤ (k N : ℝ) / N * Real.sqrt (softLogScale σ N * β t / 2) :=
  mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Real.sqrt_nonneg _)

/-- Fixed-time transition at `→ 0`. -/
lemma vcor_fixed_zero_iff {σ : ℝ} {β : ℝ → ℝ} {t : ℝ} (hσ : 0 < σ) (hbt : 0 < β t)
    (k : ℕ → ℕ) :
    Tendsto (fun N => softTVMainTerm σ β N (k N) t) atTop (𝓝 0) ↔
      Tendsto (fun N : ℕ => (k N : ℝ) * Real.sqrt (Real.log N) / N) atTop (𝓝 0) := by
  have hκ : 0 < Real.sqrt (σ * β t / 2) :=
    Real.sqrt_pos.2 (div_pos (mul_pos hσ hbt) two_pos)
  have hmain : (fun N => softTVMainTerm σ β N (k N) t) = fun N =>
      2 * standardNormalCDF ((k N : ℝ) / N * Real.sqrt (softLogScale σ N * β t / 2)) - 1 := by
    funext N
    unfold softTVMainTerm
    rw [vcor_conc_eq]
  rw [hmain]
  refine (vcor_twoPhi_zero_iff (z := fun N => (k N : ℝ) / N *
    Real.sqrt (softLogScale σ N * β t / 2)) (vcor_fixed_nonneg k)).trans ?_
  exact vcor_const_mul_zero_iff hκ (vcor_fixed_eventually k)

/-- Fixed-time transition at `→ 1`. -/
lemma vcor_fixed_one_iff {σ : ℝ} {β : ℝ → ℝ} {t : ℝ} (hσ : 0 < σ) (hbt : 0 < β t)
    (k : ℕ → ℕ) :
    Tendsto (fun N => softTVMainTerm σ β N (k N) t) atTop (𝓝 1) ↔
      Tendsto (fun N : ℕ => (k N : ℝ) * Real.sqrt (Real.log N) / N) atTop atTop := by
  have hκ : 0 < Real.sqrt (σ * β t / 2) :=
    Real.sqrt_pos.2 (div_pos (mul_pos hσ hbt) two_pos)
  have hmain : (fun N => softTVMainTerm σ β N (k N) t) = fun N =>
      2 * standardNormalCDF ((k N : ℝ) / N * Real.sqrt (softLogScale σ N * β t / 2)) - 1 := by
    funext N
    unfold softTVMainTerm
    rw [vcor_conc_eq]
  rw [hmain]
  refine (vcor_twoPhi_one_iff (z := fun N => (k N : ℝ) / N *
    Real.sqrt (softLogScale σ N * β t / 2)) (vcor_fixed_nonneg k)).trans ?_
  exact vcor_const_mul_atTop_iff hκ (vcor_fixed_eventually k)

end RieszChaos.ProofsB

namespace RieszChaos

/-- TeX 3043-3045: on `[0,T]` the full law approaches the product if and only if `t ℓ → 0`. -/
theorem soft_full_law_iff :
    ∀ (σ T0 : ℝ) (χ : ℝ → ℝ) (B : SoftBounds),
      0 < σ → σ < 1 / 3 → 0 < T0 → SmoothCutoff χ → ∃ T : ℝ, 0 < T ∧ T ≤ T0 ∧
        ∀ (f : ℝ → Phase → ℝ) (fd : ℕ → ℝ → Phase → ℝ) (h : SoftSetup σ T0 χ B f fd)
          (S : (N : ℕ) → ℝ → Config N → Config N),
          (∀ N, IsRegularisedParticleFlow χ (softCutoffScale σ N) (S N)) →
          SoftTheoremConclusion h T ∧
          (∀ tSeq : ℕ → ℝ, (∀ N, tSeq N ∈ Icc (0 : ℝ) T) →
            (Tendsto (fun N => tvDistPaper (particleLaw (S N) (f 0) (tSeq N))
                (productLaw (fd N) (tSeq N) N)) atTop (𝓝 0) ↔
              Tendsto (fun N : ℕ => tSeq N * Real.log N) atTop (𝓝 0))) ∧
          -- the transition at a fixed positive time, for `k ≤ N` of order `N / √(log N)`
          ∀ t ∈ Ioc (0 : ℝ) T, ∀ (k : ℕ → ℕ) (hk : ∀ N, k N ≤ N), (∀ᶠ N in atTop, 1 ≤ k N) →
            ((Tendsto (fun N => tvDistPaper (marginalLaw (S N) (f 0) t (k N) (hk N))
                (productLaw (fd N) t (k N))) atTop (𝓝 0) ↔
              Tendsto (fun N : ℕ => (k N : ℝ) * Real.sqrt (Real.log N) / N) atTop (𝓝 0)) ∧
            (Tendsto (fun N => tvDistPaper (marginalLaw (S N) (f 0) t (k N) (hk N))
                (productLaw (fd N) t (k N))) atTop (𝓝 1) ↔
              Tendsto (fun N : ℕ => (k N : ℝ) * Real.sqrt (Real.log N) / N) atTop atTop)) := by
  intro σ T0 χ B hσ0 hσ hT0 hχ
  obtain ⟨T, hT, hTT0, hall⟩ := theorem_soft σ T0 χ B hσ0 hσ hT0 hχ
  refine ⟨T, hT, hTT0, fun f fd h S hS => ?_⟩
  have hconcl := hall f fd h
  have hU := hconcl.2 S hS
  obtain ⟨c, C, hc, hβ⟩ := ProofsB.vcor_beta_linear h.limitingLegacy hT hTT0
  refine ⟨hconcl, ?_, ?_⟩
  · intro tSeq ht
    have hclose : ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop,
        |tvDistPaper (particleLaw (S N) (f 0) (tSeq N)) (productLaw (fd N) (tSeq N) N) -
          softTVMainTerm σ (softBeta f) N N (tSeq N)| ≤ ε := by
      intro ε hε
      filter_upwards [hU ε hε, eventually_gt_atTop 0] with N hN hN0
      have := hN (tSeq N) (ht N) N le_rfl hN0
      unfold softTVError at this
      rw [marginalLaw_self] at this
      exact this
    refine (ProofsB.vcor_close_iff hclose 0).trans ?_
    exact ProofsB.vcor_main_zero_iff hσ0 hc hβ ht
  · intro t ht k hk hk1
    have hIcc : t ∈ Icc (0 : ℝ) T := Ioc_subset_Icc_self ht
    have hclose : ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop,
        |tvDistPaper (marginalLaw (S N) (f 0) t (k N) (hk N)) (productLaw (fd N) t (k N)) -
          softTVMainTerm σ (softBeta f) N (k N) t| ≤ ε := by
      intro ε hε
      filter_upwards [hU ε hε, hk1] with N hN hN1
      have := hN t hIcc (k N) (hk N) hN1
      unfold softTVError at this
      exact this
    have hβt : 0 < softBeta f t := lt_of_lt_of_le (mul_pos hc ht.1) ((hβ t hIcc).1)
    exact ⟨(ProofsB.vcor_close_iff hclose 0).trans (ProofsB.vcor_fixed_zero_iff hσ0 hβt k),
      (ProofsB.vcor_close_iff hclose 1).trans (ProofsB.vcor_fixed_one_iff hσ0 hβt k)⟩

end RieszChaos
