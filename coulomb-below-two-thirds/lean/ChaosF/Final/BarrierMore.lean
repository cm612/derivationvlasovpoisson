module

public import ChaosF.Final.Barrier

/-! # Part F, Section 13: the remaining clauses of `thm:tailbarrier` and `thm:gaussianbarrier`

(a) TeX L13187: "In all cases the lower bound is `exp(-o(p))`." For the Maxwellian case (`gaussian_barrier`, TeX L13314-13323)
the same clause is `gaussian_barrier_exp`: for every `κ > 0`, eventually `P{Λ(t_N) > A p} ≥ exp(-κ p)`, `p = N^a`.
The two cases of `gaussian_barrier` give `exp(-C N^{(a+1-β)/2} log N)` and `c N^{-1} p^{-3}`, and both dominate `exp(-κ p)`.

(b) TeX L13307-13312: "At `ε = o(q/p²)`, including zero, the single-pair bound applies whenever `p → ∞`, and rules out that
confidence as soon as `p/log N → ∞`." `tail_barrier_confidence`: the lower bound `c N^{-1} p^{-6}` of `tail_barrier_pair` is
eventually at least `exp(-κ p)` for each `κ > 0`, hence the confidence `exp(-c' p)` is violated, for every `c' > 0`, infinitely
(eventually) often: `P{Λ(t_N) > A p} > exp(-c' p)`. -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set Filter
open scoped ENNReal Topology

/-- Monotonicity of the lower tail in the bound. -/
theorem ext_tail_mono {N : ℕ} {K : Pos → Pos} {f : ℝ → Phase → ℝ} {t a b b' : ℝ}
    (h : LikelihoodTail N K f t a b) (hb : b' ≤ b) : LikelihoodTail N K f t a b' := by
  obtain ⟨S, hS, hsub, hm⟩ := h
  exact ⟨S, hS, hsub, (ENNReal.ofReal_le_ofReal hb).trans hm⟩

/-- `g = o(p)` gives `exp(-κ p) ≤ exp(-g)` eventually. -/
theorem ext_exp_le_of {p g : ℕ → ℝ} (hp : Tendsto p atTop atTop)
    (hg : Tendsto (fun N : ℕ => g N / p N) atTop (𝓝 0)) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ N : ℕ in atTop, Real.exp (-(κ * p N)) ≤ Real.exp (-g N) := by
  filter_upwards [hg.eventually (gt_mem_nhds hκ), hp.eventually_gt_atTop 0] with N h1 h2
  have h3 : g N < κ * p N := (div_lt_iff₀ h2).1 h1
  exact Real.exp_le_exp.2 (by linarith)

/-- `(log N - k log p)/p → 0` gives `exp(-κ p) ≤ c N^{-1} p^k` eventually (`c > 0`, `k ∈ ℤ`). -/
theorem ext_exp_le_poly {p : ℕ → ℝ} (hp : Tendsto p atTop atTop) (k : ℤ) {c0 : ℝ} (hc : 0 < c0)
    (hlim : Tendsto (fun N : ℕ => (Real.log N - (k : ℝ) * Real.log (p N)) / p N) atTop (𝓝 0))
    {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ N : ℕ in atTop, Real.exp (-(κ * p N)) ≤ c0 * (N : ℝ)⁻¹ * p N ^ k := by
  have h1 : ∀ᶠ N : ℕ in atTop, (Real.log N - (k : ℝ) * Real.log (p N)) / p N < κ / 2 :=
    hlim.eventually (gt_mem_nhds (by linarith))
  have h2 : ∀ᶠ N : ℕ in atTop, |Real.log c0| < κ / 2 * p N := by
    filter_upwards [hp.eventually_gt_atTop (2 * |Real.log c0| / κ)] with N hN
    have e : |Real.log c0| = (2 * |Real.log c0| / κ) * (κ / 2) := by field_simp
    calc |Real.log c0| = (2 * |Real.log c0| / κ) * (κ / 2) := e
      _ < p N * (κ / 2) := mul_lt_mul_of_pos_right hN (by linarith)
      _ = κ / 2 * p N := by ring
  filter_upwards [h1, h2, hp.eventually_gt_atTop 0, eventually_ge_atTop 1] with N hN1 hN2 hN0 hN
  have hpos : 0 < p N := hN0
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlt : Real.log N - (k : ℝ) * Real.log (p N) < κ / 2 * p N := (div_lt_iff₀ hpos).1 hN1
  have hpk : 0 < p N ^ k := zpow_pos hpos k
  have hR : 0 < c0 * (N : ℝ)⁻¹ * p N ^ k := by
    apply mul_pos (mul_pos hc (inv_pos.2 hNpos)) hpk
  have hlog : Real.log (c0 * (N : ℝ)⁻¹ * p N ^ k) =
      Real.log c0 - Real.log N + (k : ℝ) * Real.log (p N) := by
    rw [Real.log_mul (mul_pos hc (inv_pos.2 hNpos)).ne' hpk.ne', Real.log_mul hc.ne' (inv_pos.2 hNpos).ne',
      Real.log_inv, Real.log_zpow]
    ring
  calc Real.exp (-(κ * p N)) ≤ Real.exp (Real.log (c0 * (N : ℝ)⁻¹ * p N ^ k)) := by
        apply Real.exp_le_exp.2
        rw [hlog]
        have := neg_abs_le (Real.log c0)
        have := le_abs_self (Real.log c0)
        linarith
    _ = c0 * (N : ℝ)⁻¹ * p N ^ k := Real.exp_log hR

/-- `log N / N^a → 0` for `a > 0`. -/
theorem ext_log_div_rpow {a : ℝ} (ha : 0 < a) :
    Tendsto (fun N : ℕ => Real.log N / (N : ℝ) ^ a) atTop (𝓝 0) :=
  (isLittleO_log_rpow_atTop ha).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop

/-- `log p / p → 0` for `p → ∞`. -/
theorem ext_log_div_of {p : ℕ → ℝ} (hp : Tendsto p atTop atTop) :
    Tendsto (fun N : ℕ => Real.log (p N) / p N) atTop (𝓝 0) :=
  (Real.isLittleO_log_id_atTop.comp_tendsto hp).tendsto_div_nhds_zero

/-- `C N^b log N / N^a → 0` for `b < a`, `a > 0`. -/
theorem ext_pow_log_div {a b C : ℝ} (ha : 0 < a) (hb : b < a) :
    Tendsto (fun N : ℕ => C * (N : ℝ) ^ b * Real.log N / (N : ℝ) ^ a) atTop (𝓝 0) := by
  have h := (ext_log_div_rpow (show 0 < a - b by linarith)).const_mul C
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  rw [Real.rpow_sub hN0, div_div_eq_mul_div]
  ring

/-- **Exponential clause of `thm:gaussianbarrier` (TeX L13187 for the Maxwellian case).** The two bounds of `gaussian_barrier`
imply: for every `κ > 0` the confidence `P{Λ(t_N) > A p} ≥ exp(-κ p)` holds eventually, `p = N^a`. -/
theorem gaussian_barrier_exp (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (σ : ℝ) (hσ : 0 < σ) (hσ' : σ < 1) (a β : ℝ) (ha : 0 < a) (ha' : a < 1)
    (hβ : 1 / 2 ≤ β) (hab : 1 < a + β) (γ : ℝ) (hγ : 0 < γ) (T pad C₀ c₀ : ℝ) (f : ℝ → Phase → ℝ)
    (hf : ThermalData γ T pad C₀ c₀ f) (A : ℝ) (hA : 0 < A) :
    ∃ (t : ℕ → ℝ) (C c : ℝ) (N₀ : ℕ), TimesToZero t ∧ 0 < C ∧ 0 < c ∧
      (∀ N : ℕ, N₀ ≤ N →
        (β ≤ 1 + a → LikelihoodTail N (barrierForce σ ζ (coreRadius β N)) f (t N) (A * (N : ℝ) ^ a)
          (Real.exp (-(C * (N : ℝ) ^ ((a + 1 - β) / 2) * Real.log N)))) ∧
        (1 + a < β → LikelihoodTail N (barrierForce σ ζ (coreRadius β N)) f (t N) (A * (N : ℝ) ^ a)
          (c * (N : ℝ)⁻¹ * ((N : ℝ) ^ a) ^ (-3 : ℤ)))) ∧
      ∀ κ : ℝ, 0 < κ → ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N →
        LikelihoodTail N (barrierForce σ ζ (coreRadius β N)) f (t N) (A * (N : ℝ) ^ a)
          (Real.exp (-(κ * (N : ℝ) ^ a))) := by
  obtain ⟨t, C, c, N₀, ht, hC, hc, h⟩ :=
    gaussian_barrier ζ hζ σ hσ hσ' a β ha ha' hβ hab γ hγ T pad C₀ c₀ f hf A hA
  refine ⟨t, C, c, N₀, ht, hC, hc, h, fun κ hκ => ?_⟩
  have hpa : Tendsto (fun N : ℕ => (N : ℝ) ^ a) atTop atTop :=
    (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  by_cases hβa : β ≤ 1 + a
  · have hb : (a + 1 - β) / 2 < a := by linarith
    have hg : Tendsto (fun N : ℕ => (C * (N : ℝ) ^ ((a + 1 - β) / 2) * Real.log N) / (N : ℝ) ^ a) atTop (𝓝 0) :=
      ext_pow_log_div ha hb
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.1
      (ext_exp_le_of (g := fun N : ℕ => C * (N : ℝ) ^ ((a + 1 - β) / 2) * Real.log N)
        (p := fun N : ℕ => (N : ℝ) ^ a) hpa hg hκ)
    refine ⟨max N₀ N₁, fun N hN => ?_⟩
    exact ext_tail_mono ((h N ((le_max_left _ _).trans hN)).1 hβa) (hN₁ N ((le_max_right _ _).trans hN))
  · have hβ' : 1 + a < β := lt_of_not_ge hβa
    have hlim3 : Tendsto (fun N : ℕ => (Real.log N - ((-3 : ℤ) : ℝ) * Real.log ((N : ℝ) ^ a)) / (N : ℝ) ^ a)
        atTop (𝓝 0) := by
      have h3 := (ext_log_div_rpow ha).const_mul (1 + 3 * a)
      rw [mul_zero] at h3
      refine h3.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
      rw [Real.log_rpow hN0]
      push_cast
      ring
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (ext_exp_le_poly (p := fun N : ℕ => (N : ℝ) ^ a) hpa (-3)
      (c0 := c) hc hlim3 hκ)
    refine ⟨max N₀ N₁, fun N hN => ?_⟩
    exact ext_tail_mono ((h N ((le_max_left _ _).trans hN)).2 hβ') (hN₁ N ((le_max_right _ _).trans hN))

/-- **Remark L13307-13312 for `thm:tailbarrier`.** For `ε = o(q/p²)` (zero allowed), `p → ∞` and `p/log N → ∞`, the confidence
`exp(-c' p)` is violated: for every `c' > 0` and all large `N`, `P{Λ(t_N) > A p} > exp(-c' p)`. -/
theorem tail_barrier_confidence (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (σ : ℝ) (hσ : 0 < σ) (hσ' : σ < 1) (p ε : ℕ → ℝ)
    (hp : ∀ N, 0 < p N) (hplim : Tendsto p atTop atTop) (hpl : Tendsto (fun N : ℕ => p N / Real.log N) atTop atTop)
    (hε : ∀ N, 0 ≤ ε N) (hεlim : Tendsto (fun N : ℕ => ε N * N * p N ^ 2) atTop (𝓝 0))
    (T pad C₀ c₀ : ℝ) (f : ℝ → Phase → ℝ) (hf : ChaosData T pad C₀ c₀ f) (A : ℝ) (hA : 0 < A) :
    ∃ (t : ℕ → ℝ) (c : ℝ) (N₀ : ℕ), (∀ N, 1 ≤ N → 0 < t N) ∧ Tendsto t atTop (𝓝 0) ∧ 0 < c ∧
      (∀ κ : ℝ, 0 < κ → ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N →
        LikelihoodTail N (barrierForce σ ζ (ε N)) f (t N) (A * p N) (Real.exp (-(κ * p N)))) ∧
      (∀ c' : ℝ, 0 < c' → ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → ∃ S : Set (Config N), MeasurableSet S ∧
        S ⊆ {Z | A * p N < General.likelihood (barrierForce σ ζ (ε N)) f (t N) Z} ∧
        ENNReal.ofReal (Real.exp (-(c' * p N))) < (productLaw f 0 N) S) := by
  obtain ⟨t, c, N₀, ht, htl, hc, h⟩ :=
    tail_barrier_pair ζ hζ σ hσ hσ' p ε hp hplim hε hεlim T pad C₀ c₀ f hf A hA
  have hlog : Tendsto (fun N : ℕ => Real.log N / p N) atTop (𝓝 0) :=
    hpl.inv_tendsto_atTop.congr fun N => inv_div (p N) (Real.log N)
  have hlim6 : Tendsto (fun N : ℕ => (Real.log N - ((-6 : ℤ) : ℝ) * Real.log (p N)) / p N) atTop (𝓝 0) := by
    have h6 := hlog.sub ((ext_log_div_of hplim).const_mul (((-6 : ℤ) : ℝ)))
    simp only [mul_zero, sub_zero] at h6
    refine h6.congr fun N => ?_
    ring
  have key : ∀ κ : ℝ, 0 < κ → ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N →
      LikelihoodTail N (barrierForce σ ζ (ε N)) f (t N) (A * p N) (Real.exp (-(κ * p N))) := by
    intro κ hκ
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (ext_exp_le_poly hplim (-6) hc hlim6 hκ)
    refine ⟨max N₀ N₁, fun N hN => ?_⟩
    exact ext_tail_mono (h N ((le_max_left _ _).trans hN)) (hN₁ N ((le_max_right _ _).trans hN))
  refine ⟨t, c, N₀, ht, htl, hc, key, fun c' hc' => ?_⟩
  obtain ⟨N₁, hN₁⟩ := key (c' / 2) (by linarith)
  refine ⟨N₁, fun N hN => ?_⟩
  obtain ⟨S, hS, hsub, hmass⟩ := hN₁ N hN
  refine ⟨S, hS, hsub, lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).2
    (Real.exp_lt_exp.2 ?_)) hmass⟩
  have := hp N
  nlinarith

end ChaosF
