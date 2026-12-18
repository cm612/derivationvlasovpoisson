module

public import CoulombCutoff.Long.S7Fluct.HighFreqGauss

/-!
# High frequencies and the Gaussian majorant (rev3 §7)

Realises the high-frequency estimate of the proof of Theorem 4 (rev3 L2289-2305; node B.7.6,
R3.7.6): for `R ≥ R_*` majorise the indicator of `|ξ| ≤ 2R` by `exp(4 - |ξ|²/R²)`; Gaussian
integration for the empirical part and Plancherel for `f_t` yield, on the event of `ball_count_bound`,
`R^{-6} ∫_{|ξ|≤2R} |Z^♯(t,ξ)|² dξ ≲ N⁻¹ ∑_{i,j} e^{-R²|S_t(Z_i(t)) - S_t(Z_j(t))|²/4} + N R^{-6} ≲_D 1`
(a ball of radius `k/R` is covered by `O((1+k)⁶)` balls of radius `1/R`; on the exception use the
bound `O(N)`); integrating below `R_*` and summing dyadically above, with the deterministic bound
beyond `N^a`, gives the mean square error `≲_r (log N) R_*^{-min(4, 2r-6)} + N^{1-a(2r-6)}`;
"choosing `a` large and `κ` small gives the asserted rate".

Lean form:
* `gaussian_majorant`: `1_{|ξ| ≤ 2R} ≤ e^{4 - |ξ|²/R²}` pointwise;
* `high_frequency_bound`: for a configuration `Z` of `N` points with at most `Cb` points
  `S_t(z_i)` in every Euclidean ball of radius `1/R_*` (the event of `ball_count_bound`, with its
  constant `Cb` as hypothesis), every `R ≥ R_*` and `t ∈ [0,T]`:
  `R^{-6} ∫_{|ξ|≤2R} |Z^♯|² ≤ C (N⁻¹ ∑_{i,j} e^{-R²|S_t z_i - S_t z_j|²/4} + N R^{-6})` and
  `N⁻¹ ∑_{i,j} e^{-R²|S_t z_i - S_t z_j|²/4} ≤ C_{Cb}`; `C` depends on the solution only through
  the datum (Plancherel for `f_t`, `‖f_t‖_{L²}` bounded);
* `high_frequency_tail`: on the same event, `∫_{|ξ| > R_*} |Z^♯|² ⟨ξ⟩^{-2r} ≤ C R_*^{6-2r}`, by
  dyadic summation of `high_frequency_bound` over `R = 2^k R_*` (`N R_*^{-6} ≤ 1`);
* `fluct_rate_mean_square`: for `r > 3`, `a > 1`, `E sup_t ‖𝒵_N(t) - 𝒴_N(t)‖²_{H^{-r}} ≤
  C ((log N) R_*^{-min(4, 2r-6)} + N^{1-a(2r-6)})` (`HNeg r` norm, junk-free: both are elements of
  `HNeg r` for `r > 3`);
* `rate_exponent_inequality`: for `a` large and `κ` small this is `≤ C N^{-(1-2α_β) min(1, (r-3)/2) + 2ν}`
  (so its square root is the asserted `N^{-(1/2-α_β) min(1,(r-3)/2) + ν}`).

Differs from the paper: the high-frequency bound is stated deterministically given the ball counts
(the probability enters through `ball_count_bound`); `C_{Cb}` depends on `Cb` and `C` on the datum;
the thresholds `a₀, κ₀` in `rate_exponent_inequality` are existential, "`a` large, `κ` small".
In the proof of `high_frequency_bound` (`HighFreqGauss.lean`) Plancherel for `f_t` is replaced by
an explicit Gaussian integral using `‖f_t‖_∞ ≤ M` (from `vp_bounds_long`), the cross term is removed
with a factor 2, and the ball covering is replaced by averaging over balls.

Main declarations: `gaussian_majorant`, `high_frequency_bound`, `fluct_rate_mean_square`,
`rate_exponent_inequality`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- The Gaussian majorant `1_{|ξ| ≤ 2R} ≤ exp(4 - |ξ|²/R²)` (rev3 L2291-2293; B.7.6). -/
theorem gaussian_majorant {R : ℝ} (hR : 0 < R) (ξ : Phase) :
    Set.indicator {ξ : Phase | Real.sqrt (phaseNormSq ξ) ≤ 2 * R} (fun _ => (1 : ℝ)) ξ ≤
      Real.exp (4 - phaseNormSq ξ / R ^ 2) := by
  by_cases h : ξ ∈ {ξ : Phase | Real.sqrt (phaseNormSq ξ) ≤ 2 * R}
  · rw [Set.indicator_of_mem h]
    simp only [Set.mem_ofPred_eq] at h
    have hp0 := HighFreqGauss.phaseNormSq_nonneg ξ
    have hp : phaseNormSq ξ ≤ 4 * R ^ 2 := by
      have h1 := Real.sq_sqrt hp0
      have h2 := Real.sqrt_nonneg (phaseNormSq ξ)
      nlinarith
    apply Real.one_le_exp
    have : phaseNormSq ξ / R ^ 2 ≤ 4 := by rw [div_le_iff₀ (by positivity)]; linarith
    linarith
  · rw [Set.indicator_of_notMem h]
    exact (Real.exp_pos _).le

/-- **High-frequency bound** (rev3 L2291-2300, R3.7.6; B.7.6); see the module docstring. Proof in
`HighFreqGauss.lean` (`high_frequency_bound_aux`). -/
theorem high_frequency_bound :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T : ℝ, 0 < T → ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
      IsLongDatum W n fin → ∀ β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25),
      ∀ κ ∈ Set.Ioo (0 : ℝ) (1 / 100000), ∀ Cb : ℝ, ∃ C C' : ℝ,
      ∀ f : ℝ → Phase → ℝ, IsClassicalVPSolution ω f → f 0 = fin →
      ∀ N : ℕ, 2 ≤ N → ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ Z : Config N,
        (∀ ζ : Phase, ((Finset.univ.filter (fun i : Fin N =>
            phaseNormSq (xShear (-t) (Z i) - ζ) < (rStar β κ N)⁻¹ ^ 2)).card : ℝ) ≤ Cb) →
        ∀ R : ℝ, rStar β κ N ≤ R →
          (R ^ (-(6 : ℝ)) * ∫ ξ in {ξ : Phase | Real.sqrt (phaseNormSq ξ) ≤ 2 * R},
              ‖zSharp f t Z ξ‖ ^ 2 ≤
            C * ((N : ℝ)⁻¹ * ∑ i, ∑ j, Real.exp (-(R ^ 2 *
                phaseNormSq (xShear (-t) (Z i) - xShear (-t) (Z j)) / 4)) +
              N * R ^ (-(6 : ℝ)))) ∧
          ((N : ℝ)⁻¹ * ∑ i, ∑ j, Real.exp (-(R ^ 2 *
              phaseNormSq (xShear (-t) (Z i) - xShear (-t) (Z j)) / 4)) ≤ C') := by
  exact HighFreqGauss.high_frequency_bound_aux

/-- **High frequencies of `Z^♯` on the ball-count event** (rev3 L2289-2303, R3.7.6; B.7.6): on the
event of `ball_count_bound` (at most `Cb` marks `S_t z_i` in every ball of radius
`1/R_*`), `∫_{|ξ| > R_*} |Z^♯(t, ξ)|² ⟨ξ⟩^{-2r} dξ ≤ C R_*^{6-2r}`.
Proof ("summing dyadically above", L2302): split `{|ξ| > R_*}` into the shells
`{2^k R_* ≤ |ξ| ≤ 2^{k+1} R_*}`, `k ≥ 0`; on the `k`-th shell `⟨ξ⟩^{-2r} ≤ (2^k R_*)^{-2r}` and, by
`high_frequency_bound` with `R = 2^k R_* ≥ R_*`,
`∫_{|ξ| ≤ 2R} |Z^♯|² ≤ C R⁶ (C' + N R^{-6}) ≤ C (C' + 1) R⁶` (`N R_*^{-6} ≤ 1`, `rStar_exponents`);
summing, `≤ C (C' + 1) R_*^{6-2r} ∑_k 2^{(6-2r)k}`, a convergent geometric series for `r > 3`. -/
theorem high_frequency_tail :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T : ℝ, 0 < T → ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
      IsLongDatum W n fin → ∀ β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25),
      ∀ κ ∈ Set.Ioo (0 : ℝ) (1 / 100000), ∀ Cb r : ℝ, 3 < r → ∃ C : ℝ,
      ∀ f : ℝ → Phase → ℝ, IsClassicalVPSolution ω f → f 0 = fin →
      ∀ N : ℕ, 2 ≤ N → ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ Z : Config N,
        (∀ ζ : Phase, ((Finset.univ.filter (fun i : Fin N =>
            phaseNormSq (xShear (-t) (Z i) - ζ) < (rStar β κ N)⁻¹ ^ 2)).card : ℝ) ≤ Cb) →
        ∫⁻ ξ in {ξ : Phase | rStar β κ N < Real.sqrt (phaseNormSq ξ)},
            ENNReal.ofReal ((1 + phaseNormSq ξ) ^ (-r)) * ENNReal.ofReal (‖zSharp f t Z ξ‖ ^ 2) ≤
          ENNReal.ofReal (C * rStar β κ N ^ (6 - 2 * r)) := by
  intro ω hω T hT W n fin hfin β hβ κ hκ Cb r hr
  obtain ⟨C, C', hCC⟩ := high_frequency_bound ω hω T hT W n fin hfin β hβ κ hκ Cb
  obtain ⟨c, hc0, hRS⟩ := rStar_exponents hβ hκ
  set q : ℝ := (2 : ℝ) ^ (6 - 2 * r) with hqdef
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  set D : ℝ := max C 0 * (max C' 0 + 1) with hDdef
  have hD : 0 ≤ D := by positivity
  refine ⟨D / (1 - q), fun f hf hf0 N hN t ht Z hZ => ?_⟩
  set Rs := rStar β κ N with hRsdef
  have hN1 : 1 ≤ N := by omega
  have hRs1 : 1 ≤ Rs := (rStar_facts hβ hκ hN1).1
  have hRs0 : 0 < Rs := by linarith
  have hNR : (N : ℝ) * Rs ^ (-(6 : ℝ)) ≤ 1 := by
    refine ((hRS N hN1).1).trans (Real.rpow_le_one_of_one_le_of_nonpos ?_ (by linarith))
    unfold lScale
    exact Real.one_le_rpow (by exact_mod_cast hN1) (by norm_num)
  have hμ : IsFiniteMeasure (vlasovMeasure f t) := by
    have := isProbabilityMeasure_vlasovMeasure_long hω hfin hf hf0 t; infer_instance
  have hcont : Continuous (zSharp f t Z) := by
    rw [show zSharp f t Z = fun ξ => fluctFourier f t Z (vShear (-t) id ξ) from
      funext (zSharp_eq hμ Z)]
    refine (continuous_fluctFourier_freq hμ Z).comp ?_
    unfold vShear; fun_prop
  have hZm : Measurable (fun ξ => ENNReal.ofReal (‖zSharp f t Z ξ‖ ^ 2)) :=
    ENNReal.measurable_ofReal.comp ((hcont.norm.pow 2).measurable)
  set B : ℕ → Set Phase := fun k =>
    {ξ | (2 : ℝ) ^ k * Rs ≤ Real.sqrt (phaseNormSq ξ) ∧ Real.sqrt (phaseNormSq ξ) ≤ 2 ^ (k + 1) * Rs}
    with hBdef
  have hcover : {ξ : Phase | Rs < Real.sqrt (phaseNormSq ξ)} ⊆ ⋃ k, B k := by
    intro ξ hξ
    simp only [Set.mem_ofPred_eq] at hξ
    have hx : 1 ≤ Real.sqrt (phaseNormSq ξ) / Rs := by rw [le_div_iff₀ hRs0]; linarith
    obtain ⟨k, h1, h2⟩ := exists_nat_pow_near hx one_lt_two
    exact Set.mem_iUnion.2 ⟨k, (le_div_iff₀ hRs0).1 h1, ((div_lt_iff₀ hRs0).1 h2).le⟩
  have hshell : ∀ k : ℕ, ∫⁻ ξ in B k, ENNReal.ofReal ((1 + phaseNormSq ξ) ^ (-r)) *
      ENNReal.ofReal (‖zSharp f t Z ξ‖ ^ 2) ≤ ENNReal.ofReal (D * Rs ^ (6 - 2 * r) * q ^ k) := by
    intro k
    set Rk : ℝ := (2 : ℝ) ^ k * Rs with hRkdef
    have hRk0 : 0 < Rk := by positivity
    have hRsk : Rs ≤ Rk := le_mul_of_one_le_left hRs0.le (one_le_pow₀ one_le_two)
    obtain ⟨hb1, hb2⟩ := hCC f hf hf0 N hN t ht Z hZ Rk hRsk
    set S : Set Phase := {ξ : Phase | Real.sqrt (phaseNormSq ξ) ≤ 2 * Rk} with hSdef
    set I : ℝ := ∫ ξ in S, ‖zSharp f t Z ξ‖ ^ 2 with hIdef
    set X : ℝ := (N : ℝ)⁻¹ * ∑ i, ∑ j, Real.exp (-(Rk ^ 2 *
        phaseNormSq (xShear (-t) (Z i) - xShear (-t) (Z j)) / 4)) with hXdef
    have hX0 : 0 ≤ X := by positivity
    have hNRk : (N : ℝ) * Rk ^ (-(6 : ℝ)) ≤ 1 :=
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hRs0 hRsk (by norm_num))
        (Nat.cast_nonneg N)).trans hNR
    have hCy : C * (X + N * Rk ^ (-(6 : ℝ))) ≤ D := by
      have hy0 : 0 ≤ X + N * Rk ^ (-(6 : ℝ)) := by positivity
      calc C * (X + N * Rk ^ (-(6 : ℝ))) ≤ max C 0 * (X + N * Rk ^ (-(6 : ℝ))) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) hy0
        _ ≤ D := mul_le_mul_of_nonneg_left (by linarith [le_max_left C' 0]) (le_max_right _ _)
    have hI : I ≤ Rk ^ (6 : ℝ) * D := by
      have e : I = Rk ^ (6 : ℝ) * (Rk ^ (-(6 : ℝ)) * I) := by
        rw [← mul_assoc, ← Real.rpow_add hRk0, add_neg_cancel, Real.rpow_zero, one_mul]
      rw [e]
      exact mul_le_mul_of_nonneg_left (hb1.trans hCy) (by positivity)
    have hSc : IsCompact (Metric.closedBall (0 : Phase) (2 * Rk)) := isCompact_closedBall _ _
    have hSsub : S ⊆ Metric.closedBall (0 : Phase) (2 * Rk) := by
      intro ξ hξ
      rw [mem_closedBall_zero_iff, Prod.norm_def]
      have h1 : ‖ξ.1‖ ≤ Real.sqrt (phaseNormSq ξ) :=
        Real.le_sqrt_of_sq_le (by unfold phaseNormSq; nlinarith [sq_nonneg ‖ξ.2‖])
      have h2 : ‖ξ.2‖ ≤ Real.sqrt (phaseNormSq ξ) :=
        Real.le_sqrt_of_sq_le (by unfold phaseNormSq; nlinarith [sq_nonneg ‖ξ.1‖])
      exact max_le (h1.trans hξ) (h2.trans hξ)
    have hint : IntegrableOn (fun ξ => ‖zSharp f t Z ξ‖ ^ 2) S :=
      (ContinuousOn.integrableOn_compact hSc (hcont.norm.pow 2).continuousOn).mono_set hSsub
    calc ∫⁻ ξ in B k, ENNReal.ofReal ((1 + phaseNormSq ξ) ^ (-r)) *
          ENNReal.ofReal (‖zSharp f t Z ξ‖ ^ 2)
        ≤ ∫⁻ ξ in B k, ENNReal.ofReal (Rk ^ (-2 * r)) * ENNReal.ofReal (‖zSharp f t Z ξ‖ ^ 2) := by
          refine setLIntegral_mono (measurable_const.mul hZm) fun ξ hξ => ?_
          refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
          exact weight_le_of_le_sqrt hRk0 (by unfold phaseNormSq; positivity) hξ.1 (by linarith)
      _ = ENNReal.ofReal (Rk ^ (-2 * r)) * ∫⁻ ξ in B k, ENNReal.ofReal (‖zSharp f t Z ξ‖ ^ 2) :=
          lintegral_const_mul _ hZm
      _ ≤ ENNReal.ofReal (Rk ^ (-2 * r)) * ∫⁻ ξ in S, ENNReal.ofReal (‖zSharp f t Z ξ‖ ^ 2) := by
          refine mul_le_mul' le_rfl (lintegral_mono_set ?_)
          intro ξ hξ
          change Real.sqrt (phaseNormSq ξ) ≤ 2 * Rk
          have := hξ.2
          rw [hRkdef]; linarith [show (2 : ℝ) ^ (k + 1) * Rs = 2 * (2 ^ k * Rs) by ring]
      _ = ENNReal.ofReal (Rk ^ (-2 * r)) * ENNReal.ofReal I := by
          rw [hIdef, ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => by positivity)]
      _ ≤ ENNReal.ofReal (Rk ^ (-2 * r)) * ENNReal.ofReal (Rk ^ (6 : ℝ) * D) :=
          mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hI)
      _ = ENNReal.ofReal (D * Rs ^ (6 - 2 * r) * q ^ k) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [← mul_assoc, ← Real.rpow_add hRk0, hRkdef, Real.mul_rpow (by positivity) hRs0.le,
            two_pow_rpow_comm, hqdef]
          ring_nf
  calc ∫⁻ ξ in {ξ : Phase | Rs < Real.sqrt (phaseNormSq ξ)},
        ENNReal.ofReal ((1 + phaseNormSq ξ) ^ (-r)) * ENNReal.ofReal (‖zSharp f t Z ξ‖ ^ 2)
      ≤ ∫⁻ ξ in ⋃ k, B k, ENNReal.ofReal ((1 + phaseNormSq ξ) ^ (-r)) *
          ENNReal.ofReal (‖zSharp f t Z ξ‖ ^ 2) := lintegral_mono_set hcover
    _ ≤ ∑' k, ∫⁻ ξ in B k, ENNReal.ofReal ((1 + phaseNormSq ξ) ^ (-r)) *
          ENNReal.ofReal (‖zSharp f t Z ξ‖ ^ 2) := lintegral_iUnion_le _ _
    _ ≤ ∑' k, ENNReal.ofReal (D * Rs ^ (6 - 2 * r) * q ^ k) := tsum_le_tsum hshell
    _ = ENNReal.ofReal (D / (1 - q) * Rs ^ (6 - 2 * r)) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
          ((summable_geometric_of_lt_one hq0 hq1).mul_left _), tsum_mul_left,
          tsum_geometric_of_lt_one hq0 hq1]
        congr 1; ring

/-- **Mean square error** (rev3 L2302-2305, R3.7.6; B.7.6): for `r > 3`, `a > 1`,
`E sup_t ‖𝒵_N(t) - 𝒴_N(t)‖²_{H^{-r}} ≲_r (log N) R_*^{-min(4, 2r-6)} + N^{1-a(2r-6)}`. -/
theorem fluct_rate_mean_square :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ C₀ r a : ℝ, 3 < r → 1 < a → ∃ C : ℝ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ, IsAdjointFamily ω f T b →
    ∀ N : ℕ, 2 ≤ N → ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
    ∀ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ →
      ∫⁻ Z₀, ⨆ t ∈ Set.Icc (0 : ℝ) T,
          ENNReal.ofReal (‖fluctElement r f t (Φ t Z₀) - linFluctElement r f b t Z₀‖ ^ 2)
          ∂(initialLaw fin N) ≤
        ENNReal.ofReal (C * (Real.log N * rStar β κ N ^ (-(min 4 (2 * r - 6))) +
          (N : ℝ) ^ (1 - a * (2 * r - 6)))) := by
  intro ω T β c κ W n fin ϕ Cg hD C₀ r a hr ha
  have hω := hD.sign
  have hT := hD.time_pos
  have hβ := hD.beta_mem
  have hκ := hD.kappa_mem
  have hfin := hD.datum
  obtain ⟨Cs, hCs⟩ := pairing_sup_bounds ω T β c κ W n fin ϕ Cg hD C₀ a ha
  obtain ⟨Cp, hCp⟩ := pairing_bounds_sqrtN ω T β c κ W n fin ϕ Cg hD C₀
  obtain ⟨Cbc, hCbc⟩ := ball_count_bound ω T β c κ W n fin ϕ Cg hD C₀ 2 two_pos
  obtain ⟨Ch, hCh⟩ := high_frequency_tail ω hω T hT W n fin hfin β hβ κ hκ Cbc r hr
  obtain ⟨Ct, hCt⟩ := lintegral_weight_tail hr
  obtain ⟨Cl, hCl⟩ := lintegral_weight_ball hr
  have hWfin := isFiniteMeasure_hNegWeight hr
  obtain ⟨Wt, hWt⟩ : ∃ Wt : ℝ, Wt = (hNegWeight r).real Set.univ := ⟨_, rfl⟩
  have hWt0 : 0 ≤ Wt := hWt ▸ measureReal_nonneg
  have hWm : hNegWeight r Set.univ = ENNReal.ofReal Wt := by
    rw [hWt, ofReal_measureReal (measure_ne_top _ _)]
  set K0 : ℝ := ((1 + T) ^ r) ^ 2 with hK0
  refine ⟨K0 * (max Cs 0 * max Cl 0 * (1 + 1 / Real.log 2) +
      2 * (max Ch 0 / Real.log 2 + max Cp 0 ^ 2 * Wt * max Cbc 0 / Real.log 2) +
      2 * (max Cs 0 * max Ct 0 + max Cp 0 ^ 2 * max Ct 0)), ?_⟩
  intro f φ hsol b hb N hN Kε hK Φ hΦ
  have hf := hsol.solution
  have hf0 := hsol.initial
  obtain ⟨hGm, hHm⟩ := sharp_sup_measurable hD C₀ hsol hb hN hK hΦ
  obtain ⟨hR1, hRle, hR4⟩ := rStar_facts hβ hκ (N := N) (by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hN0 : (0 : ℝ) < N := by linarith
  have hprob0 := isProbabilityMeasure_vlasovMeasure_long hω hfin hf hf0 0
  have hμ0 : vlasovMeasure f 0 = initialMeasure fin := by
    unfold vlasovMeasure initialMeasure; rw [hf0]
  have : IsProbabilityMeasure (initialMeasure fin) := hμ0 ▸ hprob0
  have hprob : IsProbabilityMeasure (initialLaw fin N) := by unfold initialLaw; infer_instance
  set R := rStar β κ N with hRdef
  set Ball : Set Phase := {ξ | Real.sqrt (phaseNormSq ξ) ≤ R} with hBall
  set Hi : Set Phase := {ξ | R < Real.sqrt (phaseNormSq ξ)} with hHi
  have hsq : Measurable (fun ξ : Phase => Real.sqrt (phaseNormSq ξ)) := by
    unfold phaseNormSq; fun_prop
  have hBallm : MeasurableSet Ball := measurableSet_le hsq measurable_const
  have hcompl : Ballᶜ = Hi := by
    ext ξ; simp [hBall, hHi, not_le]
  set w : Phase → ENNReal := fun ξ => ENNReal.ofReal ((1 + phaseNormSq ξ) ^ (-r)) with hw
  have hwm : Measurable w := ENNReal.measurable_ofReal.comp (shAux_measurable_wt r)
  set Gs : Config N × Phase → ENNReal := fun q => ⨆ t ∈ Set.Icc (0 : ℝ) T,
    ENNReal.ofReal (‖zSharp f t (Φ t q.1) q.2 - ySharp f b t q.1 q.2‖ ^ 2) with hGs
  set Hs : Config N × Phase → ENNReal := fun q => ⨆ t ∈ Set.Icc (0 : ℝ) T,
    ENNReal.ofReal (‖ySharp f b t q.1 q.2‖ ^ 2) with hHs
  set A : Config N → ENNReal := fun Z₀ => ∫⁻ ξ in Ball, w ξ * Gs (Z₀, ξ) with hA
  set Zh : Config N → ENNReal := fun Z₀ => ⨆ t ∈ Set.Icc (0 : ℝ) T,
    ∫⁻ ξ in Hi, w ξ * ENNReal.ofReal (‖zSharp f t (Φ t Z₀) ξ‖ ^ 2) with hZh
  set Ah : Config N → ENNReal := fun Z₀ => ∫⁻ ξ in Hi, w ξ * Hs (Z₀, ξ) with hAh
  have hwG : Measurable (fun q : Config N × Phase => w q.2 * Gs q) :=
    (hwm.comp measurable_snd).mul hGm
  have hwH : Measurable (fun q : Config N × Phase => w q.2 * Hs q) :=
    (hwm.comp measurable_snd).mul hHm
  have hAm : Measurable A := hwG.lintegral_prod_right'
  have hAhm : Measurable Ah := hwH.lintegral_prod_right'
  set K : ENNReal := ENNReal.ofReal K0 with hKdef
  -- pointwise bound in `Z₀`
  have hpt : ∀ Z₀ : Config N, (⨆ t ∈ Set.Icc (0 : ℝ) T,
      ENNReal.ofReal (‖fluctElement r f t (Φ t Z₀) - linFluctElement r f b t Z₀‖ ^ 2)) ≤
        K * (A Z₀ + 2 * Zh Z₀ + 2 * Ah Z₀) := by
    intro Z₀
    refine iSup₂_le fun t ht => ?_
    have hμt : IsFiniteMeasure (vlasovMeasure f t) := by
      have := isProbabilityMeasure_vlasovMeasure_long hω hfin hf hf0 t; infer_instance
    have hε : 0 < cutoffScale β N := by unfold cutoffScale; positivity
    have hF := memLp_fluctFourier hω hT hr hfin hf hf0 hb N hε hK hΦ t ht Z₀
    have hG := memLp_linFluctFourier hr hω hT hfin hf hf0 hb ht Z₀
    have e1 : fluctElement r f t (Φ t Z₀) = hF.toLp _ := by
      unfold fluctElement; rw [dite_eq_left hF]
    have e2 : linFluctElement r f b t Z₀ = hG.toLp _ := by
      unfold linFluctElement; rw [dite_eq_left hG]
    rw [e1, e2]
    refine (hNeg_sq_le_sharp (by linarith) t hF hG (continuous_fluctFourier_freq hμt _)
      (continuous_linFluctFourier_freq hω hT hfin hf hf0 hb ht Z₀)).trans ?_
    simp_rw [← zSharp_eq hμt, ← ySharp_eq]
    have hKt : ENNReal.ofReal (((1 + |t|) ^ r) ^ 2) ≤ K := by
      refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity)
        (Real.rpow_le_rpow (by positivity) ?_ (by linarith)) 2)
      rw [abs_of_nonneg ht.1]; linarith [ht.2]
    refine mul_le_mul' hKt ?_
    rw [← lintegral_add_compl _ hBallm, hcompl, add_assoc]
    refine add_le_add (lintegral_mono fun ξ => mul_le_mul' le_rfl ?_) ?_
    · exact le_iSup₂ (f := fun t (_ : t ∈ Set.Icc (0 : ℝ) T) =>
        ENNReal.ofReal (‖zSharp f t (Φ t Z₀) ξ - ySharp f b t Z₀ ξ‖ ^ 2)) t ht
    have hHξ : Measurable (fun ξ => Hs (Z₀, ξ)) := hHm.comp measurable_prodMk_left
    have hHi_pt : ∀ ξ, w ξ * ENNReal.ofReal (‖zSharp f t (Φ t Z₀) ξ - ySharp f b t Z₀ ξ‖ ^ 2) ≤
        2 * (w ξ * ENNReal.ofReal (‖zSharp f t (Φ t Z₀) ξ‖ ^ 2)) + 2 * (w ξ * Hs (Z₀, ξ)) := by
      intro ξ
      set x := zSharp f t (Φ t Z₀) ξ
      set y := ySharp f b t Z₀ ξ
      have h1 : ‖x - y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
        nlinarith [norm_sub_le x y, norm_nonneg x, norm_nonneg y, norm_nonneg (x - y),
          sq_nonneg (‖x‖ - ‖y‖)]
      have h2 : ENNReal.ofReal (‖y‖ ^ 2) ≤ Hs (Z₀, ξ) :=
        le_iSup₂ (f := fun t (_ : t ∈ Set.Icc (0 : ℝ) T) =>
          ENNReal.ofReal (‖ySharp f b t Z₀ ξ‖ ^ 2)) t ht
      have h3 : ENNReal.ofReal (‖x - y‖ ^ 2) ≤
          2 * ENNReal.ofReal (‖x‖ ^ 2) + 2 * ENNReal.ofReal (‖y‖ ^ 2) := by
        calc _ ≤ ENNReal.ofReal (2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2) := ENNReal.ofReal_le_ofReal h1
          _ = _ := by
            rw [ENNReal.ofReal_add (by positivity) (by positivity),
              ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num),
              ENNReal.ofReal_ofNat]
      calc w ξ * ENNReal.ofReal (‖x - y‖ ^ 2)
          ≤ w ξ * (2 * ENNReal.ofReal (‖x‖ ^ 2) + 2 * ENNReal.ofReal (‖y‖ ^ 2)) :=
            mul_le_mul' le_rfl h3
        _ = 2 * (w ξ * ENNReal.ofReal (‖x‖ ^ 2)) + 2 * (w ξ * ENNReal.ofReal (‖y‖ ^ 2)) := by
            ring
        _ ≤ _ := by gcongr
    calc ∫⁻ ξ in Hi, w ξ * ENNReal.ofReal (‖zSharp f t (Φ t Z₀) ξ - ySharp f b t Z₀ ξ‖ ^ 2)
        ≤ ∫⁻ ξ in Hi, (2 * (w ξ * ENNReal.ofReal (‖zSharp f t (Φ t Z₀) ξ‖ ^ 2)) +
            2 * (w ξ * Hs (Z₀, ξ))) := lintegral_mono hHi_pt
      _ = 2 * (∫⁻ ξ in Hi, w ξ * ENNReal.ofReal (‖zSharp f t (Φ t Z₀) ξ‖ ^ 2)) + 2 * Ah Z₀ := by
          have hm2 : Measurable (fun ξ => 2 * (w ξ * Hs (Z₀, ξ))) :=
            (hwm.mul hHξ).const_mul 2
          rw [lintegral_add_right _ hm2,
            lintegral_const_mul' _ _ (by norm_num), lintegral_const_mul' _ _ (by norm_num)]
      _ ≤ 2 * Zh Z₀ + 2 * Ah Z₀ := by
          refine add_le_add (mul_le_mul' le_rfl ?_) le_rfl
          exact le_iSup₂ (f := fun t (_ : t ∈ Set.Icc (0 : ℝ) T) =>
            ∫⁻ ξ in Hi, w ξ * ENNReal.ofReal (‖zSharp f t (Φ t Z₀) ξ‖ ^ 2)) t ht
  -- low frequencies
  have hBA : ∫⁻ Z₀, A Z₀ ∂(initialLaw fin N) ≤
      ENNReal.ofReal (max Cs 0 * (pLong β κ N ^ 2 / N)) *
        ENNReal.ofReal (max Cl 0 * (1 + Real.log R) * R ^ (max 0 (10 - 2 * r))) := by
    have hsw : ∫⁻ Z₀, A Z₀ ∂(initialLaw fin N) =
        ∫⁻ ξ in Ball, ∫⁻ Z₀, w ξ * Gs (Z₀, ξ) ∂(initialLaw fin N) :=
      lintegral_lintegral_swap hwG.aemeasurable
    rw [hsw]
    have hρm : Measurable (fun ξ : Phase => ENNReal.ofReal ((1 + phaseNormSq ξ) ^ (2 - r))) := by
      unfold phaseNormSq; fun_prop
    calc ∫⁻ ξ in Ball, ∫⁻ Z₀, w ξ * Gs (Z₀, ξ) ∂(initialLaw fin N)
        = ∫⁻ ξ in Ball, w ξ * ∫⁻ Z₀, Gs (Z₀, ξ) ∂(initialLaw fin N) :=
          lintegral_congr fun ξ => lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ∫⁻ ξ in Ball, ENNReal.ofReal (max Cs 0 * (pLong β κ N ^ 2 / N)) *
            ENNReal.ofReal ((1 + phaseNormSq ξ) ^ (2 - r)) := by
          refine setLIntegral_mono (measurable_const.mul hρm) fun ξ hξ => ?_
          have hξa : Real.sqrt (phaseNormSq ξ) ≤ 2 * (N : ℝ) ^ a := by
            have h1 : (N : ℝ) ^ (1 / 4 : ℝ) ≤ (N : ℝ) ^ a :=
              Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
            have h2 : 0 ≤ (N : ℝ) ^ a := Real.rpow_nonneg hN0.le _
            have h3 : Real.sqrt (phaseNormSq ξ) ≤ R := hξ
            linarith
          have h := (hCs f φ hsol b hb N hN Kε hK Φ hΦ ξ hξa).1
          have hpb : 0 ≤ pLong β κ N ^ 2 * phaseBr ξ ^ 4 / N := by positivity
          calc w ξ * ∫⁻ Z₀, Gs (Z₀, ξ) ∂(initialLaw fin N)
              ≤ w ξ * ENNReal.ofReal (Cs * pLong β κ N ^ 2 * phaseBr ξ ^ 4 / N) :=
                mul_le_mul' le_rfl h
            _ ≤ w ξ * ENNReal.ofReal (max Cs 0 * (pLong β κ N ^ 2 * phaseBr ξ ^ 4 / N)) := by
                gcongr
                calc Cs * pLong β κ N ^ 2 * phaseBr ξ ^ 4 / N =
                    Cs * (pLong β κ N ^ 2 * phaseBr ξ ^ 4 / N) := by ring
                  _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hpb
            _ = _ := by
                rw [hw, ← ENNReal.ofReal_mul (Real.rpow_nonneg (by unfold phaseNormSq; positivity) _),
                  ← ENNReal.ofReal_mul (by positivity)]
                congr 1
                rw [← weight_mul_phaseBr_four r ξ]
                ring
      _ = ENNReal.ofReal (max Cs 0 * (pLong β κ N ^ 2 / N)) *
            ∫⁻ ξ in Ball, ENNReal.ofReal ((1 + phaseNormSq ξ) ^ (2 - r)) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ _ := by
          gcongr
          refine (hCl R hR1).trans (ENNReal.ofReal_le_ofReal ?_)
          have : 0 ≤ (1 + Real.log R) * R ^ (max 0 (10 - 2 * r)) :=
            mul_nonneg (by linarith [Real.log_nonneg hR1]) (Real.rpow_nonneg (by linarith) _)
          rw [mul_assoc, mul_assoc]
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) this
  -- high frequencies of `Z^♯`
  have hBZ : ∫⁻ Z₀, Zh Z₀ ∂(initialLaw fin N) ≤
      ENNReal.ofReal (max Ch 0 * R ^ (6 - 2 * r)) +
        ENNReal.ofReal (max Cp 0 ^ 2 * N * Wt) * ENNReal.ofReal (max Cbc 0 * (N : ℝ) ^ (-(2 : ℝ))) := by
    have hbad := hCbc f φ hsol N hN Kε hK Φ hΦ
    set bad := {Z₀ : Config N | ∃ t ∈ Set.Icc (0 : ℝ) T, ∃ ζ : Phase,
      Cbc < ((Finset.univ.filter (fun i : Fin N =>
        phaseNormSq (xShear (-t) (Φ t Z₀ i) - ζ) < (rStar β κ N)⁻¹ ^ 2)).card : ℝ)} with hbad_def
    set M := toMeasurable (initialLaw fin N) bad with hM
    have hWeq : hNegWeight r Set.univ = ∫⁻ ξ, w ξ := by
      rw [hNegWeight, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hZpt : ∀ Z₀, Zh Z₀ ≤ ENNReal.ofReal (max Ch 0 * R ^ (6 - 2 * r)) +
        M.indicator (fun _ => ENNReal.ofReal (max Cp 0 ^ 2 * N * Wt)) Z₀ := by
      intro Z₀
      by_cases hZ : Z₀ ∈ bad
      · rw [Set.indicator_of_mem (subset_toMeasurable _ _ hZ)]
        refine le_add_left (iSup₂_le fun t ht => ?_)
        calc ∫⁻ ξ in Hi, w ξ * ENNReal.ofReal (‖zSharp f t (Φ t Z₀) ξ‖ ^ 2)
            ≤ ∫⁻ ξ, w ξ * ENNReal.ofReal (max Cp 0 ^ 2 * N) := by
              refine (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun ξ => ?_)
              gcongr
              have h := ((hCp f φ hsol b hb N hN Kε hK Φ hΦ Z₀ ξ).1 t ht).1
              calc ‖zSharp f t (Φ t Z₀) ξ‖ ^ 2 ≤ (Cp * Real.sqrt N) ^ 2 :=
                    pow_le_pow_left₀ (norm_nonneg _) h 2
                _ ≤ (max Cp 0 * Real.sqrt N) ^ 2 :=
                    pow_le_pow_left₀ ((norm_nonneg _).trans h)
                      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)) 2
                _ = max Cp 0 ^ 2 * N := by rw [mul_pow, Real.sq_sqrt hN0.le]
          _ = ENNReal.ofReal (max Cp 0 ^ 2 * N * Wt) := by
              rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, ← hWeq, hWm,
                ← ENNReal.ofReal_mul hWt0, mul_comm]
      · refine le_add_right (iSup₂_le fun t ht => ?_)
        rw [hbad_def, Set.mem_ofPred_eq] at hZ
        push Not at hZ
        exact (hCh f hf hf0 N hN t ht (Φ t Z₀) (hZ t ht)).trans (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by linarith) _)))
    calc ∫⁻ Z₀, Zh Z₀ ∂(initialLaw fin N)
        ≤ ∫⁻ Z₀, (ENNReal.ofReal (max Ch 0 * R ^ (6 - 2 * r)) +
            M.indicator (fun _ => ENNReal.ofReal (max Cp 0 ^ 2 * N * Wt)) Z₀) ∂(initialLaw fin N) :=
          lintegral_mono hZpt
      _ = ENNReal.ofReal (max Ch 0 * R ^ (6 - 2 * r)) +
            ENNReal.ofReal (max Cp 0 ^ 2 * N * Wt) * initialLaw fin N M := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_indicator_const (measurableSet_toMeasurable _ _)]
      _ ≤ _ := by
          rw [hM, measure_toMeasurable]
          gcongr
          exact hbad.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _)
            (Real.rpow_nonneg hN0.le _)))
  -- high frequencies of `Y^♯`
  have hBH : ∫⁻ Z₀, Ah Z₀ ∂(initialLaw fin N) ≤
      ENNReal.ofReal (max Cs 0 * Real.log N) * ENNReal.ofReal (max Ct 0 * R ^ (6 - 2 * r)) +
        ENNReal.ofReal (max Cp 0 ^ 2 * N) *
          ENNReal.ofReal (max Ct 0 * ((N : ℝ) ^ a) ^ (6 - 2 * r)) := by
    have hsw : ∫⁻ Z₀, Ah Z₀ ∂(initialLaw fin N) =
        ∫⁻ ξ in Hi, ∫⁻ Z₀, w ξ * Hs (Z₀, ξ) ∂(initialLaw fin N) :=
      lintegral_lintegral_swap hwH.aemeasurable
    set far : Set Phase := {ξ | (N : ℝ) ^ a < Real.sqrt (phaseNormSq ξ)} with hfar_def
    have hfarm : MeasurableSet far := measurableSet_lt measurable_const hsq
    have hNa1 : 1 ≤ (N : ℝ) ^ a := Real.one_le_rpow hN1 (by linarith)
    have hξb : ∀ ξ, ∫⁻ Z₀, Hs (Z₀, ξ) ∂(initialLaw fin N) ≤
        ENNReal.ofReal (max Cs 0 * Real.log N) +
          far.indicator (fun _ => ENNReal.ofReal (max Cp 0 ^ 2 * N)) ξ := by
      intro ξ
      by_cases hξ : Real.sqrt (phaseNormSq ξ) ≤ 2 * (N : ℝ) ^ a
      · refine le_add_right ((hCs f φ hsol b hb N hN Kε hK Φ hΦ ξ hξ).2.trans
          (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _)
            (Real.log_nonneg hN1))))
      · have hfar : ξ ∈ far := by
          show (N : ℝ) ^ a < Real.sqrt (phaseNormSq ξ)
          push Not at hξ
          linarith
        rw [Set.indicator_of_mem hfar]
        refine le_add_left ?_
        calc ∫⁻ Z₀, Hs (Z₀, ξ) ∂(initialLaw fin N)
            ≤ ∫⁻ _ : Config N, ENNReal.ofReal (max Cp 0 ^ 2 * N) ∂(initialLaw fin N) := by
              refine lintegral_mono fun Z₀ => iSup₂_le fun t ht => ENNReal.ofReal_le_ofReal ?_
              have h := ((hCp f φ hsol b hb N hN Kε hK Φ hΦ Z₀ ξ).1 t ht).2
              calc ‖ySharp f b t Z₀ ξ‖ ^ 2 ≤ (Cp * Real.sqrt N) ^ 2 :=
                    pow_le_pow_left₀ (norm_nonneg _) h 2
                _ ≤ (max Cp 0 * Real.sqrt N) ^ 2 :=
                    pow_le_pow_left₀ ((norm_nonneg _).trans h)
                      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)) 2
                _ = max Cp 0 ^ 2 * N := by rw [mul_pow, Real.sq_sqrt hN0.le]
          _ = ENNReal.ofReal (max Cp 0 ^ 2 * N) := by
              rw [lintegral_const, measure_univ, mul_one]
    rw [hsw]
    calc ∫⁻ ξ in Hi, ∫⁻ Z₀, w ξ * Hs (Z₀, ξ) ∂(initialLaw fin N)
        = ∫⁻ ξ in Hi, w ξ * ∫⁻ Z₀, Hs (Z₀, ξ) ∂(initialLaw fin N) :=
          lintegral_congr fun ξ => lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ∫⁻ ξ in Hi, (ENNReal.ofReal (max Cs 0 * Real.log N) * w ξ +
            ENNReal.ofReal (max Cp 0 ^ 2 * N) * far.indicator w ξ) := by
          refine lintegral_mono fun ξ => ?_
          calc w ξ * ∫⁻ Z₀, Hs (Z₀, ξ) ∂(initialLaw fin N)
              ≤ w ξ * (ENNReal.ofReal (max Cs 0 * Real.log N) +
                  far.indicator (fun _ => ENNReal.ofReal (max Cp 0 ^ 2 * N)) ξ) :=
                mul_le_mul' le_rfl (hξb ξ)
            _ = _ := by
                by_cases h : ξ ∈ far
                · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]; ring
                · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]; ring
      _ = ENNReal.ofReal (max Cs 0 * Real.log N) * (∫⁻ ξ in Hi, w ξ) +
            ENNReal.ofReal (max Cp 0 ^ 2 * N) * (∫⁻ ξ in Hi, far.indicator w ξ) := by
          have hm3 : Measurable (fun ξ => ENNReal.ofReal (max Cs 0 * Real.log N) * w ξ) :=
            measurable_const.mul hwm
          rw [lintegral_add_left hm3,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ _ := by
          refine add_le_add (mul_le_mul' le_rfl ?_) (mul_le_mul' le_rfl ?_)
          · exact (hCt R hR1).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
              (le_max_left _ _) (Real.rpow_nonneg (by linarith) _)))
          · calc ∫⁻ ξ in Hi, far.indicator w ξ ≤ ∫⁻ ξ, far.indicator w ξ :=
                  setLIntegral_le_lintegral _ _
              _ = ∫⁻ ξ in far, w ξ := lintegral_indicator hfarm _
              _ ≤ _ := (hCt _ hNa1).trans (ENNReal.ofReal_le_ofReal
                  (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by linarith) _)))
  -- assemble
  have hR0 : 0 ≤ R := by linarith
  calc ∫⁻ Z₀, ⨆ t ∈ Set.Icc (0 : ℝ) T,
        ENNReal.ofReal (‖fluctElement r f t (Φ t Z₀) - linFluctElement r f b t Z₀‖ ^ 2)
          ∂(initialLaw fin N)
      ≤ ∫⁻ Z₀, K * (A Z₀ + 2 * Zh Z₀ + 2 * Ah Z₀) ∂(initialLaw fin N) := lintegral_mono hpt
    _ = K * (∫⁻ Z₀, A Z₀ ∂(initialLaw fin N) + 2 * ∫⁻ Z₀, Zh Z₀ ∂(initialLaw fin N) +
          2 * ∫⁻ Z₀, Ah Z₀ ∂(initialLaw fin N)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_add_right _ (hAhm.const_mul 2), lintegral_add_left hAm,
          lintegral_const_mul' _ _ (by norm_num), lintegral_const_mul' _ _ (by norm_num)]
    _ ≤ K * (ENNReal.ofReal (max Cs 0 * (pLong β κ N ^ 2 / N)) *
            ENNReal.ofReal (max Cl 0 * (1 + Real.log R) * R ^ (max 0 (10 - 2 * r))) +
          2 * (ENNReal.ofReal (max Ch 0 * R ^ (6 - 2 * r)) +
            ENNReal.ofReal (max Cp 0 ^ 2 * N * Wt) *
              ENNReal.ofReal (max Cbc 0 * (N : ℝ) ^ (-(2 : ℝ)))) +
          2 * (ENNReal.ofReal (max Cs 0 * Real.log N) *
              ENNReal.ofReal (max Ct 0 * R ^ (6 - 2 * r)) +
            ENNReal.ofReal (max Cp 0 ^ 2 * N) *
              ENNReal.ofReal (max Ct 0 * ((N : ℝ) ^ a) ^ (6 - 2 * r)))) := by
        gcongr
    _ = ENNReal.ofReal (K0 * (max Cs 0 * (pLong β κ N ^ 2 / N) *
            (max Cl 0 * (1 + Real.log R) * R ^ (max 0 (10 - 2 * r))) +
          2 * (max Ch 0 * R ^ (6 - 2 * r) +
            max Cp 0 ^ 2 * N * Wt * (max Cbc 0 * (N : ℝ) ^ (-(2 : ℝ)))) +
          2 * (max Cs 0 * Real.log N * (max Ct 0 * R ^ (6 - 2 * r)) +
            max Cp 0 ^ 2 * N * (max Ct 0 * ((N : ℝ) ^ a) ^ (6 - 2 * r))))) := by
        have hlR : 0 ≤ 1 + Real.log R := by linarith [Real.log_nonneg hR1]
        refine ofReal_combo (by positivity) (by positivity) (by positivity) (by positivity)
          (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
          (by positivity)
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have := rate_combine (a := a) hr hN hR1 hRle hR4 (p := pLong β κ N) (K0 := K0)
          (Cs := max Cs 0) (Cl := max Cl 0) (Ch := max Ch 0) (Cp := max Cp 0) (Wt := Wt)
          (Cbc := max Cbc 0) (Ct := max Ct 0) (by positivity) (le_max_right _ _)
          (le_max_right _ _) (le_max_right _ _) hWt0 (le_max_right _ _)
          (le_max_right _ _)
        exact this

/-- **Choice of `a` and `κ`** (rev3 L2304-2305, R3.7.6; B.7.6): for `r > 3`, `ν > 0` there are `a₀`,
`κ₀ > 0` such that for `a ≥ a₀`, `κ < κ₀`, the error of `fluct_rate_mean_square` is
`≤ C N^{-(1-2α_β) min(1, (r-3)/2) + 2ν}`. -/
theorem rate_exponent_inequality {β : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25)) {r ν : ℝ}
    (hr : 3 < r) (hν : 0 < ν) :
    ∃ a₀ κ₀ : ℝ, 1 < a₀ ∧ 0 < κ₀ ∧ ∀ a : ℝ, a₀ ≤ a → ∀ κ ∈ Set.Ioo (0 : ℝ) κ₀, ∃ C : ℝ,
      ∀ N : ℕ, 2 ≤ N →
        Real.log N * rStar β κ N ^ (-(min 4 (2 * r - 6))) + (N : ℝ) ^ (1 - a * (2 * r - 6)) ≤
          C * (N : ℝ) ^ (-((1 - 2 * alphaBeta β) * min 1 ((r - 3) / 2)) + 2 * ν) := by
  have haZ : aZero β / 21 = 2 * alphaBeta β := by
    unfold aZero aStar yExp alphaBeta
    rcases le_total ((4 * β - 1) / 11) ((29 * β - 15) / 10) with h | h
    · rw [max_eq_right h, max_eq_right (by linarith)]; ring
    · rw [max_eq_left h, max_eq_left (by linarith)]; ring
  have hα : alphaBeta β ≤ 1 / 4 := by
    unfold alphaBeta
    obtain ⟨h1, h2⟩ := hβ
    apply max_le <;> linarith
  set m' : ℝ := min 1 ((r - 3) / 2) with hm'
  have hm0 : 0 ≤ m' := le_min zero_le_one (by linarith)
  have hm1 : m' ≤ 1 := min_le_left _ _
  have hm4 : min 4 (2 * r - 6) = 4 * m' := by
    rw [hm', mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 4)]
    congr 1 <;> ring
  refine ⟨2 / (2 * r - 6) + 3, ν, by
    have : 0 < 2 / (2 * r - 6) := div_pos (by norm_num) (by linarith)
    linarith, hν, ?_⟩
  intro a ha κ hκ
  refine ⟨1 / ν + 1, ?_⟩
  intro N hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hN0 : (0 : ℝ) < N := by linarith
  set E : ℝ := -((1 - 2 * alphaBeta β) * m') + 2 * ν with hE
  have hNE : 0 < (N : ℝ) ^ E := Real.rpow_pos_of_pos hN0 _
  -- rStar
  have hr' : rStar β κ N ^ (-(min 4 (2 * r - 6))) =
      (N : ℝ) ^ (-(m' * (1 - 2 * alphaBeta β - 10 * κ / 21))) := by
    unfold rStar pLong lScale aExp
    have h1 : ((N : ℝ) ^ (1 / 42 * (aZero β + 10 * κ))) ^ 2 =
        (N : ℝ) ^ (2 * (1 / 42 * (aZero β + 10 * κ))) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; norm_num; ring_nf
    have h2 : (N : ℝ) / (N : ℝ) ^ (2 * (1 / 42 * (aZero β + 10 * κ))) =
        (N : ℝ) ^ (1 - 2 * (1 / 42 * (aZero β + 10 * κ))) := by
      rw [Real.rpow_sub hN0, Real.rpow_one]
    rw [← Real.rpow_mul hN0.le, h1, h2, ← Real.rpow_mul hN0.le, ← Real.rpow_mul hN0.le, hm4]
    congr 1
    have : aZero β = 21 * (2 * alphaBeta β) := by linarith
    rw [this]; ring
  rw [hr']
  have hlog : Real.log N ≤ (N : ℝ) ^ ν / ν := Real.log_le_rpow_div hN0.le hν
  have hx : ν + -(m' * (1 - 2 * alphaBeta β - 10 * κ / 21)) ≤ E := by
    rw [hE]; obtain ⟨hk0, hk1⟩ := hκ
    nlinarith [mul_nonneg hm0 hk0.le, mul_le_mul_of_nonneg_right hm1 hk0.le]
  have t1 : Real.log N * (N : ℝ) ^ (-(m' * (1 - 2 * alphaBeta β - 10 * κ / 21))) ≤
      (1 / ν) * (N : ℝ) ^ E := by
    calc Real.log N * (N : ℝ) ^ (-(m' * (1 - 2 * alphaBeta β - 10 * κ / 21)))
        ≤ ((N : ℝ) ^ ν / ν) * (N : ℝ) ^ (-(m' * (1 - 2 * alphaBeta β - 10 * κ / 21))) :=
          mul_le_mul_of_nonneg_right hlog (Real.rpow_nonneg hN0.le _)
      _ = (1 / ν) * (N : ℝ) ^ (ν + -(m' * (1 - 2 * alphaBeta β - 10 * κ / 21))) := by
          rw [Real.rpow_add hN0]; ring
      _ ≤ (1 / ν) * (N : ℝ) ^ E := by
          gcongr
  have hrr : 0 < 2 * r - 6 := by linarith
  have ha2 : 2 + 3 * (2 * r - 6) ≤ a * (2 * r - 6) := by
    have := mul_le_mul_of_nonneg_right ha hrr.le
    rwa [add_mul, div_mul_cancel₀ _ hrr.ne'] at this
  have hE1 : -1 ≤ E := by
    rw [hE]
    have hα0 : 0 ≤ alphaBeta β := le_trans (by obtain ⟨h1, _⟩ := hβ; linarith) (le_max_left _ _)
    nlinarith [mul_le_mul_of_nonneg_right hm1 (by linarith : (0:ℝ) ≤ 1 - 2 * alphaBeta β),
      mul_nonneg hm0 hα0]
  have t2 : (N : ℝ) ^ (1 - a * (2 * r - 6)) ≤ (N : ℝ) ^ E :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have : (1 / ν) * (N : ℝ) ^ E + (N : ℝ) ^ E = (1 / ν + 1) * (N : ℝ) ^ E := by ring
  linarith

end CoulombCutoff
