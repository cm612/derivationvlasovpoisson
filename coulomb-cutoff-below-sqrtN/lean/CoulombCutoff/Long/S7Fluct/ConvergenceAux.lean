module

public import CoulombCutoff.Long.S7Fluct.Shear
public import CoulombCutoff.Infra.Fluct.HilbertCLT
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Auxiliary lemmas for the convergence in law of `𝒵_N` and `𝒴_N` (rev3 §7)

Helpers for `Convergence.lean` (node B.7.7, R3.7.7, rev3 L2302-2315):
* `le_add_sq_div`: `x ≤ δ + x² / δ` in `ℝ≥0∞` for `0 < δ < ∞`;
* `tendsto_integral_of_lintegral_edist_sq` (proved): a Slutsky-type lemma for random elements of a
  pseudo-emetric space on varying probability spaces: if `Y_n ⇒ μ` (against bounded continuous
  functions) and `E d(X_n, Y_n)² → 0`, then `X_n ⇒ μ`. Route: Mathlib's
  `tendsto_iff_forall_lipschitz_integral_tendsto` reduces to bounded `L`-Lipschitz `F`, and
  `|E F(X_n) - E F(Y_n)| ≤ L E d(X_n, Y_n) ≤ L (δ + E d(X_n,Y_n)² / δ)` for every `δ > 0`;
* `continuous_hNegVShear_uncurry` (proved): `(h, u) ↦ hNegVShear r h u` is jointly continuous
  (strong continuity `continuous_hNegVShear_apply` and the locally uniform bound
  `‖hNegVShear r h‖ ≤ (1 + |h|)^r`);
* `continuous_shearLinFluctElement_time` (`sorry`): for every sample, `t ↦ 𝒴^♯_N(t)` is continuous
  on `[0,T]` (the Lipschitz estimate of rev3 L2266-2271, in the sheared coordinates);
* `continuous_linFluctElement_time` (proved from it): `t ↦ 𝒴_N(t) = hNegVShear r t 𝒴^♯_N(t)` is
  continuous;
* `continuous_hNegPairing` (`sorry`): `u ↦ ⟨u, φ⟩` is continuous on `H^{-r}` for smooth compactly
  supported `φ` (used to transport the covariance of the limit along finite-dimensional laws).

Differs from the paper: the paper writes "Kolmogorov's criterion gives tightness and undoing the
shear proves the convergence" and "`𝒴_N` and `𝒵_N` differ by `o(1)`"; the Slutsky step and the
two continuity facts are not written there.

Main declarations: `tendsto_integral_of_lintegral_edist_sq`, `continuous_hNegVShear_uncurry`,
`continuous_shearLinFluctElement_time`, `continuous_linFluctElement_time`, `continuous_hNegPairing`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory ProbabilityTheory Filter Topology

/-- `x ≤ δ + x² / δ` in `ℝ≥0∞` for `0 < δ < ∞` (B.7.7 helper). -/
theorem le_add_sq_div {x δ : ENNReal} (hδ0 : δ ≠ 0) (hδt : δ ≠ ⊤) : x ≤ δ + x ^ 2 / δ := by
  rcases le_or_gt x δ with h | h
  · exact le_add_right h
  · refine le_add_left ?_
    rw [ENNReal.le_div_iff_mul_le (Or.inl hδ0) (Or.inl hδt), pow_two]
    exact mul_le_mul_right h.le x

/-- **Slutsky-type lemma on varying probability spaces** (B.7.7, rev3 L2314-2315): if `Y_n`
converges in law to `μ` against bounded continuous functions and `E d(X_n, Y_n)² → 0`, then `X_n`
converges in law to `μ`. -/
theorem tendsto_integral_of_lintegral_edist_sq {E : Type*} [PseudoEMetricSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [hP : ∀ n, IsProbabilityMeasure (P n)] {X Y : ∀ n, Ω n → E}
    (hX : ∀ n, Measurable (X n)) (hY : ∀ n, Measurable (Y n)) {μ : Measure E}
    [hμ : IsProbabilityMeasure μ]
    (hYlim : ∀ g : BoundedContinuousFunction E ℝ,
      Tendsto (fun n => ∫ ω, g (Y n ω) ∂(P n)) atTop (𝓝 (∫ x, g x ∂μ)))
    (hd : Tendsto (fun n => ∫⁻ ω, edist (X n ω) (Y n ω) ^ 2 ∂(P n)) atTop (𝓝 0))
    (g : BoundedContinuousFunction E ℝ) :
    Tendsto (fun n => ∫ ω, g (X n ω) ∂(P n)) atTop (𝓝 (∫ x, g x ∂μ)) := by
  have hprob : ∀ n, IsProbabilityMeasure ((P n).map (X n)) := fun n =>
    (Measure.isProbabilityMeasure_map_iff (hX n).aemeasurable).2 (hP n)
  let μs : ℕ → ProbabilityMeasure E := fun n => ⟨(P n).map (X n), hprob n⟩
  let μ' : ProbabilityMeasure E := ⟨μ, hμ⟩
  have hmap : ∀ (n : ℕ) (h : E → ℝ), Continuous h →
      ∫ x, h x ∂(μs n : Measure E) = ∫ ω, h (X n ω) ∂(P n) := fun n h hh =>
    integral_map (hX n).aemeasurable hh.aestronglyMeasurable
  have key : Tendsto μs atTop (𝓝 μ') := by
    rw [tendsto_iff_forall_lipschitz_integral_tendsto]
    rintro F ⟨C, hC⟩ ⟨L, hL⟩
    have hFc : Continuous F := hL.continuous
    let G : BoundedContinuousFunction E ℝ := BoundedContinuousFunction.mkOfBound ⟨F, hFc⟩ C hC
    have hGF : ∀ x, G x = F x := fun _ => rfl
    have hG := hYlim G
    simp only [hGF] at hG
    simp only [hmap _ F hFc]
    change Tendsto (fun n => ∫ ω, F (X n ω) ∂(P n)) atTop (𝓝 (∫ x, F x ∂μ))
    refine tendsto_of_tendsto_of_dist hG ?_
    -- integrability of `F ∘ X n`, `F ∘ Y n`
    have hint : ∀ n (Z : Ω n → E), Measurable Z → Integrable (fun ω => F (Z ω)) (P n) :=
      fun n Z hZ => Integrable.of_bound (hFc.measurable.comp hZ).aestronglyMeasurable ‖G‖
        (ae_of_all _ fun ω => by rw [← hGF]; exact G.norm_coe_le_norm (Z ω))
    -- the bound for every `δ > 0`
    have hbound : ∀ (δ : NNReal), δ ≠ 0 → ∀ n,
        edist (∫ ω, F (Y n ω) ∂(P n)) (∫ ω, F (X n ω) ∂(P n)) ≤
          (L : ENNReal) * ((δ : ENNReal) +
            (∫⁻ ω, edist (X n ω) (Y n ω) ^ 2 ∂(P n)) / (δ : ENNReal)) := by
      intro δ hδ n
      have hδ0 : (δ : ENNReal) ≠ 0 := by exact_mod_cast hδ
      rw [eDist_eq_eNorm_sub, ← integral_sub (hint n _ (hY n)) (hint n _ (hX n))]
      refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
      calc ∫⁻ ω, ‖F (Y n ω) - F (X n ω)‖ₑ ∂(P n)
          ≤ ∫⁻ ω, (L : ENNReal) * ((δ : ENNReal) + edist (X n ω) (Y n ω) ^ 2 * (δ : ENNReal)⁻¹)
              ∂(P n) := by
            refine lintegral_mono fun ω => ?_
            rw [← eDist_eq_eNorm_sub, edist_comm (X n ω)]
            refine (hL.edist_le_mul _ _).trans ?_
            gcongr
            rw [← div_eq_mul_inv]
            exact le_add_sq_div hδ0 ENNReal.coe_ne_top
        _ = (L : ENNReal) * ((δ : ENNReal) +
            (∫⁻ ω, edist (X n ω) (Y n ω) ^ 2 ∂(P n)) / (δ : ENNReal)) := by
            rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top,
              lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
              lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 hδ0), div_eq_mul_inv]
    have he : Tendsto (fun n => edist (∫ ω, F (Y n ω) ∂(P n)) (∫ ω, F (X n ω) ∂(P n))) atTop
        (𝓝 0) := by
      rw [ENNReal.tendsto_nhds_zero]
      intro ε hε
      obtain ⟨δ, hδpos, hδ⟩ := ENNReal.exists_nnreal_pos_mul_lt
        (ENNReal.coe_ne_top : ((L : NNReal) : ENNReal) ≠ ⊤) hε.ne'
      have hδ0 : (δ : ENNReal) ≠ 0 := by exact_mod_cast hδpos.ne'
      have hb : Tendsto (fun n => (L : ENNReal) * ((δ : ENNReal) +
          (∫⁻ ω, edist (X n ω) (Y n ω) ^ 2 ∂(P n)) / (δ : ENNReal))) atTop
          (𝓝 ((L : ENNReal) * ((δ : ENNReal) + 0 / (δ : ENNReal)))) :=
        ENNReal.Tendsto.const_mul (tendsto_const_nhds.add
          (ENNReal.Tendsto.div_const hd (Or.inr hδ0))) (Or.inr ENNReal.coe_ne_top)
      rw [ENNReal.zero_div, add_zero, mul_comm] at hb
      filter_upwards [hb.eventually_lt_const hδ] with n hn
      exact (hbound δ hδpos.ne' n).trans hn.le
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp he
    simpa [Function.comp_def, ← dist_edist] using this
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto] at key
  have := key g
  simp only [hmap _ g g.continuous] at this
  exact this

/-- **Joint continuity of the shear on `H^{-r}`** (rev3 L2255-2257; B.7.7): `(h, u) ↦ û ∘ vShear h id`
is continuous on `ℝ × H^{-r}`, `r ≥ 0` (strong continuity and the locally uniform operator bound
`(1 + |h|)^r`). -/
theorem continuous_hNegVShear_uncurry {r : ℝ} (hr : 0 ≤ r) :
    Continuous (fun p : ℝ × HNeg r => hNegVShear r p.1 p.2) := by
  choose V hV hVn using fun h : ℝ => hNegVShear_clm hr h
  rw [Metric.continuous_iff]
  rintro ⟨h0, u0⟩ ε hε
  set K : ℝ := (1 + (|h0| + 1)) ^ r + 1 with hKdef
  have hK0 : 0 < K := by positivity
  have h1 : Continuous fun h : ℝ => hNegVShear r h u0 := continuous_hNegVShear_apply hr u0
  obtain ⟨δ1, hδ1, hd1⟩ := Metric.continuous_iff.1 h1 h0 (ε / 2) (by positivity)
  refine ⟨min (min δ1 1) (ε / (2 * K)), by positivity, ?_⟩
  rintro ⟨h, u⟩ hp
  rw [Prod.dist_eq] at hp
  have hph : dist h h0 < min (min δ1 1) (ε / (2 * K)) := (le_max_left _ _).trans_lt hp
  have hpu : dist u u0 < min (min δ1 1) (ε / (2 * K)) := (le_max_right _ _).trans_lt hp
  have a1 := hd1 h (hph.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  have hh1 : dist h h0 < 1 := hph.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have a2 : ‖u - u0‖ < ε / (2 * K) := by
    rw [← dist_eq_norm]; exact hpu.trans_le (min_le_right _ _)
  have hVh : ‖V h‖ ≤ K := by
    refine (hVn h).trans ?_
    have habs : |h| ≤ |h0| + 1 := by
      rw [Real.dist_eq] at hh1
      have := abs_sub_abs_le_abs_sub h h0
      linarith
    have : (1 + |h|) ^ r ≤ (1 + (|h0| + 1)) ^ r :=
      Real.rpow_le_rpow (by positivity) (by linarith) hr
    linarith
  show dist (hNegVShear r h u) (hNegVShear r h0 u0) < ε
  rw [dist_eq_norm] at a1 ⊢
  have heq : hNegVShear r h u - hNegVShear r h0 u0 =
      V h (u - u0) + (hNegVShear r h u0 - hNegVShear r h0 u0) := by
    rw [← hV h, ← hV h, map_sub]; abel
  rw [heq]
  calc ‖V h (u - u0) + (hNegVShear r h u0 - hNegVShear r h0 u0)‖
      ≤ ‖V h (u - u0)‖ + ‖hNegVShear r h u0 - hNegVShear r h0 u0‖ := norm_add_le _ _
    _ ≤ K * ‖u - u0‖ + ‖hNegVShear r h u0 - hNegVShear r h0 u0‖ := by
        gcongr
        exact (V h).le_of_opNorm_le hVh _
    _ < K * (ε / (2 * K)) + ε / 2 := by gcongr
    _ = ε := by field_simp; ring

/-- **Continuity in time of the sheared field `𝒴^♯_N`** (rev3 L2266-2271, the Lipschitz estimate
`‖b_0^{t,φ_{t,ξ}} - b_0^{s,φ_{s,ξ}}‖_∞ ≲ |t - s| ⟨ξ⟩`; B.7.7, G46): for `r > 3` and every sample
`Z₀`, `t ↦ 𝒴^♯_N(t)` is continuous from `[0, T]` into `H^{-r}`.
Informal proof: `φ_{t,ξ}(z) = e^{-iξ·S_t z}` solves free transport, so by uniqueness of the adjoint
solutions (`adjoint_unique`) and linearity `b_0^{t,φ_{t,ξ}} - b_0^{s,φ_{s,ξ}} = b_0^{s,ψ}` with
`ψ = b_s^{t,φ_{t,ξ}} - φ_{s,ξ}`, and `‖ψ‖_∞ ≲ |t - s| ⟨ξ⟩` (only the bounded terms `E·∇_v b` and
the source `𝓛 b` of the equation remain after the free transport cancels); the `j = 0` bound of
`adjoint_bounds` gives `‖b_0^{s,ψ}‖_∞ ≲ ‖ψ‖_∞`. Hence, for each `ξ`, `t ↦ Y^♯(t, ξ)` (pairings of
`𝒵_N(0)` with the real and imaginary parts of `b_0^{t,φ_{t,ξ}}`) is continuous, and it is bounded
uniformly in `t, ξ` (`linFluctFourier_bounded`); the weight is finite for `r > 3`, so dominated
convergence (`continuous_Lp_two_of_dominated`) gives continuity in `HNeg r`. (In the unsheared
coordinates the increments of `b_0^{t,φ}` contain `(t - s) v·∇_x φ`, unbounded in `v`; this is why
the paper shears.) Risk: M (uniqueness, linearity and the `j = 0` bound of the adjoint solutions,
continuity in the final time). -/
theorem continuous_shearLinFluctElement_time {r : ℝ} (hr : 3 < r) {ω : ℝ}
    (hω : ω ∈ ({1, -1} : Set ℝ)) {T : ℝ} (hT : 0 < T) {W : Phase → ℝ} {n : ℝ}
    {fin : Phase → ℝ} (hfin : IsLongDatum W n fin) {f : ℝ → Phase → ℝ}
    (hf : IsClassicalVPSolution ω f) (hf0 : f 0 = fin) {b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ}
    (hb : IsAdjointFamily ω f T b) {N : ℕ} (Z₀ : Config N) :
    Continuous (fun t : Set.Icc (0 : ℝ) T => shearLinFluctElement r f b (t : ℝ) Z₀) := by
  sorry

/-- **Continuity in time of `𝒴_N`** (rev3 L2266-2271, L2314-2315; B.7.7, G46): for `r > 3` and
every sample `Z₀`, `t ↦ 𝒴_N(t) = hNegVShear r t 𝒴^♯_N(t)` (`linFluctElement_eq_hNegVShear`) is
continuous from `[0, T]` into `H^{-r}` (`continuous_shearLinFluctElement_time` and joint continuity
of the shear, `continuous_hNegVShear_uncurry`). -/
theorem continuous_linFluctElement_time {r : ℝ} (hr : 3 < r) {ω : ℝ}
    (hω : ω ∈ ({1, -1} : Set ℝ)) {T : ℝ} (hT : 0 < T) {W : Phase → ℝ} {n : ℝ}
    {fin : Phase → ℝ} (hfin : IsLongDatum W n fin) {f : ℝ → Phase → ℝ}
    (hf : IsClassicalVPSolution ω f) (hf0 : f 0 = fin) {b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ}
    (hb : IsAdjointFamily ω f T b) {N : ℕ} (Z₀ : Config N) :
    Continuous (fun t : Set.Icc (0 : ℝ) T => linFluctElement r f b (t : ℝ) Z₀) := by
  have hr0 : (0 : ℝ) ≤ r := by linarith
  have hS := continuous_shearLinFluctElement_time hr hω hT hfin hf hf0 hb Z₀
  have e : (fun t : Set.Icc (0 : ℝ) T => linFluctElement r f b (t : ℝ) Z₀) =
      fun t : Set.Icc (0 : ℝ) T => hNegVShear r (t : ℝ) (shearLinFluctElement r f b (t : ℝ) Z₀) :=
    funext fun t => (linFluctElement_eq_hNegVShear hr hω hT hfin hf hf0 hb t.2 Z₀).1
  rw [e]
  have h := (continuous_hNegVShear_uncurry hr0).comp (continuous_subtypeVal.prodMk hS)
  exact h

/-- **The pairing with a test function is continuous on `H^{-r}`** (B.I7.1, B.7.7): for `r > 3`
and `φ` smooth with compact support, `u ↦ ⟨u, φ⟩ = (2π)^{-6} Re ∫ û conj(φ̂)` is continuous on
`HNeg r`. Informal proof: `φ̂` is a Schwartz function, so `g := φ̂ (1 + |ξ|²)^r` lies in
`L²((1 + |ξ|²)^{-r} dξ)` and `∫ û conj(φ̂) dξ = ∫ û conj(g) (1 + |ξ|²)^{-r} dξ` is the `L²` inner
product of `u` with `g` for the weight (`withDensity`, `integral_withDensity_eq_integral_smul`);
Cauchy-Schwarz makes it a bounded linear functional. Risk: L-M (Schwartz decay of `phaseFourier φ`
on `Phase`, a product of two Euclidean spaces). -/
theorem continuous_hNegPairing {r : ℝ} (hr : 3 < r) {φ : Phase → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hφc : HasCompactSupport φ) :
    Continuous (fun u : HNeg r => hNegPairing r u φ) := by
  sorry

end CoulombCutoff
