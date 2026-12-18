module

public import CoulombCutoff.Long.S7Fluct.Shear
public import CoulombCutoff.Infra.Fluct.HilbertCLT
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Fourier.FourierTransformDeriv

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
* `continuous_shearLinFluctElement_time` (proved): for every sample, `t ↦ 𝒴^♯_N(t)` is continuous
  on `[0,T]` (the Lipschitz estimate `adjoint_shear_lipschitz` of rev3 L2266-2271, in the sheared
  coordinates, through `continuous_shearLinFluctElement_joint` in `Shear.lean`);
* `continuous_linFluctElement_time` (proved from it): `t ↦ 𝒴_N(t) = hNegVShear r t 𝒴^♯_N(t)` is
  continuous;
* `phaseFourier_decay` (proved): `|φ̂(ξ)| (1 + |ξ|²)^k` is bounded for a test function `φ`;
* `continuous_hNegPairing` (proved from `phaseFourier_decay`): `u ↦ ⟨u, φ⟩` is continuous
  on `H^{-r}` for smooth compactly supported `φ` (used to transport the covariance of the limit
  along finite-dimensional laws): it is `(2π)^{-6} Re ⟪φ̂ (1 + |ξ|²)^r, u⟫_{L²(hNegWeight r)}`.

Differs from the paper: the paper writes "Kolmogorov's criterion gives tightness and undoing the
shear proves the convergence" and "`𝒴_N` and `𝒵_N` differ by `o(1)`"; the Slutsky step and the
two continuity facts are not written there.

Main declarations: `tendsto_integral_of_lintegral_edist_sq`, `continuous_hNegVShear_uncurry`,
`continuous_shearLinFluctElement_time`, `continuous_linFluctElement_time`, `phaseFourier_decay`,
`continuous_phaseFourier`, `continuous_hNegPairing`.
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
the paper shears.) Lean route: restriction of the joint continuity
`continuous_shearLinFluctElement_joint` (`Shear.lean`), whose time regularity is the paper's
Lipschitz estimate `adjoint_shear_lipschitz` (B.7.4). -/
theorem continuous_shearLinFluctElement_time {r : ℝ} (hr : 3 < r) {ω : ℝ}
    (hω : ω ∈ ({1, -1} : Set ℝ)) {T : ℝ} (hT : 0 < T) {W : Phase → ℝ} {n : ℝ}
    {fin : Phase → ℝ} (hfin : IsLongDatum W n fin) {f : ℝ → Phase → ℝ}
    (hf : IsClassicalVPSolution ω f) (hf0 : f 0 = fin) {b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ}
    (hb : IsAdjointFamily ω f T b) {N : ℕ} (Z₀ : Config N) :
    Continuous (fun t : Set.Icc (0 : ℝ) T => shearLinFluctElement r f b (t : ℝ) Z₀) := by
  have hJ := continuous_shearLinFluctElement_joint hr hω hT hfin hf hf0 hb N
  have h' := hJ.comp
    ((continuous_const : Continuous fun _ : Set.Icc (0 : ℝ) T => Z₀).prodMk continuous_id)
  exact h'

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

section Decay

open Real
open scoped FourierTransform

/-- The pairing `⟨z, ξ⟩ = ⟨z_x, ξ_x⟩ + ⟨z_v, ξ_v⟩` of `ℝ⁶` as a continuous bilinear form (the
bilinear form of `phaseFourier`, for Mathlib's `VectorFourier.fourierIntegral`; B.7.7 helper). -/
noncomputable def phasePairingBil : Phase →L[ℝ] Phase →L[ℝ] ℝ :=
  (innerSL ℝ (E := Pos)).bilinearComp (ContinuousLinearMap.fst ℝ Pos Pos)
      (ContinuousLinearMap.fst ℝ Pos Pos) +
    (innerSL ℝ (E := Pos)).bilinearComp (ContinuousLinearMap.snd ℝ Pos Pos)
      (ContinuousLinearMap.snd ℝ Pos Pos)

/-- `phasePairingBil z ξ = ⟨z_x, ξ_x⟩ + ⟨z_v, ξ_v⟩` (B.7.7 helper). -/
theorem phasePairingBil_apply (z ξ : Phase) :
    phasePairingBil z ξ = inner ℝ z.1 ξ.1 + inner ℝ z.2 ξ.2 := by
  simp [phasePairingBil]

/-- `(1 + P)^k ≤ 2^k (1 + P^k)` for `P ≥ 0` (B.7.7 helper). -/
theorem one_add_pow_le_two_pow_mul (P : ℝ) (hP : 0 ≤ P) (k : ℕ) : (1 + P) ^ k ≤ 2 ^ k * (1 + P ^ k) := by
  rcases le_total P 1 with h | h
  · calc (1 + P) ^ k ≤ 2 ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
      _ ≤ 2 ^ k * (1 + P ^ k) := le_mul_of_one_le_right (by positivity)
          (by linarith [pow_nonneg hP k])
  · calc (1 + P) ^ k ≤ (2 * P) ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
      _ = 2 ^ k * P ^ k := mul_pow _ _ _
      _ ≤ 2 ^ k * (1 + P ^ k) := by gcongr; linarith

/-- **Decay of the Fourier transform of a test function** (B.I7.1, B.7.7 helper; risk L-M): for
`φ` smooth with compact support on `ℝ⁶`, `|φ̂(ξ)| (1 + |ξ|²)^k` is bounded for every `k`.
Proof: `phaseFourier φ ξ = F(ξ / 2π)` with `F` Mathlib's `VectorFourier.fourierIntegral` for the
bilinear form `phasePairingBil`; by `VectorFourier.fourierIntegral_iteratedFDeriv`, the Fourier
transform of `D^n φ` evaluated at `(w, …, w)` is `(2πi)^n ⟨w, w⟩^n F(w)`, so
`(2π)^n |w|^{2n} |F(w)| ≤ ‖D^n φ‖_{L¹} ‖w‖^n` with `‖w‖² ≤ |w|²` (sup norm); take `n = 2k`. -/
theorem phaseFourier_decay {φ : Phase → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hφc : HasCompactSupport φ) (k : ℕ) :
    ∃ C : ℝ, ∀ ξ : Phase, ‖phaseFourier φ ξ‖ * (1 + phaseNormSq ξ) ^ k ≤ C := by
  have hvol : (volume : Measure Phase).IsAddHaarMeasure :=
    inferInstanceAs (Measure.prod (volume : Measure Pos) (volume : Measure Pos)).IsAddHaarMeasure
  set ψ : Phase → ℂ := fun z => (φ z : ℂ) with hψ
  have hψc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ := Complex.ofRealCLM.contDiff.comp hφ
  have hψs : HasCompactSupport ψ := hφc.comp_left Complex.ofReal_zero
  set L := phasePairingBil with hL
  set F : Phase → ℂ := VectorFourier.fourierIntegral 𝐞 volume L.toLinearMap₁₂ ψ with hF
  have hint : ∀ n : ℕ, Integrable (iteratedFDeriv ℝ n ψ) volume := fun n =>
    (hψc.continuous_iteratedFDeriv (by exact_mod_cast le_top)).integrable_of_hasCompactSupport
      (hψs.iteratedFDeriv n)
  set I : ℕ → ℝ := fun n => ∫ v, ‖iteratedFDeriv ℝ n ψ v‖ with hI
  have hI0 : ∀ n, 0 ≤ I n := fun n => integral_nonneg fun _ => norm_nonneg _
  have hPnn : ∀ w : Phase, 0 ≤ phaseNormSq w := fun w => by unfold phaseNormSq; positivity
  have hLw : ∀ w : Phase, L w w = phaseNormSq w := by
    intro w; rw [hL, phasePairingBil_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    rfl
  have hnorm2 : ∀ w : Phase, ‖w‖ ^ 2 ≤ phaseNormSq w := by
    intro w
    rw [Prod.norm_def]
    unfold phaseNormSq
    rcases le_total ‖w.1‖ ‖w.2‖ with h | h
    · rw [max_eq_right h]; nlinarith [norm_nonneg w.1]
    · rw [max_eq_left h]; nlinarith [norm_nonneg w.2]
  have hkey : ∀ (n : ℕ) (w : Phase),
      (2 * π) ^ n * phaseNormSq w ^ n * ‖F w‖ ≤ I n * ‖w‖ ^ n := by
    intro n w
    have hD := VectorFourier.fourierIntegral_iteratedFDeriv L (μ := volume) (f := ψ)
      (N := ⊤) hψc (fun n _ => hint n) (n := n) le_top
    have h1 := congrFun hD w
    have h2 : ‖VectorFourier.fourierPowSMulRight (-L.flip) F w n (fun _ => w)‖ ≤
        I n * ‖w‖ ^ n := by
      rw [← h1]
      refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact mul_le_mul_of_nonneg_right
        (VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _) (by positivity)
    rw [VectorFourier.fourierPowSMulRight_apply] at h2
    have e : ((-L.flip) w) w = -phaseNormSq w := by rw [← hLw]; rfl
    simp only [e, Finset.prod_const, Finset.card_univ, Fintype.card_fin, norm_smul, norm_pow,
      norm_neg, Complex.norm_mul, Complex.norm_I, mul_one, Real.norm_eq_abs] at h2
    have h3 : ‖(2 : ℂ)‖ * ‖(π : ℂ)‖ = 2 * π := by
      rw [Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos pi_pos]
    rw [h3, abs_of_nonneg (hPnn w)] at h2
    calc (2 * π) ^ n * phaseNormSq w ^ n * ‖F w‖
        = (2 * π) ^ n * (phaseNormSq w ^ n * ‖F w‖) := by ring
      _ ≤ I n * ‖w‖ ^ n := h2
  set A : ℝ := I (2 * k) / (2 * π) ^ (2 * k) with hA
  have hA0 : 0 ≤ A := div_nonneg (hI0 _) (by positivity)
  have hdec : ∀ w : Phase, phaseNormSq w ^ k * ‖F w‖ ≤ A := by
    intro w
    have hk := hkey (2 * k) w
    have hw : ‖w‖ ^ (2 * k) ≤ phaseNormSq w ^ k := by
      rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) (hnorm2 w) k
    have hk' : (2 * π) ^ (2 * k) * (phaseNormSq w ^ k * phaseNormSq w ^ k) * ‖F w‖ ≤
        I (2 * k) * phaseNormSq w ^ k := by
      rw [← pow_add, ← two_mul]
      exact hk.trans (mul_le_mul_of_nonneg_left hw (hI0 _))
    rcases eq_or_lt_of_le (pow_nonneg (hPnn w) k) with h0 | hpos
    · rw [← h0, zero_mul]; exact hA0
    · rw [hA, le_div_iff₀ (by positivity)]
      have : phaseNormSq w ^ k * ((2 * π) ^ (2 * k) * (phaseNormSq w ^ k * ‖F w‖)) ≤
          phaseNormSq w ^ k * I (2 * k) := by nlinarith
      have := le_of_mul_le_mul_left this hpos
      linarith
  have hF0 : ∀ w, ‖F w‖ ≤ I 0 := by
    intro w; have := hkey 0 w; simpa using this
  have hscale : ∀ ξ : Phase, phaseFourier φ ξ = F ((2 * π)⁻¹ • ξ) := by
    intro ξ
    have e : ∀ z : Phase, phaseChar ξ z * (φ z : ℂ) =
        𝐞 (-(L.toLinearMap₁₂ z ((2 * π)⁻¹ • ξ))) • ψ z := by
      intro z
      have hl : L.toLinearMap₁₂ z ((2 * π)⁻¹ • ξ) =
          (2 * π)⁻¹ * (inner ℝ z.1 ξ.1 + inner ℝ z.2 ξ.2) := by
        show L z ((2 * π)⁻¹ • ξ) = _
        rw [map_smul, smul_eq_mul, hL, phasePairingBil_apply]
      rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, hl]
      unfold phaseChar
      congr 1
      congr 1
      rw [real_inner_comm z.1 ξ.1, real_inner_comm z.2 ξ.2]
      push_cast
      field_simp
    show ∫ z, phaseChar ξ z * (φ z : ℂ) =
      ∫ z, 𝐞 (-(L.toLinearMap₁₂ z ((2 * π)⁻¹ • ξ))) • ψ z
    simp_rw [e]
  refine ⟨((2 * π) ^ 2) ^ k * (2 ^ k * (I 0 + A)), fun ξ => ?_⟩
  set w : Phase := (2 * π)⁻¹ • ξ with hw
  have hξ : phaseNormSq ξ = (2 * π) ^ 2 * phaseNormSq w := by
    rw [hw]; unfold phaseNormSq
    simp only [Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 (by positivity : (0 : ℝ) < 2 * π))]
    field_simp
  rw [hscale, hξ]
  have hc : (1 : ℝ) ≤ (2 * π) ^ 2 := by nlinarith [pi_gt_three]
  have hb : 1 + (2 * π) ^ 2 * phaseNormSq w ≤ (2 * π) ^ 2 * (1 + phaseNormSq w) := by
    nlinarith
  calc ‖F w‖ * (1 + (2 * π) ^ 2 * phaseNormSq w) ^ k
      ≤ ‖F w‖ * ((2 * π) ^ 2 * (1 + phaseNormSq w)) ^ k := by
        gcongr
        nlinarith [hPnn w]
    _ = ((2 * π) ^ 2) ^ k * ((1 + phaseNormSq w) ^ k * ‖F w‖) := by rw [mul_pow]; ring
    _ ≤ ((2 * π) ^ 2) ^ k * (2 ^ k * (1 + phaseNormSq w ^ k) * ‖F w‖) := by
        gcongr; exact one_add_pow_le_two_pow_mul _ (hPnn w) k
    _ = ((2 * π) ^ 2) ^ k * (2 ^ k * (‖F w‖ + phaseNormSq w ^ k * ‖F w‖)) := by ring
    _ ≤ ((2 * π) ^ 2) ^ k * (2 ^ k * (I 0 + A)) := by
        gcongr
        · exact hF0 w
        · exact hdec w


end Decay

/-- `ξ ↦ φ̂(ξ)` is continuous for `φ` continuous with compact support (dominated convergence,
`|e^{-i⟨ξ,z⟩}| = 1`; B.7.7 helper). -/
theorem continuous_phaseFourier {φ : Phase → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    Continuous (phaseFourier φ) := by
  have hc : Continuous fun p : Phase × Phase => phaseChar p.1 p.2 := by
    unfold phaseChar; fun_prop
  have hnorm : ∀ ξ z, ‖phaseChar ξ z‖ = 1 := fun ξ z => by
    unfold phaseChar; rw [Complex.norm_exp]; simp
  refine continuous_of_dominated (bound := fun z => ‖φ z‖)
    (fun ξ => ((hc.comp (continuous_const.prodMk continuous_id)).mul
      (Complex.continuous_ofReal.comp hφ)).aestronglyMeasurable)
    (fun ξ => ae_of_all _ fun z => by rw [norm_mul, hnorm, one_mul, Complex.norm_real])
    (hφ.integrable_of_hasCompactSupport hφc).norm
    (ae_of_all _ fun z => (hc.comp (continuous_id.prodMk continuous_const)).mul continuous_const)

/-- **The pairing with a test function is continuous on `H^{-r}`** (B.I7.1, B.7.7): for `r > 3`
and `φ` smooth with compact support, `u ↦ ⟨u, φ⟩ = (2π)^{-6} Re ∫ û conj(φ̂)` is continuous on
`HNeg r`. Informal proof: `φ̂` is a Schwartz function, so `g := φ̂ (1 + |ξ|²)^r` lies in
`L²((1 + |ξ|²)^{-r} dξ)` and `∫ û conj(φ̂) dξ = ∫ û conj(g) (1 + |ξ|²)^{-r} dξ` is the `L²` inner
product of `u` with `g` for the weight (`withDensity`, `integral_withDensity_eq_integral_smul`);
Cauchy-Schwarz makes it a bounded linear functional. Lean route: `phaseFourier_decay` with
`k = ⌈r⌉` makes `g` bounded, hence in `L²` of the finite weight (`memLp_hNegWeight_of_bounded`),
and the pairing is `(2π)^{-6} Re ⟪g, u⟫` (`L2.inner_def`). -/
theorem continuous_hNegPairing {r : ℝ} (hr : 3 < r) {φ : Phase → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hφc : HasCompactSupport φ) :
    Continuous (fun u : HNeg r => hNegPairing r u φ) := by
  have := isFiniteMeasure_hNegWeight hr
  have hr0 : 0 ≤ r := by linarith
  have hpos : ∀ ξ, 0 < 1 + phaseNormSq ξ := fun ξ => by unfold phaseNormSq; positivity
  set g : Phase → ℂ := fun ξ => phaseFourier φ ξ * (((1 + phaseNormSq ξ) ^ r : ℝ) : ℂ) with hg
  have hFc := continuous_phaseFourier hφ.continuous hφc
  have hpc : Continuous fun ξ : Phase => 1 + phaseNormSq ξ := by unfold phaseNormSq; fun_prop
  have hgc : Continuous g := hFc.mul (Complex.continuous_ofReal.comp
    (hpc.rpow_const fun ξ => Or.inl (hpos ξ).ne'))
  obtain ⟨C, hC⟩ := phaseFourier_decay hφ hφc ⌈r⌉₊
  have hgb : ∀ ξ, ‖g ξ‖ ≤ C := by
    intro ξ
    rw [hg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (hpos ξ).le _)]
    refine le_trans ?_ (hC ξ)
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [hpos ξ, show 0 ≤ phaseNormSq ξ by unfold phaseNormSq; positivity]) (Nat.le_ceil r)
  have hgm : MemLp g 2 (hNegWeight r) := memLp_hNegWeight_of_bounded hr hgc.aestronglyMeasurable C hgb
  set G : HNeg r := hgm.toLp g with hG
  have key : ∀ u : HNeg r, hNegPairing r u φ = (2 * Real.pi) ^ (-(6 : ℝ)) * (inner ℂ G u).re := by
    intro u
    unfold hNegPairing
    congr 2
    rw [MeasureTheory.L2.inner_def]
    have hae : ∀ᵐ ξ ∂(hNegWeight r), inner ℂ (G ξ) (u ξ) = (starRingEnd ℂ) (g ξ) * u ξ := by
      filter_upwards [MemLp.coeFn_toLp hgm] with ξ hξ
      rw [hξ]; simp [mul_comm]
    have hwint : ∀ F : Phase → ℂ, ∫ ξ, F ξ ∂(hNegWeight r) =
        ∫ ξ, (ENNReal.ofReal ((1 + phaseNormSq ξ) ^ (-r))).toReal • F ξ :=
      fun F => integral_withDensity_eq_integral_toReal_smul
        (by unfold phaseNormSq; fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) F
    rw [integral_congr_ae hae, hwint]
    congr 1
    funext ξ
    rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (hpos ξ).le _), hg]
    simp only [map_mul, Complex.conj_ofReal]
    rw [Complex.real_smul]
    have h1 : ((1 + phaseNormSq ξ) ^ (-r) : ℝ) * (1 + phaseNormSq ξ) ^ r = 1 := by
      rw [← Real.rpow_add (hpos ξ)]; simp
    calc u ξ * (starRingEnd ℂ) (phaseFourier φ ξ)
        = (((1 + phaseNormSq ξ) ^ (-r) * (1 + phaseNormSq ξ) ^ r : ℝ) : ℂ) * (u ξ * (starRingEnd ℂ) (phaseFourier φ ξ)) := by rw [h1]; simp
      _ = _ := by push_cast; ring
  have hcont : Continuous fun u : HNeg r => (2 * Real.pi) ^ (-(6 : ℝ)) * (inner ℂ G u).re :=
    continuous_const.mul (Complex.continuous_re.comp (continuous_const.inner continuous_id))
  exact hcont.congr fun u => (key u).symm


end CoulombCutoff
