module

public import CoulombCutoff.Short.S5Consequences.FluctuationsPath
public import CoulombCutoff.Infra.Flow.Shears

/-!
# `H^{-r}(ℝ⁶)`: pairing with test functions and the shears (infrastructure I7)

Infrastructure for rev3 Theorem 4 (`theo:fluct`, L304-327) and its proof (§7, L2254-2259:
"Let us work in the coordinates `S_t(x,v) := (x - tv, v)` ... By Fourier transformation and
density these shears act continuously on `H^{-r}` with uniformly bounded norms on `[0,T]`");
node B.I7.1.

Lean form. The space `H^{-r}(ℝ⁶)` is the existing `HNeg r` of Stage A
(`Short/S5Consequences/FluctuationsPath.lean`), realised on the Fourier side as
`L²(ℂ; (1 + |ξ|²)^{-r} dξ)` (not a second version: reused here). Fourier transforms use the
convention of `fluctFourier`: `ĝ(ξ) = ∫ e^{-i⟨ξ, z⟩} g(z) dz`, `⟨ξ, z⟩ = ξ_x·x + ξ_v·v`
(`phaseChar`, `phaseFourier`). Added here:
* `hNegPairing r u φ = (2π)^{-6} Re ∫ û(ξ) \overline{φ̂(ξ)} dξ`, the pairing `⟨u, φ⟩` of
  `u ∈ H^{-r}` with a real test function (Parseval; `hNegPairing_fluctElement` checks it against
  `⟨𝒵_N(t), φ⟩ = fluctPairing`);
* the shear `S_t = xShear (-t)` (Stage A, `Infra/Flow/Shears.lean`) acts on Fourier transforms
  by `û ↦ û ∘ S_tᵀ`, `S_tᵀ(ξ_x, ξ_v) = (ξ_x, ξ_v - t ξ_x) = vShear (-t) id ξ`
  (`phaseFourierMeasure_map_xShear`), and this is a bounded operator on `H^{-r}`, `r ≥ 0`, of norm
  at most `(1 + |t|)^r` (`shear_continuous_on_HNeg`), uniformly bounded for `t ∈ [0, T]`.

Differs from the paper: the norm of `HNeg r` omits the factor `(2π)^{-6}` (equivalent norms);
the paper's "uniformly bounded norms on `[0,T]`" is the explicit bound `(1 + |t|)^r`;
`r ≥ 0` (the paper uses `r > 3`).

Main declarations: `phaseChar`, `phaseFourier`, `phaseFourierMeasure`, `hNegPairing`,
`hNegPairing_fluctElement`, `phaseFourierMeasure_map_xShear`, `shear_continuous_on_HNeg`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- The character `z ↦ e^{-i⟨ξ, z⟩}`, `⟨ξ, z⟩ = ξ_x·x + ξ_v·v`, of the Fourier transform on
`ℝ⁶` (convention of `fluctFourier`; B.I7.1). -/
noncomputable def phaseChar (ξ z : Phase) : ℂ :=
  Complex.exp (-(Complex.I * (inner ℝ ξ.1 z.1 + inner ℝ ξ.2 z.2 : ℝ)))

/-- The Fourier transform `φ̂(ξ) = ∫ e^{-i⟨ξ, z⟩} φ(z) dz` of a real function on `ℝ⁶`
(B.I7.1). -/
noncomputable def phaseFourier (φ : Phase → ℝ) (ξ : Phase) : ℂ :=
  ∫ z, phaseChar ξ z * (φ z : ℂ)

/-- The Fourier transform `m̂(ξ) = ∫ e^{-i⟨ξ, z⟩} dm(z)` of a measure on `ℝ⁶` (B.I7.1). -/
noncomputable def phaseFourierMeasure (m : Measure Phase) (ξ : Phase) : ℂ :=
  ∫ z, phaseChar ξ z ∂m

/-- The pairing `⟨u, φ⟩ = (2π)^{-6} Re ∫ û(ξ) \overline{φ̂(ξ)} dξ` of `u ∈ H^{-r}(ℝ⁶)` (given by
its Fourier transform, an element of `HNeg r`) with a real test function `φ` (Parseval;
B.I7.1). The integrand is defined `volume`-a.e. since `hNegWeight r` and `volume` have the same
null sets. -/
noncomputable def hNegPairing (r : ℝ) (u : HNeg r) (φ : Phase → ℝ) : ℝ :=
  (2 * Real.pi) ^ (-(6 : ℝ)) *
    (∫ ξ, (u : Phase → ℂ) ξ * (starRingEnd ℂ) (phaseFourier φ ξ)).re

/-- Consistency of `hNegPairing` with the fluctuation field (B.I7.1; Fourier inversion): for
`r > 3`, a smooth compactly supported real `φ` and `f_t ≥ 0` integrable,
`⟨𝒵_N(t), φ⟩ = N^{-1/2} ∑_i (φ(z_i) - ∫ φ f_t dz)` (`fluctPairing`), where `𝒵_N(t)` is
`fluctElement` (rev3 Theorem 4, L310-311). -/
theorem hNegPairing_fluctElement {r : ℝ} (hr : 3 < r) (f : ℝ → Phase → ℝ) (t : ℝ)
    (hf0 : ∀ z, 0 ≤ f t z) (hfi : Integrable (f t)) {φ : Phase → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hφc : HasCompactSupport φ) {N : ℕ}
    (Z : Config N) :
    hNegPairing r (fluctElement r f t Z) φ = fluctPairing f φ t Z := by
  sorry

/-- The shear `S_t(x, v) = (x - t v, v)` acts on Fourier transforms of finite measures by
composition with `S_tᵀ(ξ_x, ξ_v) = (ξ_x, ξ_v - t ξ_x)`:
`((S_t)_# m)^(ξ) = m̂(S_tᵀ ξ)` (rev3 §7, L2254-2257; B.I7.1). -/
theorem phaseFourierMeasure_map_xShear (m : Measure Phase) [IsFiniteMeasure m] (t : ℝ)
    (ξ : Phase) :
    phaseFourierMeasure (m.map (xShear (-t))) ξ = phaseFourierMeasure m (vShear (-t) id ξ) := by
  have hc : Continuous (phaseChar ξ) := by
    unfold phaseChar; fun_prop
  have hS : Measurable (xShear (E := Pos) (-t)) := by
    unfold xShear; fun_prop
  unfold phaseFourierMeasure
  rw [integral_map hS.aemeasurable hc.aestronglyMeasurable]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only [phaseChar, xShear, vShear, id]
  congr 3
  simp [inner_add_right, inner_add_left, inner_smul_right, inner_smul_left]
  ring

/-- Auxiliary step for `shear_continuous_on_HNeg` (B.I7.1). -/
theorem shAux_BA (t : ℝ) (ξ : Phase) : vShear t id (vShear (-t) id ξ) = ξ := by
  simp [vShear]

/-- Auxiliary step for `shear_continuous_on_HNeg` (B.I7.1). -/
theorem shAux_AB (t : ℝ) (ξ : Phase) : vShear (-t) id (vShear t id ξ) = ξ := by
  simp [vShear]

/-- Auxiliary step for `shear_continuous_on_HNeg` (B.I7.1). -/
theorem shAux_norm (t : ℝ) (ζ : Phase) :
    phaseNormSq (vShear (-t) id ζ) ≤ (1 + |t|) ^ 2 * phaseNormSq ζ := by
  unfold phaseNormSq vShear
  simp only [id]
  have h1 : ‖ζ.2 + (-t) • ζ.1‖ ≤ ‖ζ.2‖ + |t| * ‖ζ.1‖ := by
    calc _ ≤ ‖ζ.2‖ + ‖(-t) • ζ.1‖ := norm_add_le _ _
      _ = _ := by rw [norm_smul, Real.norm_eq_abs, abs_neg]
  have h2 : ‖ζ.2 + (-t) • ζ.1‖ ^ 2 ≤ (‖ζ.2‖ + |t| * ‖ζ.1‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  have ha := norm_nonneg ζ.1
  have hb := norm_nonneg ζ.2
  have ht := abs_nonneg t
  have : |t| ^ 2 = t ^ 2 := sq_abs t
  nlinarith [sq_nonneg (‖ζ.1‖ - ‖ζ.2‖), mul_nonneg ht (sq_nonneg (‖ζ.1‖ - ‖ζ.2‖)), mul_nonneg ht ha, mul_nonneg ht hb, mul_nonneg ha hb, mul_nonneg ht (mul_nonneg ha hb)]

/-- Auxiliary step for `shear_continuous_on_HNeg` (B.I7.1). -/
theorem shAux_weight {r : ℝ} (hr : 0 ≤ r) (t : ℝ) (η : Phase) :
    (1 + phaseNormSq (vShear t id η)) ^ (-r) ≤
      ((1 + |t|) ^ r) ^ 2 * (1 + phaseNormSq η) ^ (-r) := by
  have hn : 0 ≤ phaseNormSq η := by unfold phaseNormSq; positivity
  have hn' : 0 ≤ phaseNormSq (vShear t id η) := by unfold phaseNormSq; positivity
  have key : 1 + phaseNormSq η ≤ (1 + |t|) ^ 2 * (1 + phaseNormSq (vShear t id η)) := by
    have := shAux_norm t (vShear t id η)
    have e : vShear (-t) id (vShear t id η) = η := shAux_AB t η
    rw [e] at this
    nlinarith [sq_nonneg (1 + |t|), abs_nonneg t]
  have h3 : (1 + phaseNormSq η) ^ r ≤ ((1 + |t|) ^ r) ^ 2 * (1 + phaseNormSq (vShear t id η)) ^ r := by
    calc (1 + phaseNormSq η) ^ r ≤ ((1 + |t|) ^ 2 * (1 + phaseNormSq (vShear t id η))) ^ r :=
          Real.rpow_le_rpow (by linarith) key hr
      _ = _ := by
        rw [Real.mul_rpow (by positivity) (by linarith)]
        congr 1
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_comm, Real.rpow_mul (by positivity)]
        norm_num
  rw [Real.rpow_neg (by linarith), Real.rpow_neg (by linarith)]
  have p1 : 0 < (1 + phaseNormSq η) ^ r := Real.rpow_pos_of_pos (by linarith) _
  have p2 : 0 < (1 + phaseNormSq (vShear t id η)) ^ r := Real.rpow_pos_of_pos (by linarith) _
  rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ p2 p1]
  linarith

/-- Auxiliary step for `shear_continuous_on_HNeg` (B.I7.1). -/
theorem shAux_measurable_wt (r : ℝ) : Measurable (fun ξ : Phase => (1 + phaseNormSq ξ) ^ (-r)) := by
  unfold phaseNormSq; fun_prop

/-- Auxiliary step for `shear_continuous_on_HNeg` (B.I7.1). -/
theorem shAux_map_le {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    (hNegWeight r).map (vShear (-t) id) ≤
      ENNReal.ofReal (((1 + |t|) ^ r) ^ 2) • hNegWeight r := by
  have hmp := measurePreserving_vShear (E := Pos) (-t) (G := id) measurable_id
  have hA : Measurable (vShear (E := Pos) (-t) id) := hmp.measurable
  refine Measure.le_iff.2 fun s hs => ?_
  rw [Measure.map_apply hA hs, smul_apply, smul_eq_mul]
  unfold hNegWeight
  rw [withDensity_apply _ (hA hs), withDensity_apply _ hs]
  have hg : Measurable (fun η : Phase => ENNReal.ofReal ((1 + phaseNormSq (vShear t id η)) ^ (-r))) := by
    have : Measurable (vShear (E := Pos) t id) := by unfold vShear; fun_prop
    exact ENNReal.measurable_ofReal.comp ((shAux_measurable_wt r).comp this)
  have h1 : ∫⁻ ξ in vShear (-t) id ⁻¹' s, ENNReal.ofReal ((1 + phaseNormSq ξ) ^ (-r)) =
      ∫⁻ η in s, ENNReal.ofReal ((1 + phaseNormSq (vShear t id η)) ^ (-r)) := by
    rw [← hmp.setLIntegral_comp_preimage hs hg]
    simp only [shAux_BA]
  rw [h1, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun η => ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (shAux_weight hr t η)

/-- Auxiliary step for `shear_continuous_on_HNeg` (B.I7.1). -/
theorem shAux_memLp {r : ℝ} (hr : 0 ≤ r) (t : ℝ) (u : HNeg r) :
    MemLp (fun ξ => (u : Phase → ℂ) (vShear (-t) id ξ)) 2 (hNegWeight r) ∧
    eLpNorm (fun ξ => (u : Phase → ℂ) (vShear (-t) id ξ)) 2 (hNegWeight r) ≤
      ENNReal.ofReal ((1 + |t|) ^ r) * eLpNorm (u : Phase → ℂ) 2 (hNegWeight r) := by
  have hmp := measurePreserving_vShear (E := Pos) (-t) (G := id) measurable_id
  have hA : Measurable (vShear (E := Pos) (-t) id) := hmp.measurable
  set K := ENNReal.ofReal (((1 + |t|) ^ r) ^ 2) with hK
  have hle := shAux_map_le hr t
  have hu : AEStronglyMeasurable (u : Phase → ℂ) (hNegWeight r) := Lp.aestronglyMeasurable u
  have hu' : AEStronglyMeasurable (u : Phase → ℂ) ((hNegWeight r).map (vShear (-t) id)) :=
    (hu.smul_measure K).mono_measure hle
  have hnorm : eLpNorm (fun ξ => (u : Phase → ℂ) (vShear (-t) id ξ)) 2 (hNegWeight r) =
      eLpNorm (u : Phase → ℂ) 2 ((hNegWeight r).map (vShear (-t) id)) :=
    (eLpNorm_map_measure hu' hA.aemeasurable).symm
  have hb : eLpNorm (fun ξ => (u : Phase → ℂ) (vShear (-t) id ξ)) 2 (hNegWeight r) ≤
      ENNReal.ofReal ((1 + |t|) ^ r) * eLpNorm (u : Phase → ℂ) 2 (hNegWeight r) := by
    rw [hnorm]
    calc _ ≤ eLpNorm (u : Phase → ℂ) 2 (K • hNegWeight r) := eLpNorm_mono_measure _ hle
      _ = K ^ (1 / (2 : ENNReal)).toReal • eLpNorm (u : Phase → ℂ) 2 (hNegWeight r) :=
          eLpNorm_smul_measure_of_ne_top (by norm_num) _ _ hu
      _ = _ := by
        rw [smul_eq_mul, hK]
        congr 1
        have hc : (0 : ℝ) ≤ (1 + |t|) ^ r := by positivity
        have h12 : (1 / (2 : ENNReal)).toReal = 1 / 2 := by simp
        rw [h12, ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num)]
        congr 1
        rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hc]
  have hmem : MemLp (fun ξ => (u : Phase → ℂ) (vShear (-t) id ξ)) 2 (hNegWeight r) :=
    (memLp_iff_eLpNorm_of_pos (by norm_num)).2
      (hb.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.eLpNorm_lt_top u)))
  exact ⟨hmem, hb⟩


/-- rev3 §7 (L2254-2257; B.I7.1): "By Fourier transformation and density these shears act
continuously on `H^{-r}` with uniformly bounded norms on `[0, T]`". On the Fourier side the
shear `S_t` is `û ↦ û ∘ S_tᵀ` (`phaseFourierMeasure_map_xShear`); for `r ≥ 0` it is a bounded
operator on `HNeg r` of norm at most `(1 + |t|)^r`. -/
theorem shear_continuous_on_HNeg {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    ∃ S : HNeg r →L[ℂ] HNeg r,
      (∀ u : HNeg r, (S u : Phase → ℂ) =ᵐ[hNegWeight r] fun ξ => (u : Phase → ℂ) (vShear (-t) id ξ)) ∧
      ‖S‖ ≤ (1 + |t|) ^ r := by
  have hmp := measurePreserving_vShear (E := Pos) (-t) (G := id) measurable_id
  have hA : Measurable (vShear (E := Pos) (-t) id) := hmp.measurable
  have hac : (hNegWeight r).map (vShear (-t) id) ≪ hNegWeight r :=
    Measure.absolutelyContinuous_of_le_smul (shAux_map_le hr t)
  have hqmp : QuasiMeasurePreserving (vShear (E := Pos) (-t) id) (hNegWeight r) (hNegWeight r) :=
    ⟨hA.aemeasurable, hac⟩
  let f : HNeg r → HNeg r := fun u => (shAux_memLp hr t u).1.toLp _
  have hf : ∀ u, (f u : Phase → ℂ) =ᵐ[hNegWeight r] fun ξ => (u : Phase → ℂ) (vShear (-t) id ξ) :=
    fun u => MemLp.coeFn_toLp _
  have hadd : ∀ u v, f (u + v) = f u + f v := by
    intro u v
    refine Lp.ext ?_
    have h1 := hf (u + v)
    have h2 := hf u
    have h3 := hf v
    have h4 : ((u + v : HNeg r) : Phase → ℂ) ∘ vShear (-t) id =ᵐ[hNegWeight r]
        ((u : Phase → ℂ) + (v : Phase → ℂ)) ∘ vShear (-t) id :=
      hqmp.ae_eq_comp (Lp.coeFn_add u v)
    filter_upwards [h1, h2, h3, h4, Lp.coeFn_add (f u) (f v)] with x a b c d e
    rw [e, Pi.add_apply, a, b, c]
    simpa [Function.comp_def] using d
  have hsmul : ∀ (c : ℂ) u, f (c • u) = c • f u := by
    intro c u
    refine Lp.ext ?_
    have h1 := hf (c • u)
    have h2 := hf u
    have h4 : ((c • u : HNeg r) : Phase → ℂ) ∘ vShear (-t) id =ᵐ[hNegWeight r]
        (c • (u : Phase → ℂ)) ∘ vShear (-t) id :=
      hqmp.ae_eq_comp (Lp.coeFn_smul c u)
    filter_upwards [h1, h2, h4, Lp.coeFn_smul c (f u)] with x a b d e
    rw [e, Pi.smul_apply, a, b]
    simpa [Function.comp_def] using d
  have hbd : ∀ u, ‖f u‖ ≤ (1 + |t|) ^ r * ‖u‖ := by
    intro u
    have hb := (shAux_memLp hr t u).2
    rw [Lp.norm_toLp, Lp.norm_def]
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_lt_top u).ne) hb
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at this
  let L : HNeg r →ₗ[ℂ] HNeg r := ⟨⟨f, hadd⟩, hsmul⟩
  exact ⟨L.mkContinuous _ hbd, hf, LinearMap.mkContinuous_norm_le _ (by positivity) hbd⟩


end CoulombCutoff
