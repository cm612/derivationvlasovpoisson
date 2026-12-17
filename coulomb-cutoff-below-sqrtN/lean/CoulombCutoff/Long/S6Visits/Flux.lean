module

public import CoulombCutoff.Long.S2Law.ReferenceDensity
public import CoulombCutoff.Short.S5Consequences.CountLimit
public import CoulombCutoff.Long.S2Law.Bounds
public import CoulombCutoff.Infra.VP.Characteristics

/-!
# Finiteness of the flux (rev3 `eq:flux`)

Realises `eq:flux` of rev3 §6.1 (L2030-2038; node B.6.1, R3.6.1):
`∫_0^T ∫_{ℝ⁹} |v - v'| W_t(x,v) W_t(x,v') dx dv dv' dt < +∞`, `W_t = W ∘ φ_{0,t}`
(`transportedWeight`), for a datum `(W, n, f_in)` of `eq:data` and the classical solution `f` with
its characteristics `φ`; "this explains why we need no first moment".

Lean form: the integral is a lower integral in `ℝ≥0∞` and the statement is `< ⊤`
(`flux_finite`), so that finiteness is not hidden by a Bochner junk value. The integration over
`ℝ⁹` is over `Pos × Pos × Pos` with `q = (x, v, v')`, as in `collisionRate` (A.S5.8).

Additional claim (not printed): `collisionRate` (the main term `𝒜(I)` of `eq:visitlaw`) is a
Bochner integral, hence `0` if the integrand is not integrable. Since `f_t ≤ C W_t` the integrand
with `f` is integrable on `[0,T] × ℝ⁹` (Q39); `collisionIntegrand_integrable` states this, so
that `collisionRate f I` is not a junk value (needed by `VisitsStatement`).

Differs from the paper: the paper takes `W_t` as given by `eq:weight`; here `φ` is any family of
characteristics (unique, A.I4.1) and the constant depends on `ω, T` and the datum only.

Proof status: `flux_finite` and `collisionIntegrand_integrable` are proved from `weight_bound`,
`vp_bounds_long`, `exists_vlasovCharacteristic` and the leaf `flux_free_lintegral_lt_top` (the
free-streaming flux integral, the paper's line-integral argument).

Main declarations: `flux_free_lintegral_lt_top`, `flux_finite`, `collisionIntegrand_integrable`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- **The flux integral for the free weight** (rev3 L2030-2038, R3.6.1; B.6.1; leaf of
`flux_finite`): for a datum `W` of `eq:data`,
`∫_0^T ∫ |v - v'| W(x - tv, v) W(x - tv', v') dx dv dv' dt < ∞`.

Informal proof (the paper's): change variables `x ↦ X = x - tv` (a measure preserving shear of
`ℝ³ × ℝ³`, for fixed `t, v, v'`): the integrand becomes `|u| W(X, v) W(X + t u, v')`, `u = v - v'`.
By Tonelli integrate first in `t`: `∫_0^T |u| W(X + t u, v') dt` is the integral of `W(·, v')` along a
segment of the line through `X` with direction `u/|u|` (arclength parametrisation, length `T|u|`).
Since `|∇W| ≤ C W`, Harnack gives `W(y, v') ≤ e^{C} W(y', v')` for `|y - y'| ≤ 1`, so the line integral
is at most `C' ∫_{ℝ³} W(y, v') dy =: C' w(v')` (average over parallel translates within distance one
and integrate over the unit disc transversal to the line). Hence the whole integral is at most
`C' ∫ W(X, v) dX dv ∫ w(v') dv' = C'` (the segment bound is uniform in `T`). No first moment of `W` in `v` is needed. Risk: M (Tonelli on `ℝ ×
ℝ³ × ℝ³ × ℝ³`, the shear change of variables, and the line-integral Harnack bound). -/
theorem flux_free_lintegral_lt_top {W : Phase → ℝ} {n : ℝ} {fin : Phase → ℝ}
    (hD : IsLongDatum W n fin) {T : ℝ} (hT : 0 < T) :
    ∫⁻ t in Set.Icc (0 : ℝ) T, ∫⁻ q : Pos × Pos × Pos,
      ENNReal.ofReal (‖q.2.1 - q.2.2‖ * W (q.1 - t • q.2.1, q.2.1) *
        W (q.1 - t • q.2.2, q.2.2)) < ⊤ := by
  sorry

/-- **`eq:flux`** (rev3 L2030-2038, R3.6.1; B.6.1): `∫_0^T ∫ |v - v'| W_t(x,v) W_t(x,v') < ∞`. -/
theorem flux_finite :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T : ℝ, 0 < T → ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
      IsLongDatum W n fin → ∀ f : ℝ → Phase → ℝ, IsClassicalVPSolution ω f → f 0 = fin →
      ∀ φ : ℝ → ℝ → Phase → Phase, IsVlasovCharacteristic ω f φ →
        ∫⁻ t in Set.Icc (0 : ℝ) T, ∫⁻ q : Pos × Pos × Pos,
          ENNReal.ofReal (‖q.2.1 - q.2.2‖ * transportedWeight W φ t (q.1, q.2.1) *
            transportedWeight W φ t (q.1, q.2.2)) < ⊤ := by
  intro ω hω T hT W n fin hD f hf hf0 φ hφ
  obtain ⟨C, hC, hW⟩ := weight_bound ω hω T hT W n fin hD
  have hfree := flux_free_lintegral_lt_top hD hT
  refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := C * C)) hfree)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun q => ?_
  have ht' : t ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨-, h1, -⟩ := hW f hf hf0 φ hφ t ht' q.1 q.2.1
  obtain ⟨-, h2, -⟩ := hW f hf hf0 φ hφ t ht' q.1 q.2.2
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  unfold transportedWeight
  have hp1 := hD.W_pos (φ 0 t (q.1, q.2.1))
  have hp2 := hD.W_pos (φ 0 t (q.1, q.2.2))
  have hq1 := hD.W_pos (q.1 - t • q.2.1, q.2.1)
  have hq2 := hD.W_pos (q.1 - t • q.2.2, q.2.2)
  have hm := mul_le_mul h1 h2 hp2.le (by positivity)
  have hn := norm_nonneg (q.2.1 - q.2.2)
  calc ‖q.2.1 - q.2.2‖ * W (φ 0 t (q.1, q.2.1)) * W (φ 0 t (q.1, q.2.2))
      = ‖q.2.1 - q.2.2‖ * (W (φ 0 t (q.1, q.2.1)) * W (φ 0 t (q.1, q.2.2))) := by ring
    _ ≤ ‖q.2.1 - q.2.2‖ * ((C * W (q.1 - t • q.2.1, q.2.1)) * (C * W (q.1 - t • q.2.2, q.2.2))) :=
        mul_le_mul_of_nonneg_left hm hn
    _ = C * C * (‖q.2.1 - q.2.2‖ * W (q.1 - t • q.2.1, q.2.1) * W (q.1 - t • q.2.2, q.2.2)) := by
        ring

/-- The integrand of `collisionRate` (the main term of `eq:visitlaw`) is integrable on
`[0,T] × ℝ⁹` (rev3 R3.6.1 with `f_t ≲ W_t`, Q39; B.6.1), so `collisionRate f I` for `I ⊆ [0,T]` is
not a Bochner junk value. -/
theorem collisionIntegrand_integrable :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T : ℝ, 0 < T → ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
      IsLongDatum W n fin → ∀ f : ℝ → Phase → ℝ, IsClassicalVPSolution ω f → f 0 = fin →
        Integrable (fun p : ℝ × (Pos × Pos × Pos) =>
          ‖p.2.2.1 - p.2.2.2‖ * f p.1 (p.2.1, p.2.2.1) * f p.1 (p.2.1, p.2.2.2))
          ((volume.restrict (Set.Icc (0 : ℝ) T)).prod volume) := by
  intro ω hω T hT W n fin hD f hf hf0
  have hω' : ω = 1 ∨ ω = -1 := by simpa using hω
  obtain ⟨φ, hφ⟩ := exists_vlasovCharacteristic hω' hf
  obtain ⟨C, α, hV⟩ := vp_bounds_long ω hω T hT W n fin hD
  have hVB := hV f hf hf0 φ hφ
  have hflux := flux_finite ω hω T hT W n fin hD f hf hf0 φ hφ
  have hcont : Continuous (fun p : ℝ × (Pos × Pos × Pos) =>
      ‖p.2.2.1 - p.2.2.2‖ * f p.1 (p.2.1, p.2.2.1) * f p.1 (p.2.1, p.2.2.2)) := by
    have hfc := hf.contDiff.continuous
    fun_prop
  refine ⟨hcont.aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  rw [lintegral_prod _ hcont.measurable.eNorm.aemeasurable]
  refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := C * C)) hflux)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun q => ?_
  have ht' : t ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h1 := hVB.f_le t ht' (q.1, q.2.1)
  have h2 := hVB.f_le t ht' (q.1, q.2.2)
  have f1 := hf.nonneg t (q.1, q.2.1)
  have f2 := hf.nonneg t (q.1, q.2.2)
  have hn := norm_nonneg (q.2.1 - q.2.2)
  have hC : 0 ≤ C := by
    have := hD.W_pos (φ 0 t (q.1, q.2.1))
    nlinarith
  rw [← ENNReal.ofReal_mul (by positivity), Real.eNorm_eq_ofReal (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  unfold transportedWeight
  have hm := mul_le_mul h1 h2 f2 (mul_nonneg hC (hD.W_pos _).le)
  calc ‖q.2.1 - q.2.2‖ * f t (q.1, q.2.1) * f t (q.1, q.2.2)
      = ‖q.2.1 - q.2.2‖ * (f t (q.1, q.2.1) * f t (q.1, q.2.2)) := by ring
    _ ≤ ‖q.2.1 - q.2.2‖ * ((C * W (φ 0 t (q.1, q.2.1))) * (C * W (φ 0 t (q.1, q.2.2)))) :=
        mul_le_mul_of_nonneg_left hm hn
    _ = C * C * (‖q.2.1 - q.2.2‖ * W (φ 0 t (q.1, q.2.1)) * W (φ 0 t (q.1, q.2.2))) := by ring

end CoulombCutoff
