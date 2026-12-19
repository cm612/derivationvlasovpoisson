module

public import CoulombCutoff.Long.S6Visits.Cylinders
public import CoulombCutoff.Long.S6Visits.Flux
public import CoulombCutoff.Long.S6Visits.FluxFree
public import CoulombCutoff.Long.S6Visits.RefBound
public import CoulombCutoff.Infra.Potential.LocalIntegrability
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Geometric helpers for the cylinder probabilities (rev3 §6.1, auxiliary)

Auxiliary file for `SumProbGeomAux.lean` (node B.6.4, rev3 L2089-2111):

* `cylSlow_lintegral_le`, `cylJ_sub_abs_le`: the slow part `∫ 1_{|u| < c_v} |u| G(x, v) G(x, v')`
  of the collision integrand is at most `K c_v⁴ |B₁| ∫ G` for a density `0 ≤ G ≤ K`
  (Tonelli; `|B(v, c_v)| = c_v³ |B₁|`), hence `|J^{c_v}_G - J^0_G| ≤ K c_v⁴ |B₁|` for a
  probability density (whether or not the Bochner integrals converge);
* `cylSlab_volume_le`: a slab `{x : |(x - a)_⊥| ≤ ρ, |(x - a)·u/|u| - c| ≤ b}` of a solid
  cylinder has volume `≤ 8 b ρ²` (a reflection `Q` taking `u/|u|` to `e₀` and a coordinate box,
  as in `cylSet_ball_volume_le`);
* `cylInvNorm_lintegral_le`: `∫ ⟨v'⟩^{-n}/|v - v'| dv' ≤ 2π + ∫ ⟨v'⟩^{-n}` uniformly in `v`
  (`∫_{B₁} |w|^{-1} = 2π`, `integral_rpow_norm_ball`).

* `cylEnds_row_withDensity_le`: the row bound of the ends test (Tonelli in `(x', v')`).
* the untrimmed cylinder in flat coordinates `p = (v, v', y, X)` with `x = X - s_* v`,
  `x' = x + y`, `s_* = cylFlatS p`: `cylPair_flat_eq` (change of variables),
  `cylFlat_lintegral_eq` (integration over the axis, `cylAxis_lintegral`), the transport bounds
  `refDensity_free_le`, `refDensity_transport_sub_le`, and their combination
  `cylFlat_sandwich`, `cylFlat_main`, `cylFlat_err`; the conversions
  `setIntegral_integral_eq_toReal`, `flux_setIntegral_eq_toReal`, `cylJ_setIntegral_eq_toReal`.

Proof status: everything is proved.

Main declarations: `cylSlow_lintegral_le`, `cylJ_sub_abs_le`, `cylSlab_volume_le`,
`cylEndsSection_volume_le`, `cylInvNorm_lintegral_le`, `cylEnds_row_withDensity_le`,
`cylFlatS`, `cylFlatSet`, `cylPair_flat_eq`, `cylFlat_lintegral_eq`, `cylFlat_sandwich`,
`cylFlat_main`, `cylFlat_err`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-! ### The slow velocities -/

/-- **The slow part of the collision integrand** (auxiliary; B.6.4): for a measurable density
`0 ≤ G ≤ K` and `c_v ≥ 0`,
`∫ 1_{|u| < c_v} |u| G(x, v) G(x, v') ≤ K c_v⁴ |B₁| ∫ G` (lower integrals). -/
theorem cylSlow_lintegral_le {G : Phase → ℝ} (hGm : Measurable G) (hG0 : ∀ z, 0 ≤ G z) {K : ℝ}
    (hGK : ∀ z, G z ≤ K) {cv : ℝ} (hcv : 0 ≤ cv) :
    ∫⁻ q : Pos × Pos × Pos, ENNReal.ofReal (if cv ≤ ‖q.2.1 - q.2.2‖ then 0 else
        ‖q.2.1 - q.2.2‖ * G (q.1, q.2.1) * G (q.1, q.2.2)) ≤
      ENNReal.ofReal (K * cv ^ 4 * (volume (Metric.ball (0 : Pos) 1)).toReal) *
        ∫⁻ z, ENNReal.ofReal (G z) := by
  set V : ℝ := (volume (Metric.ball (0 : Pos) 1)).toReal with hV
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  have hK : 0 ≤ K := (hG0 (0, 0)).trans (hGK (0, 0))
  set S : Set (Pos × Pos) := {p | ‖p.1 - p.2‖ < cv} with hS_def
  have hS : MeasurableSet S := measurableSet_lt (by fun_prop) measurable_const
  set c : ENNReal := ENNReal.ofReal (cv * K) with hc
  have hpt : ∀ q : Pos × Pos × Pos, ENNReal.ofReal (if cv ≤ ‖q.2.1 - q.2.2‖ then 0 else
      ‖q.2.1 - q.2.2‖ * G (q.1, q.2.1) * G (q.1, q.2.2)) ≤
      S.indicator (fun _ => c) (q.2.1, q.2.2) * ENNReal.ofReal (G (q.1, q.2.1)) := by
    intro q
    split_ifs with h
    · simp
    · have hq : (q.2.1, q.2.2) ∈ S := by
        simp only [hS_def, Set.mem_ofPred_eq]; exact lt_of_not_ge h
      rw [Set.indicator_of_mem hq, hc, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 := hG0 (q.1, q.2.1)
      have h2 := hG0 (q.1, q.2.2)
      have h3 := hGK (q.1, q.2.2)
      have hlt : ‖q.2.1 - q.2.2‖ ≤ cv := (lt_of_not_ge h).le
      calc ‖q.2.1 - q.2.2‖ * G (q.1, q.2.1) * G (q.1, q.2.2)
          ≤ cv * G (q.1, q.2.1) * K := by
            have := norm_nonneg (q.2.1 - q.2.2)
            exact mul_le_mul (mul_le_mul_of_nonneg_right hlt h1) h3 h2 (by positivity)
        _ = cv * K * G (q.1, q.2.1) := by ring
  have hGm' : Measurable fun z : Phase => ENNReal.ofReal (G z) := ENNReal.measurable_ofReal.comp hGm
  have hind : Measurable fun p : Pos × Pos => S.indicator (fun _ => c) p :=
    measurable_const.indicator hS
  have hsec : ∀ v : Pos, ∫⁻ v' : Pos, S.indicator (fun _ => c) (v, v') =
      c * ENNReal.ofReal (cv ^ 3 * V) := by
    intro v
    have he : (fun v' : Pos => S.indicator (fun _ => c) (v, v')) =
        (Metric.ball v cv).indicator (fun _ => c) := by
      ext v'
      have : (v, v') ∈ S ↔ v' ∈ Metric.ball v cv := by
        simp only [hS_def, Set.mem_ofPred_eq, Metric.mem_ball, dist_eq_norm, norm_sub_rev]
      by_cases hv : v' ∈ Metric.ball v cv
      · rw [Set.indicator_of_mem (this.2 hv), Set.indicator_of_mem hv]
      · rw [Set.indicator_of_notMem (fun h => hv (this.1 h)), Set.indicator_of_notMem hv]
    rw [he, lintegral_indicator_const Metric.isOpen_ball.measurableSet, visitRef_vol_ball v hcv]
  calc _ ≤ ∫⁻ q : Pos × Pos × Pos,
        S.indicator (fun _ => c) (q.2.1, q.2.2) * ENNReal.ofReal (G (q.1, q.2.1)) :=
        lintegral_mono hpt
    _ = ∫⁻ x : Pos, ∫⁻ v : Pos, ∫⁻ v' : Pos,
        S.indicator (fun _ => c) (v, v') * ENNReal.ofReal (G (x, v)) := by
        rw [Measure.volume_eq_prod, lintegral_prod _ (by fun_prop)]
        refine lintegral_congr fun x => ?_
        rw [Measure.volume_eq_prod, lintegral_prod _ (by fun_prop)]
    _ = ∫⁻ x : Pos, ∫⁻ v : Pos, c * ENNReal.ofReal (cv ^ 3 * V) * ENNReal.ofReal (G (x, v)) := by
        refine lintegral_congr fun x => lintegral_congr fun v => ?_
        rw [lintegral_mul_const (f := fun v' : Pos => S.indicator (fun _ => c) (v, v'))
          _ (hind.comp measurable_prodMk_left), hsec v]
    _ = c * ENNReal.ofReal (cv ^ 3 * V) * ∫⁻ z, ENNReal.ofReal (G z) := by
        rw [Measure.volume_eq_prod, lintegral_prod _ hGm'.aemeasurable, ← lintegral_const_mul _
          (by fun_prop)]
        refine lintegral_congr fun x => ?_
        rw [lintegral_const_mul _ (by fun_prop)]
    _ = _ := by
        rw [hc, ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        ring

/-- **`J^{c_v}` against `J^0` at a fixed time** (auxiliary; B.6.4): for a measurable
sub-probability density `0 ≤ G ≤ K` and `c_v ≥ 0`, `|J^{c_v}_g(t) - J^0_g(t)| ≤ K c_v⁴ |B₁|`.
The difference of the integrands is the integrable slow part, so either both Bochner integrals
converge or both vanish. -/
theorem cylJ_sub_abs_le {G : Phase → ℝ} (hGm : Measurable G)
    (hG0 : ∀ z, 0 ≤ G z) {K : ℝ} (hGK : ∀ z, G z ≤ K)
    (hmass : ∫⁻ z, ENNReal.ofReal (G z) ≤ 1) {cv : ℝ} (hcv : 0 ≤ cv) :
    |(∫ q : Pos × Pos × Pos, if cv ≤ ‖q.2.1 - q.2.2‖ then
        ‖q.2.1 - q.2.2‖ * G (q.1, q.2.1) * G (q.1, q.2.2) else 0) -
      ∫ q : Pos × Pos × Pos, if (0 : ℝ) ≤ ‖q.2.1 - q.2.2‖ then
        ‖q.2.1 - q.2.2‖ * G (q.1, q.2.1) * G (q.1, q.2.2) else 0| ≤
      K * cv ^ 4 * (volume (Metric.ball (0 : Pos) 1)).toReal := by
  set V : ℝ := (volume (Metric.ball (0 : Pos) 1)).toReal with hV
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  have hK : 0 ≤ K := (hG0 (0, 0)).trans (hGK (0, 0))
  set D : Pos × Pos × Pos → ℝ := fun q => if cv ≤ ‖q.2.1 - q.2.2‖ then 0 else
    ‖q.2.1 - q.2.2‖ * G (q.1, q.2.1) * G (q.1, q.2.2) with hD
  set F : ℝ → Pos × Pos × Pos → ℝ := fun c q => if c ≤ ‖q.2.1 - q.2.2‖ then
    ‖q.2.1 - q.2.2‖ * G (q.1, q.2.1) * G (q.1, q.2.2) else 0 with hF
  have hJ : ∀ c, (∫ q : Pos × Pos × Pos, if c ≤ ‖q.2.1 - q.2.2‖ then
      ‖q.2.1 - q.2.2‖ * G (q.1, q.2.1) * G (q.1, q.2.2) else 0) = ∫ q, F c q := fun c => rfl
  have hD0 : ∀ q, 0 ≤ D q := by
    intro q
    simp only [hD]
    split_ifs
    · exact le_rfl
    · have := hG0 (q.1, q.2.1)
      have := hG0 (q.1, q.2.2)
      positivity
  have hsum : ∀ q, F 0 q = F cv q + D q := by
    intro q
    simp only [hF, hD, norm_nonneg, ↓reduceIte]
    split_ifs <;> ring
  have hDm : Measurable D := by
    have hu : Measurable fun q : Pos × Pos × Pos => ‖q.2.1 - q.2.2‖ := by fun_prop
    exact Measurable.ite (measurableSet_le measurable_const hu) measurable_const (by fun_prop)
  have hlin := cylSlow_lintegral_le hGm hG0 hGK hcv
  have hlin' : ∫⁻ q, ENNReal.ofReal (D q) ≤ ENNReal.ofReal (K * cv ^ 4 * V) := by
    refine hlin.trans ?_
    calc ENNReal.ofReal (K * cv ^ 4 * V) * ∫⁻ z, ENNReal.ofReal (G z)
        ≤ ENNReal.ofReal (K * cv ^ 4 * V) * 1 := by gcongr
      _ = _ := mul_one _
  have hDi : Integrable D := by
    refine ⟨hDm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hD0)]
    exact hlin'.trans_lt ENNReal.ofReal_lt_top
  have hDint : ∫ q, D q ≤ K * cv ^ 4 * V := by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hD0)
      hDm.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hlin'
  rw [hJ, hJ]
  by_cases hI : Integrable (F cv)
  · have hI0 : Integrable (F 0) := by
      have := hI.add hDi
      refine this.congr (Filter.Eventually.of_forall fun q => ?_)
      simp only [Pi.add_apply]; rw [hsum q]
    have : ∫ q, F 0 q = (∫ q, F cv q) + ∫ q, D q :=
      (integral_congr_ae (Filter.Eventually.of_forall hsum)).trans (integral_add hI hDi)
    rw [this, show (∫ q, F cv q) - ((∫ q, F cv q) + ∫ q, D q) = -∫ q, D q by ring, abs_neg,
      abs_of_nonneg (integral_nonneg hD0)]
    exact hDint
  · have hI0 : ¬ Integrable (F 0) := by
      intro h0
      refine hI ((h0.sub hDi).congr (Filter.Eventually.of_forall fun q => ?_))
      simp only [Pi.sub_apply]; rw [hsum q]; ring
    rw [integral_undef hI, integral_undef hI0, sub_zero, abs_zero]
    positivity

/-! ### The ends of the cylinder -/

/-- **A slab of a solid cylinder** (auxiliary; B.6.4): for `u ≠ 0` and `r, b ≥ 0`, the set of `x`
with `|(a - x)_⊥| ≤ r` and `|s(x) - c| ≤ b`, `s(x) = -(a - x)·u/|u|²`, has volume `≤ 8 b |u| r²`
(the reflection `Q` taking `u/|u|` to `e₀` maps it into the box
`[c|u| - b|u|, c|u| + b|u|] × [-r, r]²`, as in `cylSet_ball_volume_le`). -/
theorem cylSlab_volume_le (a u : Pos) (hu : u ≠ 0) {r : ℝ} (hr : 0 ≤ r) (c : ℝ) {b : ℝ}
    (hb : 0 ≤ b) :
    volume {x : Pos | ‖(a - x) + (-inner ℝ (a - x) u / ‖u‖ ^ 2) • u‖ ≤ r ∧
      |-inner ℝ (a - x) u / ‖u‖ ^ 2 - c| ≤ b} ≤ ENNReal.ofReal (8 * (b * ‖u‖) * r ^ 2) := by
  have hun : 0 < ‖u‖ := norm_pos_iff.2 hu
  set e : Pos := ‖u‖⁻¹ • u with he_def
  have he : ‖e‖ = 1 := by
    rw [he_def, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hun.ne']
  set e0 : Pos := EuclideanSpace.single 0 1 with he0_def
  have he0 : ‖e0‖ = 1 := by simp [he0_def]
  set Q : Pos ≃ₗᵢ[ℝ] Pos := Submodule.reflection (ℝ ∙ (e - e0))ᗮ with hQ_def
  have hQe : Q e = e0 := Submodule.reflection_sub (he.trans he0.symm)
  have hQu : Q u = ‖u‖ • e0 := by
    have : u = ‖u‖ • e := by
      rw [he_def, smul_smul, mul_inv_cancel₀ hun.ne', one_smul]
    rw [this, Q.map_smul, hQe, norm_smul, norm_norm, he, mul_one]
  set Φ : Pos → Pos := fun x => Q (x - a) with hΦ_def
  have hΦ : MeasurePreserving Φ volume volume :=
    Q.measurePreserving.comp (measurePreserving_sub_right volume a)
  set m : ℝ := c * ‖u‖ with hm
  set lo : Fin 3 → ℝ := ![m - b * ‖u‖, -r, -r] with hlo
  set hi : Fin 3 → ℝ := ![m + b * ‖u‖, r, r] with hhi
  have hsub : {x : Pos | ‖(a - x) + (-inner ℝ (a - x) u / ‖u‖ ^ 2) • u‖ ≤ r ∧
      |-inner ℝ (a - x) u / ‖u‖ ^ 2 - c| ≤ b} ⊆ Φ ⁻¹' (WithLp.ofLp ⁻¹' Set.Icc lo hi) := by
    rintro x ⟨hx1, hx2⟩
    set s : ℝ := -inner ℝ (a - x) u / ‖u‖ ^ 2 with hs
    set w : Pos := (a - x) + s • u with hw
    have hQw : Q w = -Φ x + (s * ‖u‖) • e0 := by
      rw [hw, map_add, map_smul, hQu, smul_smul, hΦ_def]
      simp only
      rw [show a - x = -(x - a) by abel, map_neg]
    have hQwn : ‖Q w‖ ≤ r := by rw [Q.norm_map]; exact hx1
    have hcoord : ∀ i : Fin 3, i ≠ 0 → |Φ x i| ≤ r := by
      intro i hi0
      have h1 : ‖(Q w) i‖ ≤ ‖Q w‖ := PiLp.norm_apply_le _ i
      rw [hQw] at h1
      have h2 : (-Φ x + (s * ‖u‖) • e0) i = -(Φ x i) := by
        simp [he0_def, hi0]
      rw [h2, norm_neg, Real.norm_eq_abs] at h1
      rw [← hQw] at h1
      exact h1.trans hQwn
    have h0 : Φ x 0 = s * ‖u‖ := by
      have h1 : inner ℝ e0 (Φ x) = Φ x 0 := by
        simp [he0_def, EuclideanSpace.inner_single_left]
      have h2 : inner ℝ e0 (Φ x) = inner ℝ e (x - a) := by
        rw [← hQe]; exact Q.inner_map_map e (x - a)
      have h3 : inner ℝ e (x - a) = s * ‖u‖ := by
        rw [he_def, real_inner_smul_left, hs, show a - x = -(x - a) by abel, inner_neg_left,
          real_inner_comm]
        field_simp
      rw [← h1, h2, h3]
    have hx2' : |Φ x 0 - m| ≤ b * ‖u‖ := by
      rw [h0, hm, ← sub_mul, abs_mul, abs_of_pos hun]
      exact mul_le_mul_of_nonneg_right hx2 hun.le
    simp only [Set.mem_preimage, Set.mem_Icc]
    have h0' := abs_le.1 hx2'
    have h1 := abs_le.1 (hcoord 1 (by decide))
    have h2 := abs_le.1 (hcoord 2 (by decide))
    refine ⟨fun i => ?_, fun i => ?_⟩ <;> fin_cases i <;> simp [hlo, hhi] <;> linarith
  have hmeasB : MeasurableSet (WithLp.ofLp ⁻¹' Set.Icc lo hi : Set Pos) :=
    measurableSet_Icc.preimage (PiLp.volume_preserving_ofLp (Fin 3)).measurable
  calc _ ≤ volume (Φ ⁻¹' (WithLp.ofLp ⁻¹' Set.Icc lo hi)) := measure_mono hsub
    _ = volume (WithLp.ofLp ⁻¹' Set.Icc lo hi : Set Pos) :=
        hΦ.measure_preimage hmeasB.nullMeasurableSet
    _ = volume (Set.Icc lo hi) :=
        (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage
          measurableSet_Icc.nullMeasurableSet
    _ = ∏ i, ENNReal.ofReal (hi i - lo i) := Real.volume_Icc_pi
    _ = ENNReal.ofReal (8 * (b * ‖u‖) * r ^ 2) := by
        rw [Fin.prod_univ_three]
        simp only [hlo, hhi, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        have : 0 ≤ b * ‖u‖ := by positivity
        rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by nlinarith)]
        congr 1; ring

/-- **The `x'`-section of the ends of a cylinder** (auxiliary; B.6.4): for `z = (x, v)`, fixed
`v'`, `c_v > 0` and nonnegative parameters, the set of `x'` with `|u| ≥ c_v`, `|y + s_* u| ≤ ρ` and
`s_*` within `b(u)` of `0` or `l` has volume `≤ 16 ρ² C₂ (Hη + εη/|u|)` (two slabs of axial length
`2 b(u) |u|`, `cylSlab_volume_le`). -/
theorem cylEndsSection_volume_le (z : Phase) (v' : Pos) {cv C₂ H η ε ρ : ℝ} (l : ℝ) (hcv : 0 < cv)
    (hC₂ : 0 ≤ C₂) (hH : 0 ≤ H) (hη : 0 ≤ η) (hε : 0 ≤ ε) (hρ : 0 ≤ ρ) :
    volume {x' : Pos | cv ≤ ‖z.2 - v'‖ ∧ ‖(z.1 - x') + cylS z (x', v') • (z.2 - v')‖ ≤ ρ ∧
      (|cylS z (x', v')| ≤ cylB C₂ H η ε (z.2 - v') ∨
        |cylS z (x', v') - l| ≤ cylB C₂ H η ε (z.2 - v'))} ≤
      ENNReal.ofReal (16 * ρ ^ 2 * C₂ * (H * η + ε * η / ‖z.2 - v'‖)) := by
  by_cases hu : cv ≤ ‖z.2 - v'‖
  · set u : Pos := z.2 - v' with hu_def
    have hun : 0 < ‖u‖ := hcv.trans_le hu
    have hu0 : u ≠ 0 := norm_pos_iff.1 hun
    set b : ℝ := cylB C₂ H η ε u with hb_def
    have hb : 0 ≤ b := by rw [hb_def]; unfold cylB; positivity
    have hbu : b * ‖u‖ = C₂ * (H * η + ε * η / ‖u‖) := by
      rw [hb_def]; unfold cylB; field_simp
    have hS : ∀ x' : Pos, cylS z (x', v') = -inner ℝ (z.1 - x') u / ‖u‖ ^ 2 := fun x' => rfl
    have hsub : {x' : Pos | cv ≤ ‖u‖ ∧ ‖(z.1 - x') + cylS z (x', v') • u‖ ≤ ρ ∧
        (|cylS z (x', v')| ≤ b ∨ |cylS z (x', v') - l| ≤ b)} ⊆
        {x : Pos | ‖(z.1 - x) + (-inner ℝ (z.1 - x) u / ‖u‖ ^ 2) • u‖ ≤ ρ ∧
          |-inner ℝ (z.1 - x) u / ‖u‖ ^ 2 - 0| ≤ b} ∪
        {x : Pos | ‖(z.1 - x) + (-inner ℝ (z.1 - x) u / ‖u‖ ^ 2) • u‖ ≤ ρ ∧
          |-inner ℝ (z.1 - x) u / ‖u‖ ^ 2 - l| ≤ b} := by
      rintro x' ⟨-, h2, h3⟩
      rw [hS] at h2 h3
      rcases h3 with h3 | h3
      · exact Or.inl ⟨h2, by rw [sub_zero]; exact h3⟩
      · exact Or.inr ⟨h2, h3⟩
    calc _ ≤ _ := measure_mono hsub
      _ ≤ _ := measure_union_le _ _
      _ ≤ ENNReal.ofReal (8 * (b * ‖u‖) * ρ ^ 2) + ENNReal.ofReal (8 * (b * ‖u‖) * ρ ^ 2) :=
          add_le_add (cylSlab_volume_le z.1 u hu0 hρ 0 hb) (cylSlab_volume_le z.1 u hu0 hρ l hb)
      _ = ENNReal.ofReal (16 * ρ ^ 2 * C₂ * (H * η + ε * η / ‖u‖)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), hbu]
          congr 1; ring
  · have he : {x' : Pos | cv ≤ ‖z.2 - v'‖ ∧ ‖(z.1 - x') + cylS z (x', v') • (z.2 - v')‖ ≤ ρ ∧
        (|cylS z (x', v')| ≤ cylB C₂ H η ε (z.2 - v') ∨
          |cylS z (x', v') - l| ≤ cylB C₂ H η ε (z.2 - v'))} = ∅ :=
      Set.eq_empty_of_forall_notMem fun x' hx => hu hx.1
    rw [he, measure_empty]
    exact zero_le

/-- **`∫ ⟨v'⟩^{-n}/|v - v'| dv'` is bounded uniformly in `v`** (auxiliary; B.6.4; the paper's
"`∫ W_t(x', v')/|v - v'| dv'` is uniformly bounded"): `≤ 2π + ∫ ⟨w⟩^{-n} dw` for `n > 3`
(split at `|v - v'| = 1`; `∫_{B₁} |w|^{-1} dw = 2π`, `integral_rpow_norm_ball`). -/
theorem cylInvNorm_lintegral_le {n : ℝ} (hn : 3 < n) (v : Pos) :
    ∫⁻ v' : Pos, ENNReal.ofReal (angleBr v' ^ (-n) / ‖v - v'‖) ≤
      ENNReal.ofReal (2 * Real.pi + ∫ w : Pos, angleBr w ^ (-n)) := by
  set I₀ : ℝ := ∫ w : Pos, angleBr w ^ (-n) with hI₀
  have hInt := vpLong_integrable_angleBr_rpow_neg hn
  have ha0 : ∀ w : Pos, 0 ≤ angleBr w ^ (-n) := fun w => by unfold angleBr; positivity
  have hI0 : 0 ≤ I₀ := integral_nonneg ha0
  set F : Pos → ℝ := (Metric.ball (0 : Pos) 1).indicator (fun w => ‖w‖ ^ (-(1 : ℝ))) with hF
  have hF0 : ∀ w, 0 ≤ F w := by
    intro w; simp only [hF]
    exact Set.indicator_nonneg (fun w _ => Real.rpow_nonneg (norm_nonneg w) _) w
  have hpt : ∀ v', angleBr v' ^ (-n) / ‖v - v'‖ ≤ F (v - v') + angleBr v' ^ (-n) := by
    intro v'
    have ha1 : angleBr v' ^ (-n) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (one_le_angleBr _) (by linarith)
    by_cases h : ‖v - v'‖ < 1
    · have hF' : F (v - v') = ‖v - v'‖ ^ (-(1 : ℝ)) :=
        Set.indicator_of_mem (by simpa using h) _
      rw [hF', Real.rpow_neg_one]
      have : angleBr v' ^ (-n) / ‖v - v'‖ ≤ ‖v - v'‖⁻¹ := by
        rw [div_eq_mul_inv]; exact mul_le_of_le_one_left (inv_nonneg.2 (norm_nonneg _)) ha1
      linarith [ha0 v']
    · have hF' : F (v - v') = 0 := Set.indicator_of_notMem (by simpa using h) _
      rw [hF', zero_add]
      exact div_le_self (ha0 v') (not_lt.1 h)
  have hFm : Measurable F := (measurable_norm.pow_const _).indicator measurableSet_ball
  have hFi : Integrable F :=
    (integrable_indicator_iff measurableSet_ball).2
      (integrableOn_rpow_norm_ball (by norm_num) one_pos)
  have hFint : ∫ w, F w = 2 * Real.pi := by
    rw [hF, integral_indicator measurableSet_ball,
      integral_rpow_norm_ball (by norm_num) one_pos]
    norm_num
    ring
  have hFl : ∫⁻ v' : Pos, ENNReal.ofReal (F (v - v')) = ENNReal.ofReal (2 * Real.pi) := by
    have := lintegral_sub_left_eq_self (μ := (volume : Measure Pos))
      (fun w => ENNReal.ofReal (F w)) v
    rw [this, ← ofReal_integral_eq_lintegral_ofReal hFi (Filter.Eventually.of_forall hF0),
      hFint]
  have hal : ∫⁻ v' : Pos, ENNReal.ofReal (angleBr v' ^ (-n)) = ENNReal.ofReal I₀ :=
    (ofReal_integral_eq_lintegral_ofReal hInt (Filter.Eventually.of_forall ha0)).symm
  calc _ ≤ ∫⁻ v' : Pos, (ENNReal.ofReal (F (v - v')) + ENNReal.ofReal (angleBr v' ^ (-n))) :=
        lintegral_mono fun v' => (ENNReal.ofReal_le_ofReal (hpt v')).trans ENNReal.ofReal_add_le
    _ = ENNReal.ofReal (2 * Real.pi) + ENNReal.ofReal I₀ := by
        rw [lintegral_add_left (by fun_prop), hFl, hal]
    _ = _ := (ENNReal.ofReal_add (by positivity) hI0).symm

/-- **Row bound for the ends of a cylinder** (auxiliary; B.6.4; rev3 L2094-2097): for a density
`G ≤ K ⟨v'⟩^{-n}`, `n > 3`, `z = (x, v)`, `c_v > 0` and nonnegative parameters, the ends test at `z`
has `G`-mass `≤ 16 K (2π + ∫ ⟨w⟩^{-n}) ρ² C₂ (Hη + εη)` (Tonelli in `(x', v')`,
`cylEndsSection_volume_le`, `cylInvNorm_lintegral_le`). -/
theorem cylEnds_row_withDensity_le {G : Phase → ℝ} {K n : ℝ} (hn : 3 < n) (hK : 0 ≤ K)
    (hG : ∀ z', G z' ≤ K * angleBr z'.2 ^ (-n)) (z : Phase) {cv C₂ H η ε ρ : ℝ} (l : ℝ)
    (hcv : 0 < cv) (hC₂ : 0 ≤ C₂) (hH : 0 ≤ H) (hη : 0 ≤ η) (hε : 0 ≤ ε) (hρ : 0 ≤ ρ)
    (hS : MeasurableSet {z' : Phase | cv ≤ ‖z.2 - z'.2‖ ∧
      ‖(z.1 - z'.1) + cylS z z' • (z.2 - z'.2)‖ ≤ ρ ∧
      (|cylS z z'| ≤ cylB C₂ H η ε (z.2 - z'.2) ∨ |cylS z z' - l| ≤ cylB C₂ H η ε (z.2 - z'.2))}) :
    volume.withDensity (fun z' => ENNReal.ofReal (G z')) {z' : Phase | cv ≤ ‖z.2 - z'.2‖ ∧
      ‖(z.1 - z'.1) + cylS z z' • (z.2 - z'.2)‖ ≤ ρ ∧
      (|cylS z z'| ≤ cylB C₂ H η ε (z.2 - z'.2) ∨ |cylS z z' - l| ≤ cylB C₂ H η ε (z.2 - z'.2))} ≤
      ENNReal.ofReal (16 * K * (2 * Real.pi + ∫ w : Pos, angleBr w ^ (-n)) * ρ ^ 2 * C₂ *
        (H * η + ε * η)) := by
  set S : Set Phase := {z' : Phase | cv ≤ ‖z.2 - z'.2‖ ∧
      ‖(z.1 - z'.1) + cylS z z' • (z.2 - z'.2)‖ ≤ ρ ∧
      (|cylS z z'| ≤ cylB C₂ H η ε (z.2 - z'.2) ∨ |cylS z z' - l| ≤ cylB C₂ H η ε (z.2 - z'.2))}
    with hS_def
  set I₀ : ℝ := ∫ w : Pos, angleBr w ^ (-n) with hI₀
  have hInt := vpLong_integrable_angleBr_rpow_neg hn
  have ha0 : ∀ w : Pos, 0 ≤ angleBr w ^ (-n) := fun w => by unfold angleBr; positivity
  have hI0 : 0 ≤ I₀ := integral_nonneg ha0
  have hal : ∫⁻ v' : Pos, ENNReal.ofReal (angleBr v' ^ (-n)) = ENNReal.ofReal I₀ :=
    (ofReal_integral_eq_lintegral_ofReal hInt (Filter.Eventually.of_forall ha0)).symm
  have hinv := cylInvNorm_lintegral_le hn z.2
  have hA : Measurable angleBr := angleBr_continuous.measurable
  set h : Phase → ENNReal := fun z' => ENNReal.ofReal (K * angleBr z'.2 ^ (-n)) with hh
  have hm : Measurable h := by fun_prop
  have hP : 0 ≤ 2 * Real.pi + I₀ := by positivity
  rw [withDensity_apply _ hS]
  calc ∫⁻ z' in S, ENNReal.ofReal (G z') ≤ ∫⁻ z' in S, h z' :=
        lintegral_mono fun z' => ENNReal.ofReal_le_ofReal (hG z')
    _ = ∫⁻ z', S.indicator h z' := (lintegral_indicator hS _).symm
    _ = ∫⁻ v' : Pos, ∫⁻ x' : Pos, S.indicator h (x', v') := by
        rw [Measure.volume_eq_prod, lintegral_prod_symm _ (hm.indicator hS).aemeasurable]
    _ = ∫⁻ v' : Pos, ENNReal.ofReal (K * angleBr v' ^ (-n)) * volume {x' : Pos | (x', v') ∈ S} := by
        refine lintegral_congr fun v' => ?_
        have he : (fun x' : Pos => S.indicator h (x', v')) =
            {x' : Pos | (x', v') ∈ S}.indicator
              (fun _ => ENNReal.ofReal (K * angleBr v' ^ (-n))) := by
          ext x'
          by_cases hx : (x', v') ∈ S
          · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (show x' ∈ {x' : Pos | (x', v') ∈ S}
              from hx)]
          · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (show x' ∉ {x' : Pos |
              (x', v') ∈ S} from hx)]
        rw [he]
        exact lintegral_indicator_const (s := {x' : Pos | (x', v') ∈ S})
          (measurable_prodMk_right hS) _
    _ ≤ ∫⁻ v' : Pos, ENNReal.ofReal (K * angleBr v' ^ (-n)) *
          ENNReal.ofReal (16 * ρ ^ 2 * C₂ * (H * η + ε * η / ‖z.2 - v'‖)) := by
        refine lintegral_mono fun v' => ?_
        gcongr
        exact cylEndsSection_volume_le z v' l hcv hC₂ hH hη hε hρ
    _ = ∫⁻ v' : Pos, (ENNReal.ofReal (16 * K * ρ ^ 2 * C₂ * (H * η)) *
          ENNReal.ofReal (angleBr v' ^ (-n)) + ENNReal.ofReal (16 * K * ρ ^ 2 * C₂ * (ε * η)) *
          ENNReal.ofReal (angleBr v' ^ (-n) / ‖z.2 - v'‖)) := by
        refine lintegral_congr fun v' => ?_
        have h1 := ha0 v'
        have h2 : 0 ≤ angleBr v' ^ (-n) / ‖z.2 - v'‖ := by positivity
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
          (by positivity)]
        congr 1
        ring
    _ = ENNReal.ofReal (16 * K * ρ ^ 2 * C₂ * (H * η)) *
          (∫⁻ v' : Pos, ENNReal.ofReal (angleBr v' ^ (-n))) +
        ENNReal.ofReal (16 * K * ρ ^ 2 * C₂ * (ε * η)) *
          ∫⁻ v' : Pos, ENNReal.ofReal (angleBr v' ^ (-n) / ‖z.2 - v'‖) := by
        rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop),
          lintegral_const_mul _ (by fun_prop)]
    _ ≤ ENNReal.ofReal (16 * K * ρ ^ 2 * C₂ * (H * η)) * ENNReal.ofReal (2 * Real.pi + I₀) +
        ENNReal.ofReal (16 * K * ρ ^ 2 * C₂ * (ε * η)) * ENNReal.ofReal (2 * Real.pi + I₀) := by
        rw [hal]
        gcongr
        linarith [Real.pi_pos]
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring

/-! ### The untrimmed cylinder: flat coordinates, transport -/

/-- `s_*` in the flat coordinates `p = (v, v', y, X)`: `s_* = y·u/|u|²`, `u = v - v'`, i.e. `cylS`
at `z = (0, v)`, `z' = (y, v')` (auxiliary, B.6.4). -/
noncomputable def cylFlatS (p : Pos × Pos × Pos × Pos) : ℝ :=
  cylS (0, p.1) (p.2.2.1, p.2.1)

/-- The untrimmed cylinder test in the flat coordinates `p = (v, v', y, X)`, `y = x' - x`: the test
`cylCore c_v ρ l (x, v) (x + y, v')`, which depends neither on `x` nor on `X` (auxiliary,
B.6.4). -/
def cylFlatSet (cv ρ l : ℝ) : Set (Pos × Pos × Pos × Pos) :=
  {p | cv ≤ ‖p.1 - p.2.1‖ ∧ ‖((0 : Pos) - p.2.2.1) + cylFlatS p • (p.1 - p.2.1)‖ ≤ ρ ∧
    0 ≤ cylFlatS p ∧ cylFlatS p ≤ l}

theorem cylFlatS_measurable : Measurable cylFlatS := by
  unfold cylFlatS cylS
  fun_prop

theorem cylFlatSet_measurableSet (cv ρ l : ℝ) : MeasurableSet (cylFlatSet cv ρ l) := by
  have hs := cylFlatS_measurable
  have hu : Measurable (fun p : Pos × Pos × Pos × Pos => ‖p.1 - p.2.1‖) := by fun_prop
  have hA : MeasurableSet {p : Pos × Pos × Pos × Pos | cv ≤ ‖p.1 - p.2.1‖} :=
    measurableSet_le measurable_const hu
  have hB : MeasurableSet {p : Pos × Pos × Pos × Pos |
      ‖((0 : Pos) - p.2.2.1) + cylFlatS p • (p.1 - p.2.1)‖ ≤ ρ} :=
    measurableSet_le (by fun_prop) measurable_const
  exact hA.inter (hB.inter ((measurableSet_le measurable_const hs).inter
    (measurableSet_le hs measurable_const)))

/-- Shifting a set lower integral in time: `∫_0^l F(t + s) ds = ∫_t^{t+l} F` (auxiliary). -/
theorem setLIntegral_Icc_add (t l : ℝ) (F : ℝ → ENNReal) :
    ∫⁻ s in Set.Icc 0 l, F (t + s) = ∫⁻ τ in Set.Icc t (t + l), F τ := by
  rw [← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Icc,
    ← lintegral_add_left_eq_self (fun τ => (Set.Icc t (t + l)).indicator F τ) t]
  refine lintegral_congr fun s => ?_
  by_cases hs : s ∈ Set.Icc 0 l
  · have h : t + s ∈ Set.Icc t (t + l) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rw [Set.indicator_of_mem hs, Set.indicator_of_mem h]
  · have h : t + s ∉ Set.Icc t (t + l) := fun h => hs ⟨by linarith [h.1], by linarith [h.2]⟩
    rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem h]

/-- `(z, z') ↦ s_*(z, z')` is measurable (auxiliary, B.6.4). -/
theorem cylPair_cylS_measurable : Measurable fun p : Phase × Phase => cylS p.1 p.2 := by
  unfold cylS
  fun_prop

/-- Tonelli on phase space in the order `(v, x)`: `∫ f(z) dz = ∫∫ f(x, v) dx dv` (auxiliary). -/
theorem cylFlat_lintegral_phase_symm {f : Phase → ENNReal} (hf : Measurable f) :
    ∫⁻ z : Phase, f z = ∫⁻ v : Pos, ∫⁻ x : Pos, f (x, v) := by
  rw [Measure.volume_eq_prod Pos Pos]
  exact lintegral_prod_symm _ hf.aemeasurable

/-- **The pair probability of the untrimmed cylinder in flat coordinates** (rev3
L2091-2093; B.6.4): for a continuous density `G`, `μ = G dz`,
`(μ ⊗ μ){cylCore c_v ρ l} = ∫ 1_{cylFlatSet}(v, v', y) G(X - s_* v, v) G(X - s_* v + y, v')`
over `(v, v', y, X) ∈ ℝ¹²`.

Proof: `prod_withDensity` turns the left side into `∫ K` with
`K(z, z') = 1_{cylCore}(z, z') G(z) G(z')`, which Tonelli writes as `∫∫∫∫ K dx' dx dv' dv`. On the
right, at fixed `(v, v', y)` the translation `X = x + s_* v` (`lintegral_add_right_eq_self`) gives
`∫ K((x, v), (x + y, v')) dx`, since the test depends on `(x, x')` only through `y = x' - x`
(`x - (x + y) = 0 - y`); swapping `y` and `x` and translating `x' = x + y`
(`lintegral_add_left_eq_self`) gives the same iterated integral. -/
theorem cylPair_flat_eq {G : Phase → ℝ} (hG : Continuous G) (cv ρ l : ℝ) :
    ((volume.withDensity fun z => ENNReal.ofReal (G z)).prod
      (volume.withDensity fun z => ENNReal.ofReal (G z)))
      {p : Phase × Phase | cv ≤ ‖p.1.2 - p.2.2‖ ∧
        ‖(p.1.1 - p.2.1) + cylS p.1 p.2 • (p.1.2 - p.2.2)‖ ≤ ρ ∧ 0 ≤ cylS p.1 p.2 ∧
          cylS p.1 p.2 ≤ l} =
    ∫⁻ p : Pos × Pos × Pos × Pos, (cylFlatSet cv ρ l).indicator (fun p =>
      ENNReal.ofReal (G (p.2.2.2 - cylFlatS p • p.1, p.1)) *
        ENNReal.ofReal (G (p.2.2.2 - cylFlatS p • p.1 + p.2.2.1, p.2.1))) p := by
  set S : Set (Phase × Phase) := {p : Phase × Phase | cv ≤ ‖p.1.2 - p.2.2‖ ∧
        ‖(p.1.1 - p.2.1) + cylS p.1 p.2 • (p.1.2 - p.2.2)‖ ≤ ρ ∧ 0 ≤ cylS p.1 p.2 ∧
          cylS p.1 p.2 ≤ l} with hS
  have hc := cylPair_cylS_measurable
  have hSm : MeasurableSet S := by
    have hA : MeasurableSet {p : Phase × Phase | cv ≤ ‖p.1.2 - p.2.2‖} :=
      measurableSet_le measurable_const (by fun_prop)
    have hB : MeasurableSet {p : Phase × Phase |
        ‖(p.1.1 - p.2.1) + cylS p.1 p.2 • (p.1.2 - p.2.2)‖ ≤ ρ} :=
      measurableSet_le (by fun_prop) measurable_const
    exact hA.inter (hB.inter ((measurableSet_le measurable_const hc).inter
      (measurableSet_le hc measurable_const)))
  have hg : Measurable fun z : Phase => ENNReal.ofReal (G z) := hG.measurable.ennreal_ofReal
  set K : Phase × Phase → ENNReal :=
    S.indicator (fun q => ENNReal.ofReal (G q.1) * ENNReal.ofReal (G q.2)) with hK
  have hKm : Measurable K :=
    ((hg.comp measurable_fst).mul (hg.comp measurable_snd)).indicator hSm
  set H : Pos × Pos × Pos × Pos → ENNReal := (cylFlatSet cv ρ l).indicator (fun p =>
      ENNReal.ofReal (G (p.2.2.2 - cylFlatS p • p.1, p.1)) *
        ENNReal.ofReal (G (p.2.2.2 - cylFlatS p • p.1 + p.2.2.1, p.2.1))) with hH
  have hHm : Measurable H := by
    refine Measurable.indicator ?_ (cylFlatSet_measurableSet cv ρ l)
    have hs := cylFlatS_measurable
    exact (hg.comp (by fun_prop)).mul (hg.comp (by fun_prop))
  -- the left-hand side as an integral over `Phase × Phase`
  have hL : ((volume.withDensity fun z => ENNReal.ofReal (G z)).prod
      (volume.withDensity fun z => ENNReal.ofReal (G z))) S = ∫⁻ q : Phase × Phase, K q := by
    rw [prod_withDensity hg hg, withDensity_apply _ hSm, ← lintegral_indicator hSm,
      ← Measure.volume_eq_prod]
  -- iterated form of the left-hand side
  have hL2 : ∫⁻ q : Phase × Phase, K q =
      ∫⁻ v : Pos, ∫⁻ v' : Pos, ∫⁻ x : Pos, ∫⁻ x' : Pos, K ((x, v), (x', v')) := by
    have h1 : Measurable fun z : Phase => ∫⁻ z' : Phase, K (z, z') := hKm.lintegral_prod_right'
    rw [Measure.volume_eq_prod Phase Phase, lintegral_prod _ hKm.aemeasurable,
      cylFlat_lintegral_phase_symm h1]
    refine lintegral_congr fun v => ?_
    have h2 : ∀ x : Pos, ∫⁻ z' : Phase, K ((x, v), z') =
        ∫⁻ v' : Pos, ∫⁻ x' : Pos, K ((x, v), (x', v')) := fun x =>
      cylFlat_lintegral_phase_symm (f := fun z' : Phase => K ((x, v), z')) (hKm.comp (by fun_prop))
    simp_rw [h2]
    have h3 : Measurable (Function.uncurry fun (x v' : Pos) =>
        ∫⁻ x' : Pos, K ((x, v), (x', v'))) := by
      have : Measurable fun q : (Pos × Pos) × Pos => K ((q.1.1, v), (q.2, q.1.2)) :=
        hKm.comp (by fun_prop)
      exact this.lintegral_prod_right'
    exact lintegral_lintegral_swap h3.aemeasurable
  -- iterated form of the right-hand side
  have hR : ∫⁻ p : Pos × Pos × Pos × Pos, H p =
      ∫⁻ v : Pos, ∫⁻ v' : Pos, ∫⁻ y : Pos, ∫⁻ X : Pos, H (v, v', y, X) := by
    rw [Measure.volume_eq_prod Pos (Pos × Pos × Pos), lintegral_prod _ hHm.aemeasurable]
    refine lintegral_congr fun v => ?_
    rw [Measure.volume_eq_prod Pos (Pos × Pos),
      lintegral_prod (fun r : Pos × Pos × Pos => H (v, r))
        (hHm.comp (by fun_prop : Measurable fun r : Pos × Pos × Pos =>
          ((v, r) : Pos × Pos × Pos × Pos))).aemeasurable]
    refine lintegral_congr fun v' => ?_
    rw [Measure.volume_eq_prod Pos Pos,
      lintegral_prod (fun r : Pos × Pos => H (v, v', r))
        (hHm.comp (by fun_prop : Measurable fun r : Pos × Pos =>
          ((v, v', r) : Pos × Pos × Pos × Pos))).aemeasurable]
  -- the pointwise identity behind the change of variables `X = x + s_* v`
  have hpt : ∀ v v' y x : Pos,
      H (v, v', y, x + cylFlatS (v, v', y, 0) • v) = K ((x, v), (x + y, v')) := by
    intro v v' y x
    have hs : ∀ X : Pos, cylFlatS (v, v', y, X) = cylS (x, v) (x + y, v') := by
      intro X
      simp only [cylFlatS, cylS]
      rw [show (0 : Pos) - y = x - (x + y) by abel]
    have hmem : ((v, v', y, x + cylFlatS (v, v', y, 0) • v) : Pos × Pos × Pos × Pos) ∈
        cylFlatSet cv ρ l ↔ (((x, v), (x + y, v')) : Phase × Phase) ∈ S := by
      simp only [cylFlatSet, hS, Set.mem_ofPred_eq, hs]
      rw [show (0 : Pos) - y = x - (x + y) by abel]
    simp only [hH, hK]
    by_cases h : (((x, v), (x + y, v')) : Phase × Phase) ∈ S
    · rw [Set.indicator_of_mem (hmem.2 h), Set.indicator_of_mem h]
      simp only [hs, add_sub_cancel_right]
    · rw [Set.indicator_of_notMem (fun h' => h (hmem.1 h')), Set.indicator_of_notMem h]
  have hX : ∀ v v' y : Pos, ∫⁻ X : Pos, H (v, v', y, X) = ∫⁻ x : Pos, K ((x, v), (x + y, v')) := by
    intro v v' y
    rw [← lintegral_add_right_eq_self (fun X => H (v, v', y, X)) (cylFlatS (v, v', y, 0) • v)]
    exact lintegral_congr fun x => hpt v v' y x
  rw [hL, hL2, hR]
  refine lintegral_congr fun v => lintegral_congr fun v' => ?_
  simp_rw [hX]
  have h4 : Measurable (Function.uncurry fun (y x : Pos) => K ((x, v), (x + y, v'))) :=
    hKm.comp (by fun_prop)
  rw [lintegral_lintegral_swap h4.aemeasurable]
  refine lintegral_congr fun x => ?_
  exact (lintegral_add_left_eq_self (fun x' => K ((x, v), (x', v'))) x).symm

/-- The coordinate split `ℝ³ → ℝ × ℝ²`, `w ↦ (w₀, (w₁, w₂))` (auxiliary, B.6.4). -/
noncomputable def cylAxisSplit (w : Pos) : ℝ × EuclideanSpace ℝ (Fin 2) :=
  (w 0, WithLp.toLp 2 (fun j : Fin 2 => w (Fin.succ j)))

/-- `cylAxisSplit` is measure preserving (`PiLp.volume_preserving_ofLp`,
`volume_preserving_piFinSuccAbove`, `PiLp.volume_preserving_toLp`; auxiliary). -/
theorem cylAxisSplit_measurePreserving : MeasurePreserving cylAxisSplit volume volume := by
  have h1 := PiLp.volume_preserving_ofLp (Fin 3)
  have h2 := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have h3 := (MeasurePreserving.id (volume : Measure ℝ)).prod
    (PiLp.volume_preserving_toLp (Fin 2))
  have := h3.comp (h2.comp h1)
  convert this using 1
  funext w
  simp [cylAxisSplit, MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv]
  rfl

/-- The transverse part of `w` has the norm of `(w₁, w₂)` (auxiliary). -/
theorem cylAxisSplit_norm_snd (w : Pos) :
    ‖(cylAxisSplit w).2‖ = ‖-w + (w 0) • (EuclideanSpace.single 0 1 : Pos)‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  simp [cylAxisSplit, Fin.sum_univ_three, Fin.sum_univ_two]

/-- Scaling on the line: `∫ Ψ(x/a) dx = a ∫ Ψ` for `a > 0` (`Real.map_volume_mul_left`;
auxiliary). -/
theorem cylAxis_lintegral_comp_inv_mul {Ψ : ℝ → ENNReal} (hΨ : Measurable Ψ) {a : ℝ}
    (ha : 0 < a) : ∫⁻ x, Ψ (a⁻¹ * x) = ENNReal.ofReal a * ∫⁻ s, Ψ s := by
  have hne : a⁻¹ ≠ 0 := inv_ne_zero ha.ne'
  rw [← lintegral_map hΨ (measurable_const_mul a⁻¹), Real.map_volume_mul_left hne,
    lintegral_smul_measure, inv_inv, abs_of_pos ha, smul_eq_mul]

/-- **Integration across a solid cylinder** (rev3 L2091-2093; B.6.4): for `u ≠ 0`,
`ρ ≥ 0` and measurable `Ψ : ℝ → [0, ∞]`, with `s(y) = y·u/|u|²`,
`∫ 1_{|-y + s(y) u| ≤ ρ} Ψ(s(y)) dy = π ρ² |u| ∫ Ψ(s) ds`.

Proof: the reflection `Q` with `Q e₀ = u/|u|` (as in `cylSlab_volume_le`) is measure preserving;
`s(Q w) = w₀/|u|` and `|-Q w + s(Q w) u| = |(w₁, w₂)|`. In the coordinates
`(w₀, (w₁, w₂)) ∈ ℝ × ℝ²` (`cylAxisSplit_measurePreserving`) Tonelli (`lintegral_prod_mul`) gives
`∫ Ψ(w₀/|u|) dw₀ · |B̄_ρ| = |u| ∫ Ψ · π ρ²` (`cylAxis_lintegral_comp_inv_mul`,
`EuclideanSpace.volume_closedBall_fin_two`). -/
theorem cylAxis_lintegral (u : Pos) (hu : u ≠ 0) {ρ : ℝ} (hρ : 0 ≤ ρ) {Ψ : ℝ → ENNReal}
    (hΨ : Measurable Ψ) :
    ∫⁻ y : Pos, {y : Pos | ‖-y + (inner ℝ y u / ‖u‖ ^ 2) • u‖ ≤ ρ}.indicator
      (fun y => Ψ (inner ℝ y u / ‖u‖ ^ 2)) y =
    ENNReal.ofReal (Real.pi * ρ ^ 2 * ‖u‖) * ∫⁻ s, Ψ s := by
  have hun : 0 < ‖u‖ := norm_pos_iff.2 hu
  set e : Pos := ‖u‖⁻¹ • u with he_def
  have he : ‖e‖ = 1 := by
    rw [he_def, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hun.ne']
  have hue : u = ‖u‖ • e := by
    rw [he_def, smul_smul, mul_inv_cancel₀ hun.ne', one_smul]
  set e0 : Pos := EuclideanSpace.single 0 1 with he0_def
  have he0 : ‖e0‖ = 1 := by simp [he0_def]
  set Q : Pos ≃ₗᵢ[ℝ] Pos := Submodule.reflection (ℝ ∙ (e - e0))ᗮ with hQ_def
  have hQe : Q e = e0 := Submodule.reflection_sub (he.trans he0.symm)
  have hQe0 : Q e0 = e := by rw [← hQe]; exact Submodule.reflection_reflection _ _
  set A : Set Pos := {y : Pos | ‖-y + (inner ℝ y u / ‖u‖ ^ 2) • u‖ ≤ ρ} with hA
  have hAm : MeasurableSet A := measurableSet_le (by fun_prop) measurable_const
  have hFm : Measurable (A.indicator (fun y => Ψ (inner ℝ y u / ‖u‖ ^ 2))) :=
    (hΨ.comp (by fun_prop)).indicator hAm
  set B : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 ρ with hB
  have hBm : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  set h : ℝ × EuclideanSpace ℝ (Fin 2) → ENNReal :=
    fun p => Ψ (‖u‖⁻¹ * p.1) * B.indicator (fun _ => 1) p.2 with hh
  have hhm : Measurable h :=
    (hΨ.comp (measurable_const_mul _ |>.comp measurable_fst)).mul
      ((measurable_const.indicator hBm).comp measurable_snd)
  have hinner : ∀ w : Pos, inner ℝ (Q w) u / ‖u‖ ^ 2 = ‖u‖⁻¹ * w 0 := by
    intro w
    have h0 : inner ℝ (Q w) e = w 0 := by
      rw [← hQe0, Q.inner_map_map, he0_def, EuclideanSpace.inner_single_right]
      simp
    have h1 : inner ℝ (Q w) u = ‖u‖ * w 0 := by
      calc inner ℝ (Q w) u = inner ℝ (Q w) (‖u‖ • e) := by rw [← hue]
        _ = ‖u‖ * inner ℝ (Q w) e := real_inner_smul_right _ _ _
        _ = _ := by rw [h0]
    rw [h1]; field_simp
  have hperp : ∀ w : Pos, ‖-(Q w) + (inner ℝ (Q w) u / ‖u‖ ^ 2) • u‖ = ‖(cylAxisSplit w).2‖ := by
    intro w
    rw [hinner, cylAxisSplit_norm_snd]
    have h2 : (‖u‖⁻¹ * w 0) • u = (w 0) • e := by
      calc (‖u‖⁻¹ * w 0) • u = (‖u‖⁻¹ * w 0) • (‖u‖ • e) := by rw [← hue]
        _ = (w 0) • e := by
          rw [smul_smul]; congr 1; field_simp
    have : -(Q w) + (‖u‖⁻¹ * w 0) • u = Q (-w + (w 0) • e0) := by
      rw [h2, map_add, map_neg, map_smul, hQe0]
    rw [this, Q.norm_map]
  have hpt : ∀ w : Pos,
      A.indicator (fun y => Ψ (inner ℝ y u / ‖u‖ ^ 2)) (Q w) = h (cylAxisSplit w) := by
    intro w
    simp only [hh]
    by_cases hw : ‖(cylAxisSplit w).2‖ ≤ ρ
    · have h1 : Q w ∈ A := by
        show ‖-(Q w) + (inner ℝ (Q w) u / ‖u‖ ^ 2) • u‖ ≤ ρ
        rw [hperp]; exact hw
      have h2 : (cylAxisSplit w).2 ∈ B := by
        rw [hB, Metric.mem_closedBall, dist_zero_right]; exact hw
      rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2, hinner, mul_one]
      rfl
    · have h1 : Q w ∉ A := by
        show ¬ ‖-(Q w) + (inner ℝ (Q w) u / ‖u‖ ^ 2) • u‖ ≤ ρ
        rw [hperp]; exact hw
      have h2 : (cylAxisSplit w).2 ∉ B := by
        rw [hB, Metric.mem_closedBall, dist_zero_right]; exact hw
      rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, mul_zero]
  have hf1 : Measurable fun a : ℝ => Ψ (‖u‖⁻¹ * a) := hΨ.comp (measurable_const_mul _)
  have hf2 : Measurable (B.indicator fun _ => (1 : ENNReal)) := measurable_const.indicator hBm
  rw [← Q.measurePreserving.lintegral_comp hFm, lintegral_congr hpt,
    cylAxisSplit_measurePreserving.lintegral_comp hhm, Measure.volume_eq_prod, hh]
  dsimp only
  rw [lintegral_prod_mul (f := fun a : ℝ => Ψ (‖u‖⁻¹ * a)) (g := B.indicator fun _ => 1)
      hf1.aemeasurable hf2.aemeasurable,
    cylAxis_lintegral_comp_inv_mul hΨ hun, lintegral_indicator_const hBm, one_mul, hB,
    EuclideanSpace.volume_closedBall_fin_two, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hρ]
  ring

/-- **One section of the flat cylinder integral** (auxiliary; B.6.4): at fixed `(v, v')`,
`∫ 1_{cylFlatSet} Φ(s_*, (X, v, v')) d(y, X)
= π ρ² 1_{|u| ≥ c_v} |u| ∫_0^l ∫ Φ(s, (X, v, v')) dX ds`
(`cylAxis_lintegral` with `Ψ = 1_{[0, l]} ∫ Φ(·, (X, v, v')) dX`; `s_* = y·u/|u|²`). -/
theorem cylFlat_section_eq {cv ρ : ℝ} (l : ℝ) (hcv : 0 < cv) (hρ : 0 ≤ ρ)
    {Φ : ℝ → Pos × Pos × Pos → ENNReal} (hΦ : Measurable (Function.uncurry Φ)) (v v' : Pos) :
    ∫⁻ r : Pos × Pos, (cylFlatSet cv ρ l).indicator
      (fun p => Φ (cylFlatS p) (p.2.2.2, p.1, p.2.1)) (v, v', r) =
    ENNReal.ofReal (Real.pi * ρ ^ 2) * (if cv ≤ ‖v - v'‖ then ENNReal.ofReal ‖v - v'‖ *
      ∫⁻ s in Set.Icc 0 l, ∫⁻ X : Pos, Φ s (X, v, v') else 0) := by
  have hΦ' : Measurable fun x : ℝ × (Pos × Pos × Pos) => Φ x.1 x.2 := hΦ
  have hF : Measurable (fun p : Pos × Pos × Pos × Pos =>
      (cylFlatSet cv ρ l).indicator (fun p => Φ (cylFlatS p) (p.2.2.2, p.1, p.2.1)) p) := by
    refine Measurable.indicator ?_ (cylFlatSet_measurableSet cv ρ l)
    have hp : Measurable fun p : Pos × Pos × Pos × Pos => (cylFlatS p, (p.2.2.2, p.1, p.2.1)) :=
      cylFlatS_measurable.prodMk (by fun_prop)
    exact hΦ'.comp hp
  have hr : Measurable fun r : Pos × Pos => ((v, v', r) : Pos × Pos × Pos × Pos) := by fun_prop
  rw [Measure.volume_eq_prod Pos Pos, lintegral_prod (fun r : Pos × Pos =>
    (cylFlatSet cv ρ l).indicator (fun p => Φ (cylFlatS p) (p.2.2.2, p.1, p.2.1)) (v, v', r))
    (hF.comp hr).aemeasurable]
  by_cases hc : cv ≤ ‖v - v'‖
  swap
  · have h0 : ∀ y X : Pos, (cylFlatSet cv ρ l).indicator
        (fun p => Φ (cylFlatS p) (p.2.2.2, p.1, p.2.1)) (v, v', y, X) = 0 := by
      intro y X
      refine Set.indicator_of_notMem ?_ _
      intro h
      exact hc h.1
    simp only [h0, lintegral_zero, ite_eq_right hc, mul_zero]
  have hu : v - v' ≠ 0 := fun h => by rw [h, norm_zero] at hc; linarith
  have hΨm : Measurable fun s : ℝ => ∫⁻ X : Pos, Φ s (X, v, v') := by
    have hm : Measurable fun x : ℝ × Pos => Φ x.1 (x.2, v, v') :=
      hΦ'.comp (by fun_prop : Measurable fun x : ℝ × Pos => (x.1, (x.2, v, v')))
    exact hm.lintegral_prod_right'
  have key : ∀ y : Pos, ∫⁻ X : Pos, (cylFlatSet cv ρ l).indicator
      (fun p => Φ (cylFlatS p) (p.2.2.2, p.1, p.2.1)) (v, v', y, X) =
      {y : Pos | ‖-y + (inner ℝ y (v - v') / ‖v - v'‖ ^ 2) • (v - v')‖ ≤ ρ}.indicator
        (fun y => (Set.Icc 0 l).indicator (fun s => ∫⁻ X : Pos, Φ s (X, v, v'))
          (inner ℝ y (v - v') / ‖v - v'‖ ^ 2)) y := by
    intro y
    have hs : ∀ X : Pos, cylFlatS (v, v', y, X) = inner ℝ y (v - v') / ‖v - v'‖ ^ 2 := by
      intro X
      simp only [cylFlatS, cylS, zero_sub, inner_neg_left, neg_neg]
    have hy : (0 : Pos) - y = -y := zero_sub y
    have hmem : ∀ X : Pos, ((v, v', y, X) : Pos × Pos × Pos × Pos) ∈ cylFlatSet cv ρ l ↔
        (‖-y + (inner ℝ y (v - v') / ‖v - v'‖ ^ 2) • (v - v')‖ ≤ ρ ∧
          inner ℝ y (v - v') / ‖v - v'‖ ^ 2 ∈ Set.Icc 0 l) := by
      intro X
      show (cv ≤ ‖v - v'‖ ∧ ‖((0 : Pos) - y) + cylFlatS (v, v', y, X) • (v - v')‖ ≤ ρ ∧
        0 ≤ cylFlatS (v, v', y, X) ∧ cylFlatS (v, v', y, X) ≤ l) ↔ _
      rw [hs X, hy]
      exact ⟨fun h => ⟨h.2.1, h.2.2.1, h.2.2.2⟩, fun h => ⟨hc, h.1, h.2.1, h.2.2⟩⟩
    by_cases hh : ‖-y + (inner ℝ y (v - v') / ‖v - v'‖ ^ 2) • (v - v')‖ ≤ ρ ∧
        inner ℝ y (v - v') / ‖v - v'‖ ^ 2 ∈ Set.Icc 0 l
    · rw [Set.indicator_of_mem (show y ∈ {y : Pos |
          ‖-y + (inner ℝ y (v - v') / ‖v - v'‖ ^ 2) • (v - v')‖ ≤ ρ} from hh.1),
        Set.indicator_of_mem hh.2]
      refine lintegral_congr fun X => ?_
      rw [Set.indicator_of_mem ((hmem X).2 hh), hs X]
    · have h0 : ∀ X : Pos, (cylFlatSet cv ρ l).indicator
          (fun p => Φ (cylFlatS p) (p.2.2.2, p.1, p.2.1)) (v, v', y, X) = 0 :=
        fun X => Set.indicator_of_notMem (fun h => hh ((hmem X).1 h)) _
      simp only [h0, lintegral_zero]
      by_cases h1 : ‖-y + (inner ℝ y (v - v') / ‖v - v'‖ ^ 2) • (v - v')‖ ≤ ρ
      · rw [Set.indicator_of_mem (show y ∈ {y : Pos |
          ‖-y + (inner ℝ y (v - v') / ‖v - v'‖ ^ 2) • (v - v')‖ ≤ ρ} from h1),
          Set.indicator_of_notMem (fun h2 => hh ⟨h1, h2⟩)]
      · rw [Set.indicator_of_notMem (show y ∉ {y : Pos |
          ‖-y + (inner ℝ y (v - v') / ‖v - v'‖ ^ 2) • (v - v')‖ ≤ ρ} from h1)]
  rw [lintegral_congr key, cylAxis_lintegral (v - v') hu hρ
    (Ψ := (Set.Icc 0 l).indicator (fun s => ∫⁻ X : Pos, Φ s (X, v, v')))
    (hΨm.indicator measurableSet_Icc), lintegral_indicator measurableSet_Icc, ite_eq_left hc,
    ENNReal.ofReal_mul (by positivity), mul_assoc]

/-- **Reordering the right-hand side of `cylFlat_lintegral_eq`** (auxiliary; B.6.4):
`∫_0^l ∫ 1_{|u| ≥ c_v} |u| Φ(s, q) dq ds
= ∫∫ 1_{|u| ≥ c_v} |u| ∫_0^l ∫ Φ(s, (X, v, v')) dX ds dv' dv`
(Tonelli, `lintegral_lintegral_swap`, `lintegral_prod`). -/
theorem cylFlat_rhs_eq {cv : ℝ} (l : ℝ) {Φ : ℝ → Pos × Pos × Pos → ENNReal}
    (hΦ : Measurable (Function.uncurry Φ)) :
    ∫⁻ s in Set.Icc 0 l, ∫⁻ q : Pos × Pos × Pos,
      {q : Pos × Pos × Pos | cv ≤ ‖q.2.1 - q.2.2‖}.indicator
        (fun q => ENNReal.ofReal ‖q.2.1 - q.2.2‖ * Φ s q) q =
    ∫⁻ v : Pos, ∫⁻ v' : Pos, (if cv ≤ ‖v - v'‖ then ENNReal.ofReal ‖v - v'‖ *
      ∫⁻ s in Set.Icc 0 l, ∫⁻ X : Pos, Φ s (X, v, v') else 0) := by
  have hΦ' : Measurable fun x : ℝ × (Pos × Pos × Pos) => Φ x.1 x.2 := hΦ
  have hS : MeasurableSet {x : ℝ × (Pos × Pos × Pos) | cv ≤ ‖x.2.2.1 - x.2.2.2‖} :=
    measurableSet_le measurable_const (by fun_prop)
  have hF : Measurable (Function.uncurry fun (s : ℝ) (q : Pos × Pos × Pos) =>
      {q : Pos × Pos × Pos | cv ≤ ‖q.2.1 - q.2.2‖}.indicator
        (fun q => ENNReal.ofReal ‖q.2.1 - q.2.2‖ * Φ s q) q) := by
    have e : (Function.uncurry fun (s : ℝ) (q : Pos × Pos × Pos) =>
        {q : Pos × Pos × Pos | cv ≤ ‖q.2.1 - q.2.2‖}.indicator
          (fun q => ENNReal.ofReal ‖q.2.1 - q.2.2‖ * Φ s q) q) =
        {x : ℝ × (Pos × Pos × Pos) | cv ≤ ‖x.2.2.1 - x.2.2.2‖}.indicator
          (fun x => ENNReal.ofReal ‖x.2.2.1 - x.2.2.2‖ * Φ x.1 x.2) := by
      funext x
      simp only [Function.uncurry, Set.indicator_apply, Set.mem_ofPred_eq]
    rw [e]
    have hn : Measurable fun x : ℝ × (Pos × Pos × Pos) =>
        ENNReal.ofReal ‖x.2.2.1 - x.2.2.2‖ := by fun_prop
    exact (hn.mul hΦ').indicator hS
  rw [lintegral_lintegral_swap hF.aemeasurable]
  have hI : ∀ q : Pos × Pos × Pos, ∫⁻ s in Set.Icc 0 l,
      {q : Pos × Pos × Pos | cv ≤ ‖q.2.1 - q.2.2‖}.indicator
        (fun q => ENNReal.ofReal ‖q.2.1 - q.2.2‖ * Φ s q) q =
      if cv ≤ ‖q.2.1 - q.2.2‖ then ENNReal.ofReal ‖q.2.1 - q.2.2‖ *
        ∫⁻ s in Set.Icc 0 l, Φ s q else 0 := by
    intro q
    by_cases hq : cv ≤ ‖q.2.1 - q.2.2‖
    · rw [ite_eq_left hq, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun s => ?_
      rw [Set.indicator_of_mem (show q ∈ {q : Pos × Pos × Pos | cv ≤ ‖q.2.1 - q.2.2‖} from hq)]
    · rw [ite_eq_right hq]
      have h0 : ∀ s : ℝ, {q : Pos × Pos × Pos | cv ≤ ‖q.2.1 - q.2.2‖}.indicator
          (fun q => ENNReal.ofReal ‖q.2.1 - q.2.2‖ * Φ s q) q = 0 := fun s =>
        Set.indicator_of_notMem (show q ∉ {q : Pos × Pos × Pos | cv ≤ ‖q.2.1 - q.2.2‖} from hq) _
      simp only [h0, lintegral_zero]
  rw [lintegral_congr hI]
  have hL : Measurable fun q : Pos × Pos × Pos => ∫⁻ s in Set.Icc 0 l, Φ s q :=
    hΦ'.lintegral_prod_left'
  have hG : Measurable fun q : Pos × Pos × Pos => if cv ≤ ‖q.2.1 - q.2.2‖ then
      ENNReal.ofReal ‖q.2.1 - q.2.2‖ * ∫⁻ s in Set.Icc 0 l, Φ s q else 0 := by
    have hn : Measurable fun q : Pos × Pos × Pos => ‖q.2.1 - q.2.2‖ := by fun_prop
    exact Measurable.ite (measurableSet_le measurable_const hn)
      (hn.ennreal_ofReal.mul hL) measurable_const
  have hswap := lintegral_lintegral_swap (μ := (volume : Measure Pos))
    (ν := (volume : Measure (Pos × Pos))) (f := fun (X : Pos) (vv : Pos × Pos) =>
      if cv ≤ ‖vv.1 - vv.2‖ then ENNReal.ofReal ‖vv.1 - vv.2‖ *
        ∫⁻ s in Set.Icc 0 l, Φ s (X, vv) else 0) hG.aemeasurable
  rw [Measure.volume_eq_prod Pos (Pos × Pos), lintegral_prod _ hG.aemeasurable]
  dsimp only
  rw [hswap, Measure.volume_eq_prod Pos Pos,
    lintegral_prod _ (hG.lintegral_prod_left' (μ := volume)).aemeasurable]
  dsimp only
  refine lintegral_congr fun v => lintegral_congr fun v' => ?_
  by_cases hc : cv ≤ ‖v - v'‖
  · simp only [ite_eq_left hc]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    have hm : Measurable (Function.uncurry fun (X : Pos) (s : ℝ) => Φ s (X, v, v')) :=
      hΦ'.comp (by fun_prop : Measurable fun x : Pos × ℝ => (x.2, (x.1, v, v')))
    exact lintegral_lintegral_swap hm.aemeasurable
  · simp only [ite_eq_right hc, lintegral_zero]

/-- **Integration over the untrimmed cylinder in flat coordinates** (rev3 L2091-2093; B.6.4):
for `c_v > 0`, `ρ ≥ 0` and a measurable `Φ(s, q)`, `q = (X, v, v')`:
`∫ 1_{cylFlatSet} Φ(s_*, (X, v, v')) d(v, v', y, X) = π ρ² ∫_0^l ∫ 1_{|u| ≥ c_v} |u| Φ(s, q) dq ds`.

Proof: Tonelli in `(v, v')` (`lintegral_prod`), then `cylFlat_section_eq` at fixed `(v, v')` and
`cylFlat_rhs_eq` for the right-hand side. -/
theorem cylFlat_lintegral_eq {cv ρ : ℝ} (l : ℝ) (hcv : 0 < cv) (hρ : 0 ≤ ρ)
    {Φ : ℝ → Pos × Pos × Pos → ENNReal} (hΦ : Measurable (Function.uncurry Φ)) :
    ∫⁻ p : Pos × Pos × Pos × Pos, (cylFlatSet cv ρ l).indicator
      (fun p => Φ (cylFlatS p) (p.2.2.2, p.1, p.2.1)) p =
    ENNReal.ofReal (Real.pi * ρ ^ 2) * ∫⁻ s in Set.Icc 0 l, ∫⁻ q : Pos × Pos × Pos,
      {q : Pos × Pos × Pos | cv ≤ ‖q.2.1 - q.2.2‖}.indicator
        (fun q => ENNReal.ofReal ‖q.2.1 - q.2.2‖ * Φ s q) q := by
  have hΦ' : Measurable fun x : ℝ × (Pos × Pos × Pos) => Φ x.1 x.2 := hΦ
  have hF : Measurable (fun p : Pos × Pos × Pos × Pos =>
      (cylFlatSet cv ρ l).indicator (fun p => Φ (cylFlatS p) (p.2.2.2, p.1, p.2.1)) p) := by
    refine Measurable.indicator ?_ (cylFlatSet_measurableSet cv ρ l)
    have hp : Measurable fun p : Pos × Pos × Pos × Pos => (cylFlatS p, (p.2.2.2, p.1, p.2.1)) :=
      cylFlatS_measurable.prodMk (by fun_prop)
    exact hΦ'.comp hp
  rw [cylFlat_rhs_eq l hΦ, Measure.volume_eq_prod Pos (Pos × Pos × Pos),
    lintegral_prod _ hF.aemeasurable, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun v => ?_
  have hv : Measurable fun r : Pos × Pos × Pos => ((v, r) : Pos × Pos × Pos × Pos) := by fun_prop
  rw [Measure.volume_eq_prod Pos (Pos × Pos), lintegral_prod (fun r : Pos × Pos × Pos =>
    (cylFlatSet cv ρ l).indicator (fun p => Φ (cylFlatS p) (p.2.2.2, p.1, p.2.1)) (v, r))
    (hF.comp hv).aemeasurable, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun v' => ?_
  exact cylFlat_section_eq l hcv hρ hΦ v v'

/-- **The reference density against the free weight** (auxiliary; B.6.4): `0 ≤ g_τ(X, v) ≤
C W(X - τ v, v)` for `τ ∈ [0, T]` (`eq:score` `g_τ ≤ C W_τ` and `eq:weight`
`W_τ ≤ C W(x - τ v, v)`, as in `cylJ_bounds`). -/
theorem refDensity_free_le :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∃ C : ℝ, 0 ≤ C ∧
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, 2 ≤ N → ∀ τ ∈ Set.Icc (0 : ℝ) T, ∀ X v : Pos,
      0 ≤ referenceDensity ϕ Cg W fin φ N τ (X, v) ∧
        referenceDensity ϕ Cg W fin φ N τ (X, v) ≤ C * W (X - τ • v, v) := by
  intro ω T β c κ W n fin ϕ Cg hD
  obtain ⟨Cb, Cσ, Csα, hrb⟩ := referenceDensity_bounds hD.sign hD.time_pos hD.datum hD.mollifier
    hD.mollifierConstant
  obtain ⟨Cw, hCw, hW⟩ := weight_bound ω hD.sign T hD.time_pos W n fin hD.datum
  have hWp := hD.datum.W_pos
  refine ⟨|Cb| * Cw, by positivity, fun f φ hsol N hN τ hτ X v => ?_⟩
  obtain ⟨-, -, hg3⟩ := hrb f hsol.solution hsol.initial φ hsol.characteristic N hN
  have hτ' : τ ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  obtain ⟨-, hpos, -, -, -, -, hbd, -⟩ := hg3 τ hτ'
  set g := referenceDensity ϕ Cg W fin φ N with hg
  obtain ⟨-, w1, -⟩ := hW f hsol.solution hsol.initial φ hsol.characteristic τ hτ' X v
  have b1 := hbd (X, v)
  have g0 := (hpos (X, v)).le
  unfold transportedWeight at b1
  have n1 := norm_nonneg (fderiv ℝ (g τ) (X, v))
  have n3 : 0 ≤ g τ (X, v) * ‖score g τ (X, v)‖ ^ 2 := by positivity
  refine ⟨g0, ?_⟩
  calc g τ (X, v) ≤ Cb * W (φ 0 τ (X, v)) := by linarith
    _ ≤ |Cb| * W (φ 0 τ (X, v)) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (hWp _).le
    _ ≤ |Cb| * (Cw * W (X - τ • v, v)) := mul_le_mul_of_nonneg_left w1 (abs_nonneg _)
    _ = |Cb| * Cw * W (X - τ • v, v) := by ring

open Set in
/-- **Displacement of a characteristic from the free flow over a short time** (auxiliary;
B.6.4): with `|E| ≤ C` on `[a, b]`, `r, t ∈ [a, b]` and `|r - t| ≤ 1`,
`|φ_{r,t}(z) - (x + (r - t) v, v)| ≤ C |r - t|` (as `char_free_dist_le`, with a general end
time). -/
theorem char_flow_free_dist_le {ω : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hφ : IsVlasovCharacteristic ω f φ) {a b C : ℝ}
    (hE : ∀ τ ∈ Icc a b, ∀ x, ‖selfField ω f τ x‖ ≤ C) {r t : ℝ} (hr : r ∈ Icc a b)
    (ht : t ∈ Icc a b) (hrt : |r - t| ≤ 1) (z : Phase) :
    ‖φ r t z - (z.1 + (r - t) • z.2, z.2)‖ ≤ C * |r - t| := by
  have hv : ∀ r' ∈ Icc a b, ‖(φ r' t z).2 - z.2‖ ≤ C * |r' - t| := by
    intro r' hr'
    have := char_snd_sub_le hφ hE ht hr' t z
    rwa [hφ.self] at this
  have hd : ∀ r', HasDerivAt (fun r => (φ r t z).1 - (z.1 + (r - t) • z.2))
      ((φ r' t z).2 - z.2) r' := by
    intro r'
    have h1 := (hasFDerivAt_fst (𝕜 := ℝ) (p := φ r' t z)).comp_hasDerivAt r' (hφ.deriv t z r')
    have h3 := (((hasDerivAt_id r').sub_const t).smul_const z.2).const_add z.1
    have h2 : HasDerivAt (fun r : ℝ => z.1 + (r - t) • z.2) z.2 r' := by simpa using h3
    exact h1.sub h2
  have hsub : uIcc t r ⊆ Icc a b := uIcc_subset_Icc ht hr
  have hb : ∀ r' ∈ uIcc t r, ‖(φ r' t z).2 - z.2‖ ≤ C * |r - t| := by
    intro r' hr'
    refine (hv r' (hsub hr')).trans ?_
    have hC : 0 ≤ C := (norm_nonneg _).trans (hE a ⟨le_rfl, (hr.1.trans hr.2)⟩ 0)
    refine mul_le_mul_of_nonneg_left ?_ hC
    exact abs_sub_left_of_mem_uIcc hr'
  have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ)
    (f := fun r' => (φ r' t z).1 - (z.1 + (r' - t) • z.2)) (f' := fun r' => (φ r' t z).2 - z.2)
    (s := uIcc t r) (x := t) (y := r) (C := C * |r - t|)
    (fun r' _ => (hd r').hasDerivWithinAt) hb (convex_uIcc _ _) Set.left_mem_uIcc
    Set.right_mem_uIcc
  have hC : 0 ≤ C := (norm_nonneg _).trans (hE a ⟨le_rfl, (hr.1.trans hr.2)⟩ 0)
  have hx : ‖(φ r t z).1 - (z.1 + (r - t) • z.2)‖ ≤ C * |r - t| := by
    simp only [hφ.self, sub_self, zero_smul, add_zero, sub_zero] at hm
    rw [Real.norm_eq_abs] at hm
    calc _ ≤ C * |r - t| * |r - t| := hm
      _ ≤ C * |r - t| * 1 := mul_le_mul_of_nonneg_left hrt (by positivity)
      _ = _ := mul_one _
  have hv2 := hv r hr
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · simpa [Prod.fst_sub] using hx
  · simpa [Prod.snd_sub] using hv2

/-- **The free-flow shear is Lipschitz** (auxiliary): for `τ ≥ 0`,
`|(ζ₁ - τ ζ₂, ζ₂) - (X - τ v, v)| ≤ (1 + τ) |ζ - (X, v)|`. -/
theorem cylPhase_shear_norm_le (ζ : Phase) (X v : Pos) {τ : ℝ} (hτ : 0 ≤ τ) :
    ‖((ζ.1 - τ • ζ.2, ζ.2) : Phase) - (X - τ • v, v)‖ ≤ (1 + τ) * ‖ζ - (X, v)‖ := by
  have h1 : ‖ζ.1 - X‖ ≤ ‖ζ - (X, v)‖ := by
    have := norm_fst_le (ζ - (X, v)); simpa using this
  have h2 : ‖ζ.2 - v‖ ≤ ‖ζ - (X, v)‖ := by
    have := norm_snd_le (ζ - (X, v)); simpa using this
  have hn := norm_nonneg (ζ - (X, v))
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · have e : (ζ.1 - τ • ζ.2, ζ.2).1 - (X - τ • v, v).1 = (ζ.1 - X) - τ • (ζ.2 - v) := by
      simp only [smul_sub]; abel
    rw [show ((ζ.1 - τ • ζ.2, ζ.2) - (X - τ • v, v) : Phase).1 =
      (ζ.1 - τ • ζ.2, ζ.2).1 - (X - τ • v, v).1 from rfl, e]
    calc ‖(ζ.1 - X) - τ • (ζ.2 - v)‖ ≤ ‖ζ.1 - X‖ + ‖τ • (ζ.2 - v)‖ := norm_sub_le _ _
      _ = ‖ζ.1 - X‖ + τ * ‖ζ.2 - v‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ]
      _ ≤ ‖ζ - (X, v)‖ + τ * ‖ζ - (X, v)‖ := by gcongr
      _ = _ := by ring
  · calc ‖((ζ.1 - τ • ζ.2, ζ.2) - (X - τ • v, v) : Phase).2‖ = ‖ζ.2 - v‖ := rfl
      _ ≤ ‖ζ - (X, v)‖ := h2
      _ ≤ (1 + τ) * ‖ζ - (X, v)‖ := by nlinarith

open Set in
/-- **Transport of the reference density over a short time** (rev3 L2098-2102; B.6.4):
for `0 ≤ t`, `0 ≤ s ≤ 1`, `t + s ≤ T` and `|w| ≤ 1`,
`|g_t(X - s v + w, v) - g_{t+s}(X, v)| ≤ C (s + |w|) W(X - (t + s) v, v)`.

Proof: `g_t = g_{t+s} ∘ φ_{t+s,t}` (`IsVlasovCharacteristic.comp_aux`). With the field bounded by
`C_E` on `[-1, T+1]` (`vp_bounds_long`), `z₁ = φ_{t+s,t}(X - s v + w, v)` satisfies
`|z₁ - (X + w, v)| ≤ C_E s` (`char_flow_free_dist_le`), so `|z₁ - (X, v)| ≤ C_E s + |w| ≤ C_E + 1`.
On the segment `[(X, v), z₁]`, `|∇g_{t+s}| ≤ C W_{t+s} ≤ C' W(· - (t + s) ·)`
(`referenceDensity_bounds`, `weight_bound`) and
`W(y - (t+s) v'', v'') ≤ e^{|C_W| (1 + T)(C_E + 1)} W(X - (t + s) v, v)` there
(`harnack_of_grad_le`, `cylPhase_shear_norm_le`); conclude by the mean value inequality
(`Convex.norm_image_sub_le_of_norm_fderiv_le`). -/
theorem refDensity_transport_sub_le :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∃ C : ℝ, 0 ≤ C ∧
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, 2 ≤ N → ∀ t s : ℝ, 0 ≤ t → 0 ≤ s → s ≤ 1 → t + s ≤ T → ∀ X v w : Pos, ‖w‖ ≤ 1 →
      |referenceDensity ϕ Cg W fin φ N t (X - s • v + w, v) -
          referenceDensity ϕ Cg W fin φ N (t + s) (X, v)| ≤
        C * (s + ‖w‖) * W (X - (t + s) • v, v) := by
  intro ω T β c κ W n fin ϕ Cg hD
  obtain ⟨Cb, Cσ, Csα, hrb⟩ := referenceDensity_bounds hD.sign hD.time_pos hD.datum hD.mollifier
    hD.mollifierConstant
  obtain ⟨Cw, hCw, hW⟩ := weight_bound ω hD.sign T hD.time_pos W n fin hD.datum
  obtain ⟨C1, α, hV⟩ := vp_bounds_long ω hD.sign T hD.time_pos W n fin hD.datum
  obtain ⟨Cd, hCd⟩ := hD.datum.W_grad
  have hT := hD.time_pos
  set CE : ℝ := |C1| with hCE
  set K : ℝ := Real.exp (|Cd| * ((1 + T) * (CE + 1))) with hK
  have hK0 : 0 < K := Real.exp_pos _
  refine ⟨|Cb| * Cw * K * (CE + 1), by positivity,
    fun f φ hsol N hN t s ht hs hs1 hts X v w hw => ?_⟩
  have hφ := hsol.characteristic
  set τ : ℝ := t + s with hτ_def
  have hτ0 : 0 ≤ τ := by positivity
  have hτI : τ ∈ Icc (-1 : ℝ) (T + 1) := ⟨by linarith, by linarith⟩
  have htI : t ∈ Icc (-1 : ℝ) (T + 1) := ⟨by linarith, by linarith⟩
  obtain ⟨-, -, hg3⟩ := hrb f hsol.solution hsol.initial φ hφ N hN
  obtain ⟨hC2, hpos, -, -, -, -, hbd, -⟩ := hg3 τ hτI
  set g := referenceDensity ϕ Cg W fin φ N with hg
  have hVB := hV f hsol.solution hsol.initial φ hφ
  have hE : ∀ r ∈ Icc (-1 : ℝ) (T + 1), ∀ y, ‖selfField ω f r y‖ ≤ CE :=
    fun r hr y => (hVB.field_le r hr y).trans (le_abs_self _)
  set z : Phase := (X - s • v + w, v) with hz
  set z₁ : Phase := φ τ t z with hz₁
  -- the cocycle: `g_t = g_{t+s} ∘ φ_{t+s,t}`
  have hco : g t z = g τ z₁ := by
    simp only [hg, referenceDensity, hz₁]
    rw [hφ.comp_aux hsol.solution]
  -- the displacement of `z₁` from `(X, v)`
  have hdisp : ‖z₁ - (X, v)‖ ≤ CE * s + ‖w‖ := by
    have hts' : |τ - t| ≤ 1 := by rw [hτ_def, add_sub_cancel_left, abs_of_nonneg hs]; exact hs1
    have h1 := char_flow_free_dist_le hφ hE hτI htI hts' z
    have e1 : ((z.1 + (τ - t) • z.2, z.2) : Phase) = (X + w, v) := by
      simp only [hz, hτ_def, add_sub_cancel_left]
      congr 1
      abel
    rw [e1, hτ_def, add_sub_cancel_left, abs_of_nonneg hs] at h1
    have e2 : z₁ - (X, v) = (z₁ - (X + w, v)) + ((w, 0) : Phase) := by
      refine Prod.ext ?_ ?_ <;>
        simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] <;> abel
    have e3 : ‖((w, 0) : Phase)‖ = ‖w‖ := by
      rw [Prod.norm_def, norm_zero]; exact max_eq_left (norm_nonneg _)
    rw [e2]
    exact (norm_add_le _ _).trans (by rw [e3]; linarith)
  have hCE0 : 0 ≤ CE := abs_nonneg _
  have hΔ1 : ‖z₁ - (X, v)‖ ≤ CE + 1 := by nlinarith
  have hΔ2 : ‖z₁ - (X, v)‖ ≤ (CE + 1) * (s + ‖w‖) := by nlinarith [norm_nonneg w]
  -- the gradient bound on the segment `[(X, v), z₁]`
  set M : ℝ := |Cb| * Cw * K * W (X - τ • v, v) with hM
  have hgrad : ∀ ζ ∈ segment ℝ ((X, v) : Phase) z₁, ‖fderiv ℝ (g τ) ζ‖ ≤ M := by
    intro ζ hζ
    have hζd : ‖ζ - (X, v)‖ ≤ CE + 1 := by
      have h := segment_subset_closedBall_left ((X, v) : Phase) z₁ hζ
      rw [Metric.mem_closedBall, dist_eq_norm, dist_comm, dist_eq_norm] at h
      exact h.trans hΔ1
    have b1 := hbd ζ
    have g0 := (hpos ζ).le
    have n3 : 0 ≤ g τ ζ * ‖score g τ ζ‖ ^ 2 := by positivity
    unfold transportedWeight at b1
    have hgζ : ‖fderiv ℝ (g τ) ζ‖ ≤ Cb * W (φ 0 τ ζ) := by linarith
    obtain ⟨-, w1, -⟩ := hW f hsol.solution hsol.initial φ hφ τ hτI ζ.1 ζ.2
    have hH := harnack_of_grad_le hD.datum.W_contDiff hD.datum.W_pos hCd (X - τ • v, v)
      (ζ.1 - τ • ζ.2, ζ.2)
    have hsh := cylPhase_shear_norm_le ζ X v hτ0
    have hexp : Real.exp (|Cd| * ‖((ζ.1 - τ • ζ.2, ζ.2) : Phase) - (X - τ • v, v)‖) ≤ K := by
      rw [hK]
      refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
      calc _ ≤ (1 + τ) * ‖ζ - (X, v)‖ := hsh
        _ ≤ (1 + T) * (CE + 1) := by gcongr
    have hWp := hD.datum.W_pos
    have hWζ : W (φ 0 τ ζ) ≤ Cw * (K * W (X - τ • v, v)) := by
      rw [show ζ = (ζ.1, ζ.2) from rfl] at w1 ⊢
      calc W (φ 0 τ (ζ.1, ζ.2)) ≤ Cw * W (ζ.1 - τ • ζ.2, ζ.2) := w1
        _ ≤ Cw * (K * W (X - τ • v, v)) := by
          gcongr
          exact hH.trans (mul_le_mul_of_nonneg_right hexp (hWp _).le)
    calc ‖fderiv ℝ (g τ) ζ‖ ≤ Cb * W (φ 0 τ ζ) := hgζ
      _ ≤ |Cb| * W (φ 0 τ ζ) := mul_le_mul_of_nonneg_right (le_abs_self _) (hWp _).le
      _ ≤ |Cb| * (Cw * (K * W (X - τ • v, v))) := mul_le_mul_of_nonneg_left hWζ (abs_nonneg _)
      _ = M := by rw [hM]; ring
  have hdiff : ∀ ζ ∈ segment ℝ ((X, v) : Phase) z₁, DifferentiableAt ℝ (g τ) ζ :=
    fun ζ _ => (hC2.differentiable (by norm_num)) ζ
  have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le hdiff hgrad (convex_segment _ _)
    (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  have hM0 : 0 ≤ M := by
    rw [hM]; have := hD.datum.W_pos (X - τ • v, v); positivity
  rw [hco, ← Real.norm_eq_abs]
  calc ‖g τ z₁ - g τ (X, v)‖ ≤ M * ‖z₁ - (X, v)‖ := hmv
    _ ≤ M * ((CE + 1) * (s + ‖w‖)) := mul_le_mul_of_nonneg_left hΔ2 hM0
    _ = |Cb| * Cw * K * (CE + 1) * (s + ‖w‖) * W (X - τ • v, v) := by rw [hM]; ring

/-! ### The untrimmed cylinder: assembly pieces -/

/-- **The transport sandwich in flat coordinates** (auxiliary; B.6.4): if `0 ≤ g_τ(X, v) ≤
C₀ W(X - τ v, v)` on `[0, T]` and
`|g_t(X - s v + w, v) - g_{t+s}(X, v)| ≤ C₀ (s + |w|) W(X - (t+s) v, v)`
for `|w| ≤ 1`, then on the cylinder (`s = s_* ∈ [0, l]`, `|y - s u| ≤ ρ`, `l, ρ ≤ 1`)
`|g_t(X - s v, v) g_t(X - s v + y, v') - g_{t+s}(X, v) g_{t+s}(X, v')| ≤ 4 C₀² (l + ρ) W W`, and the
flat integrals satisfy `A ≤ B + E`, `B ≤ A + E`. -/
theorem cylFlat_sandwich {g : ℝ → Phase → ℝ} {W : Phase → ℝ} {C₀ T t l ρ cv : ℝ}
    (hWp : ∀ z, 0 < W z) (hC₀0 : 0 ≤ C₀) (ht : 0 ≤ t) (hl1 : l ≤ 1) (htl : t + l ≤ T)
    (hρ1 : ρ ≤ 1)
    (hfr : ∀ τ ∈ Set.Icc (0 : ℝ) T, ∀ X v : Pos,
      0 ≤ g τ (X, v) ∧ g τ (X, v) ≤ C₀ * W (X - τ • v, v))
    (hsb : ∀ s, 0 ≤ s → s ≤ 1 → t + s ≤ T → ∀ X v w : Pos, ‖w‖ ≤ 1 →
      |g t (X - s • v + w, v) - g (t + s) (X, v)| ≤ C₀ * (s + ‖w‖) * W (X - (t + s) • v, v))
    {aF bF eF : Pos × Pos × Pos × Pos → ENNReal}
    (haF : ∀ p, aF p = ENNReal.ofReal (g t (p.2.2.2 - cylFlatS p • p.1, p.1)) *
      ENNReal.ofReal (g t (p.2.2.2 - cylFlatS p • p.1 + p.2.2.1, p.2.1)))
    (hbF : ∀ p, bF p = ENNReal.ofReal (g (t + cylFlatS p) (p.2.2.2, p.1)) *
      ENNReal.ofReal (g (t + cylFlatS p) (p.2.2.2, p.2.1)))
    (heF : ∀ p, eF p = ENNReal.ofReal (4 * C₀ ^ 2 * (l + ρ) *
      (W (p.2.2.2 - (t + cylFlatS p) • p.1, p.1) * W (p.2.2.2 - (t + cylFlatS p) • p.2.1, p.2.1))))
    (haFm : Measurable aF) (hbFm : Measurable bF) :
    (∫⁻ p, (cylFlatSet cv ρ l).indicator aF p) ≤
        (∫⁻ p, (cylFlatSet cv ρ l).indicator bF p) + ∫⁻ p, (cylFlatSet cv ρ l).indicator eF p ∧
    (∫⁻ p, (cylFlatSet cv ρ l).indicator bF p) ≤
        (∫⁻ p, (cylFlatSet cv ρ l).indicator aF p) + ∫⁻ p, (cylFlatSet cv ρ l).indicator eF p := by
  have hS := cylFlatSet_measurableSet cv ρ l
  have hpt : ∀ p ∈ cylFlatSet cv ρ l, aF p ≤ bF p + eF p ∧ bF p ≤ aF p + eF p := by
    intro p hp
    obtain ⟨-, hw, hs0, hsl⟩ := hp
    have hl0 : 0 ≤ l := hs0.trans hsl
    have htT' : t ∈ Set.Icc (0 : ℝ) T := ⟨ht, by linarith⟩
    rw [haF, hbF, heF]
    generalize cylFlatS p = s at hw hs0 hsl ⊢
    obtain ⟨v, v', y, X⟩ := p
    simp only at hw ⊢
    set L : ℝ := l + ρ with hL
    set w : Pos := y - s • (v - v') with hw_def
    have hwn : ‖w‖ ≤ ρ := by
      have : w = -(((0 : Pos) - y) + s • (v - v')) := by rw [hw_def]; abel
      rw [this, norm_neg]; exact hw
    have hs1 : s ≤ 1 := hsl.trans hl1
    have hts : t + s ≤ T := by linarith
    have htsT : t + s ∈ Set.Icc (0 : ℝ) T := ⟨by linarith, hts⟩
    have hyw : X - s • v + y = X - s • v' + w := by rw [hw_def, smul_sub]; abel
    set W₁ := W (X - (t + s) • v, v) with hW₁
    set W₂ := W (X - (t + s) • v', v') with hW₂
    have hW₁0 : 0 ≤ W₁ := (hWp _).le
    have hW₂0 : 0 ≤ W₂ := (hWp _).le
    set a := g t (X - s • v, v) with ha
    set b := g t (X - s • v + y, v') with hbdef
    set a' := g (t + s) (X, v) with ha'
    set b' := g (t + s) (X, v') with hb'
    have ha0 : 0 ≤ a := (hfr t htT' _ _).1
    have hb0 : 0 ≤ b := (hfr t htT' _ _).1
    have ha'0 : 0 ≤ a' := (hfr (t + s) htsT X v).1
    have ha'le : a' ≤ C₀ * W₁ := (hfr (t + s) htsT X v).2
    have hb'le : b' ≤ C₀ * W₂ := (hfr (t + s) htsT X v').2
    have hsL : s ≤ L := by rw [hL]; linarith [norm_nonneg w]
    have hwL : s + ‖w‖ ≤ L := by rw [hL]; linarith [norm_nonneg w]
    have hL2 : L ≤ 2 := by rw [hL]; linarith
    have hL0 : 0 ≤ L := by rw [hL]; linarith [norm_nonneg w]
    have hda : |a - a'| ≤ C₀ * L * W₁ := by
      have h := hsb s hs0 hs1 hts X v 0 (by simp)
      rw [add_zero, norm_zero, add_zero] at h
      refine h.trans ?_
      have : C₀ * s ≤ C₀ * L := mul_le_mul_of_nonneg_left hsL hC₀0
      exact mul_le_mul_of_nonneg_right this hW₁0
    have hdb : |b - b'| ≤ C₀ * L * W₂ := by
      have h := hsb s hs0 hs1 hts X v' w (hwn.trans hρ1)
      rw [← hyw] at h
      refine h.trans ?_
      have : C₀ * (s + ‖w‖) ≤ C₀ * L := mul_le_mul_of_nonneg_left hwL hC₀0
      exact mul_le_mul_of_nonneg_right this hW₂0
    have hb3 : b ≤ 3 * C₀ * W₂ := by
      have := (abs_le.1 hdb).2
      have h2 : C₀ * L * W₂ ≤ 2 * C₀ * W₂ := by
        have : C₀ * L ≤ C₀ * 2 := mul_le_mul_of_nonneg_left hL2 hC₀0
        nlinarith
      linarith
    have key : |a * b - a' * b'| ≤ 4 * C₀ ^ 2 * L * (W₁ * W₂) := by
      have e0 : a * b - a' * b' = (a - a') * b + a' * (b - b') := by ring
      have e1 : |a * b - a' * b'| ≤ |a - a'| * b + a' * |b - b'| := by
        rw [e0]
        refine (abs_add_le _ _).trans (le_of_eq ?_)
        rw [abs_mul, abs_mul, abs_of_nonneg hb0, abs_of_nonneg ha'0]
      have e2 : |a - a'| * b ≤ (C₀ * L * W₁) * (3 * C₀ * W₂) :=
        mul_le_mul hda hb3 hb0 (mul_nonneg (mul_nonneg hC₀0 hL0) hW₁0)
      have e3 : a' * |b - b'| ≤ (C₀ * W₁) * (C₀ * L * W₂) :=
        mul_le_mul ha'le hdb (abs_nonneg _) (mul_nonneg hC₀0 hW₁0)
      have e4 : (C₀ * L * W₁) * (3 * C₀ * W₂) + (C₀ * W₁) * (C₀ * L * W₂) =
          4 * C₀ ^ 2 * L * (W₁ * W₂) := by ring
      linarith
    rw [← ENNReal.ofReal_mul ha0, ← ENNReal.ofReal_mul ha'0]
    obtain ⟨k1, k2⟩ := abs_le.1 key
    constructor
    · exact (ENNReal.ofReal_le_ofReal (by linarith)).trans ENNReal.ofReal_add_le
    · exact (ENNReal.ofReal_le_ofReal (by linarith)).trans ENNReal.ofReal_add_le
  constructor
  · refine le_trans (lintegral_mono fun p => ?_) (lintegral_add_left (hbFm.indicator hS) _).le
    by_cases hp : p ∈ cylFlatSet cv ρ l
    · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp, Set.indicator_of_mem hp]
      exact (hpt p hp).1
    · rw [Set.indicator_of_notMem hp]; exact zero_le
  · refine le_trans (lintegral_mono fun p => ?_) (lintegral_add_left (haFm.indicator hS) _).le
    by_cases hp : p ∈ cylFlatSet cv ρ l
    · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp, Set.indicator_of_mem hp]
      exact (hpt p hp).2
    · rw [Set.indicator_of_notMem hp]; exact zero_le

/-- **The main term in flat coordinates** (auxiliary; B.6.4): for `Φ_b(s, q) =
g_{t+s}(X, v) g_{t+s}(X, v')` with `g ≥ 0` on `[t, t + l]`, the flat integral of `Φ_b(s_*, ·)` over
the cylinder is `π ρ² ∫_t^{t+l} ∫ 1_{|u| ≥ c_v} |u| g_τ(X, v) g_τ(X, v') dq dτ`
(`cylFlat_lintegral_eq` and the time shift `setLIntegral_Icc_add`). -/
theorem cylFlat_main {g : ℝ → Phase → ℝ} {t l ρ cv : ℝ} (hcv : 0 < cv) (hρ : 0 ≤ ρ)
    {Φb : ℝ → Pos × Pos × Pos → ENNReal} (hΦbm : Measurable (Function.uncurry Φb))
    (hΦb : ∀ s q, Φb s q =
      ENNReal.ofReal (g (t + s) (q.1, q.2.1)) * ENNReal.ofReal (g (t + s) (q.1, q.2.2)))
    (hnn : ∀ τ ∈ Set.Icc t (t + l), ∀ z, 0 ≤ g τ z) :
    ∫⁻ p, (cylFlatSet cv ρ l).indicator (fun p => Φb (cylFlatS p) (p.2.2.2, p.1, p.2.1)) p =
      ENNReal.ofReal (Real.pi * ρ ^ 2) * ∫⁻ τ in Set.Icc t (t + l), ∫⁻ q : Pos × Pos × Pos,
        ENNReal.ofReal (if cv ≤ ‖q.2.1 - q.2.2‖ then
          ‖q.2.1 - q.2.2‖ * g τ (q.1, q.2.1) * g τ (q.1, q.2.2) else 0) := by
  rw [cylFlat_lintegral_eq l hcv hρ hΦbm]
  congr 1
  refine Eq.trans ?_ (setLIntegral_Icc_add t l (fun τ => ∫⁻ q : Pos × Pos × Pos,
    ENNReal.ofReal (if cv ≤ ‖q.2.1 - q.2.2‖ then
      ‖q.2.1 - q.2.2‖ * g τ (q.1, q.2.1) * g τ (q.1, q.2.2) else 0)))
  refine setLIntegral_congr_fun measurableSet_Icc fun s hs => ?_
  beta_reduce
  have hts : t + s ∈ Set.Icc t (t + l) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  refine lintegral_congr fun q => ?_
  have g1 := hnn (t + s) hts (q.1, q.2.1)
  have g2 := hnn (t + s) hts (q.1, q.2.2)
  by_cases hq : cv ≤ ‖q.2.1 - q.2.2‖
  · rw [Set.indicator_of_mem (show q ∈ {q : Pos × Pos × Pos | cv ≤ ‖q.2.1 - q.2.2‖} from hq),
      hΦb, ite_eq_left hq, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (norm_nonneg _),
      mul_assoc]
  · rw [Set.indicator_of_notMem (show q ∉ {q : Pos × Pos × Pos | cv ≤ ‖q.2.1 - q.2.2‖} from hq),
      ite_eq_right hq, ENNReal.ofReal_zero]

/-- **The error term in flat coordinates** (auxiliary; B.6.4): for
`Φ_e(s, q) = K₀ W(X - (t+s) v, v) W(X - (t+s) v', v')`, the flat integral of `Φ_e(s_*, ·)` over the
cylinder is at most `π ρ² K₀ ∫_t^{t+l} ∫ |u| W(X - τ v, v) W(X - τ v', v')` (the free flux). -/
theorem cylFlat_err {W : Phase → ℝ} (hWc : Continuous W) {K₀ t l ρ cv : ℝ} (hK₀ : 0 ≤ K₀)
    (hcv : 0 < cv) (hρ : 0 ≤ ρ)
    {Φe : ℝ → Pos × Pos × Pos → ENNReal} (hΦem : Measurable (Function.uncurry Φe))
    (hΦe : ∀ s q, Φe s q = ENNReal.ofReal (K₀ *
      (W (q.1 - (t + s) • q.2.1, q.2.1) * W (q.1 - (t + s) • q.2.2, q.2.2)))) :
    ∫⁻ p, (cylFlatSet cv ρ l).indicator (fun p => Φe (cylFlatS p) (p.2.2.2, p.1, p.2.1)) p ≤
      ENNReal.ofReal (Real.pi * ρ ^ 2) * (ENNReal.ofReal K₀ * ∫⁻ τ in Set.Icc t (t + l),
        ∫⁻ q : Pos × Pos × Pos, ENNReal.ofReal (visitFluxFree W τ q)) := by
  have hFlq : ∀ τ : ℝ, Measurable fun q : Pos × Pos × Pos =>
      ENNReal.ofReal (visitFluxFree W τ q) := by
    intro τ
    have hq : Continuous fun q : Pos × Pos × Pos => ((τ, q) : ℝ × (Pos × Pos × Pos)) := by
      fun_prop
    exact ((visitFluxFree_continuous hWc).comp hq).measurable.ennreal_ofReal
  have hFlτ : Measurable fun τ : ℝ => ∫⁻ q : Pos × Pos × Pos,
      ENNReal.ofReal (visitFluxFree W τ q) :=
    (visitFluxFree_continuous hWc).measurable.ennreal_ofReal.lintegral_prod_right'
  have hadd : Measurable fun s : ℝ => t + s := by fun_prop
  rw [cylFlat_lintegral_eq l hcv hρ hΦem]
  gcongr
  calc ∫⁻ s in Set.Icc 0 l, ∫⁻ q, {q : Pos × Pos × Pos | cv ≤ ‖q.2.1 - q.2.2‖}.indicator
        (fun q => ENNReal.ofReal ‖q.2.1 - q.2.2‖ * Φe s q) q
      ≤ ∫⁻ s in Set.Icc 0 l, ENNReal.ofReal K₀ *
          ∫⁻ q : Pos × Pos × Pos, ENNReal.ofReal (visitFluxFree W (t + s) q) := by
        refine lintegral_mono fun s => ?_
        rw [← lintegral_const_mul _ (hFlq (t + s))]
        refine lintegral_mono fun q => ?_
        by_cases hq : cv ≤ ‖q.2.1 - q.2.2‖
        · rw [Set.indicator_of_mem (show q ∈ {q : Pos × Pos × Pos | cv ≤ ‖q.2.1 - q.2.2‖}
            from hq), hΦe, ← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul hK₀]
          refine le_of_eq (congrArg ENNReal.ofReal ?_)
          simp only [visitFluxFree]
          ring
        · rw [Set.indicator_of_notMem (show q ∉ {q : Pos × Pos × Pos | cv ≤ ‖q.2.1 - q.2.2‖}
            from hq)]
          exact zero_le
    _ = ENNReal.ofReal K₀ * ∫⁻ s in Set.Icc 0 l,
          ∫⁻ q : Pos × Pos × Pos, ENNReal.ofReal (visitFluxFree W (t + s) q) :=
        lintegral_const_mul _ (hFlτ.comp hadd)
    _ = _ := by
        congr 1
        exact setLIntegral_Icc_add t l (fun τ => ∫⁻ q : Pos × Pos × Pos,
          ENNReal.ofReal (visitFluxFree W τ q))

/-- A set integral in time of nonnegative Bochner integrals as a lower integral (auxiliary):
`∫_I ∫ F = (∫_I ∫ F)` in `[0, ∞]`, when the latter is finite (`integral_toReal`). -/
theorem setIntegral_integral_eq_toReal {F : ℝ → Pos × Pos × Pos → ℝ} {I : Set ℝ}
    (hI : MeasurableSet I)
    (hFm : Measurable fun x : ℝ × (Pos × Pos × Pos) => ENNReal.ofReal (F x.1 x.2))
    (hFτ : ∀ τ ∈ I, AEStronglyMeasurable (F τ) volume) (hF0 : ∀ τ ∈ I, ∀ q, 0 ≤ F τ q)
    (hfin : ∫⁻ τ in I, ∫⁻ q, ENNReal.ofReal (F τ q) ≠ ⊤) :
    ∫ τ in I, ∫ q, F τ q = (∫⁻ τ in I, ∫⁻ q, ENNReal.ofReal (F τ q)).toReal := by
  have h1 : Set.EqOn (fun τ => ∫ q, F τ q) (fun τ => (∫⁻ q, ENNReal.ofReal (F τ q)).toReal) I :=
    fun τ hτ => integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (hF0 τ hτ))
      (hFτ τ hτ)
  rw [setIntegral_congr_fun hI h1]
  exact integral_toReal hFm.lintegral_prod_right'.aemeasurable
    (ae_lt_top hFm.lintegral_prod_right' hfin)

/-- The free flux of `[a, b]` as a lower integral (auxiliary): `∫_a^b ∫ flux = (∫_a^b ∫ flux)`
in `[0, ∞]`, when the latter is finite. -/
theorem flux_setIntegral_eq_toReal {W : Phase → ℝ} (hWc : Continuous W) (hWp : ∀ z, 0 < W z)
    (a b : ℝ) (hfin : ∫⁻ τ in Set.Icc a b, ∫⁻ q : Pos × Pos × Pos,
      ENNReal.ofReal (visitFluxFree W τ q) ≠ ⊤) :
    ∫ τ in Set.Icc a b, ∫ q : Pos × Pos × Pos, visitFluxFree W τ q =
      (∫⁻ τ in Set.Icc a b, ∫⁻ q : Pos × Pos × Pos,
        ENNReal.ofReal (visitFluxFree W τ q)).toReal := by
  have hFlq : ∀ τ : ℝ, Continuous fun q : Pos × Pos × Pos => visitFluxFree W τ q := by
    intro τ
    unfold visitFluxFree
    fun_prop
  exact setIntegral_integral_eq_toReal measurableSet_Icc
    (visitFluxFree_continuous hWc).measurable.ennreal_ofReal
    (fun τ _ => (hFlq τ).measurable.aestronglyMeasurable)
    (fun τ _ q => visitFluxFree_nonneg hWp τ q) hfin

/-- The time integral of `J^{c_v}_g` as a lower integral (auxiliary): for a continuous `g` with
`0 ≤ g_τ(X, v) ≤ C₀ W(X - τ v, v)` on `[0, T]`, and a finite free flux of `[t, t + l]`,
`∫_t^{t+l} J^{c_v}_g = (∫_t^{t+l} ∫ 1_{|u| ≥ c_v} |u| g g)` in `[0, ∞]`. -/
theorem cylJ_setIntegral_eq_toReal {g : ℝ → Phase → ℝ} {W : Phase → ℝ} {C₀ T t l : ℝ} (cv : ℝ)
    (hgc : Continuous (fun q : ℝ × Phase => g q.1 q.2)) (hWc : Continuous W)
    (hWp : ∀ z, 0 < W z) (ht : 0 ≤ t) (htl : t + l ≤ T)
    (hfr : ∀ τ ∈ Set.Icc (0 : ℝ) T, ∀ X v : Pos,
      0 ≤ g τ (X, v) ∧ g τ (X, v) ≤ C₀ * W (X - τ • v, v))
    (hFlfin : ∫⁻ τ in Set.Icc t (t + l), ∫⁻ q : Pos × Pos × Pos,
      ENNReal.ofReal (visitFluxFree W τ q) < ⊤) :
    ∫ τ in Set.Icc t (t + l), ∫ q : Pos × Pos × Pos, (if cv ≤ ‖q.2.1 - q.2.2‖ then
        ‖q.2.1 - q.2.2‖ * g τ (q.1, q.2.1) * g τ (q.1, q.2.2) else 0) =
      (∫⁻ τ in Set.Icc t (t + l), ∫⁻ q : Pos × Pos × Pos,
        ENNReal.ofReal (if cv ≤ ‖q.2.1 - q.2.2‖ then
          ‖q.2.1 - q.2.2‖ * g τ (q.1, q.2.1) * g τ (q.1, q.2.2) else 0)).toReal := by
  have hFlm : Measurable (fun x : ℝ × (Pos × Pos × Pos) =>
      ENNReal.ofReal (visitFluxFree W x.1 x.2)) :=
    (visitFluxFree_continuous hWc).measurable.ennreal_ofReal
  have hFlq : ∀ τ : ℝ, Measurable fun q : Pos × Pos × Pos =>
      ENNReal.ofReal (visitFluxFree W τ q) := by
    intro τ
    have hq : Continuous fun q : Pos × Pos × Pos => ((τ, q) : ℝ × (Pos × Pos × Pos)) := by
      fun_prop
    exact ((visitFluxFree_continuous hWc).comp hq).measurable.ennreal_ofReal
  have hFcm : Measurable (fun x : ℝ × (Pos × Pos × Pos) => ENNReal.ofReal
      (if cv ≤ ‖x.2.2.1 - x.2.2.2‖ then
        ‖x.2.2.1 - x.2.2.2‖ * g x.1 (x.2.1, x.2.2.1) * g x.1 (x.2.1, x.2.2.2) else 0)) := by
    have hc : Continuous (fun x : ℝ × (Pos × Pos × Pos) =>
        ‖x.2.2.1 - x.2.2.2‖ * g x.1 (x.2.1, x.2.2.1) * g x.1 (x.2.1, x.2.2.2)) := by
      fun_prop
    have hm : Measurable (fun x : ℝ × (Pos × Pos × Pos) => ‖x.2.2.1 - x.2.2.2‖) := by fun_prop
    exact (Measurable.ite (measurableSet_le measurable_const hm) hc.measurable
      measurable_const).ennreal_ofReal
  have hFcτ : ∀ τ : ℝ, Measurable (fun q : Pos × Pos × Pos => if cv ≤ ‖q.2.1 - q.2.2‖ then
      ‖q.2.1 - q.2.2‖ * g τ (q.1, q.2.1) * g τ (q.1, q.2.2) else 0) := by
    intro τ
    have hz : Continuous fun z : Phase => ((τ, z) : ℝ × Phase) := by fun_prop
    have hgτ : Continuous (g τ) := hgc.comp hz
    have hc : Continuous fun q : Pos × Pos × Pos =>
        ‖q.2.1 - q.2.2‖ * g τ (q.1, q.2.1) * g τ (q.1, q.2.2) := by fun_prop
    have hnm : Measurable fun q : Pos × Pos × Pos => ‖q.2.1 - q.2.2‖ := by fun_prop
    exact Measurable.ite (measurableSet_le measurable_const hnm) hc.measurable measurable_const
  have hJlfin : ∫⁻ τ in Set.Icc t (t + l), ∫⁻ q : Pos × Pos × Pos,
      ENNReal.ofReal (if cv ≤ ‖q.2.1 - q.2.2‖ then
        ‖q.2.1 - q.2.2‖ * g τ (q.1, q.2.1) * g τ (q.1, q.2.2) else 0) < ⊤ := by
    have hle : ∫⁻ τ in Set.Icc t (t + l), ∫⁻ q : Pos × Pos × Pos,
        ENNReal.ofReal (if cv ≤ ‖q.2.1 - q.2.2‖ then
          ‖q.2.1 - q.2.2‖ * g τ (q.1, q.2.1) * g τ (q.1, q.2.2) else 0) ≤
        ∫⁻ τ in Set.Icc t (t + l), ENNReal.ofReal (C₀ ^ 2) *
          ∫⁻ q : Pos × Pos × Pos, ENNReal.ofReal (visitFluxFree W τ q) := by
      refine setLIntegral_mono' measurableSet_Icc fun τ hτ => ?_
      have hτT : τ ∈ Set.Icc (0 : ℝ) T := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      rw [← lintegral_const_mul _ (hFlq τ)]
      refine lintegral_mono fun q => ?_
      obtain ⟨g1, g1'⟩ := hfr τ hτT q.1 q.2.1
      obtain ⟨g2, g2'⟩ := hfr τ hτT q.1 q.2.2
      have hC₀ : 0 ≤ C₀ := by
        have := hWp (q.1 - τ • q.2.1, q.2.1)
        by_contra h
        have : C₀ * W (q.1 - τ • q.2.1, q.2.1) < 0 := mul_neg_of_neg_of_pos (not_le.1 h) this
        linarith
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hn := norm_nonneg (q.2.1 - q.2.2)
      have hW1 := (hWp (q.1 - τ • q.2.1, q.2.1)).le
      have hW2 := (hWp (q.1 - τ • q.2.2, q.2.2)).le
      simp only [visitFluxFree]
      split_ifs
      · calc ‖q.2.1 - q.2.2‖ * g τ (q.1, q.2.1) * g τ (q.1, q.2.2)
            ≤ ‖q.2.1 - q.2.2‖ * (C₀ * W (q.1 - τ • q.2.1, q.2.1)) *
              (C₀ * W (q.1 - τ • q.2.2, q.2.2)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left g1' hn) g2' g2 (by positivity)
          _ = _ := by ring
      · positivity
    refine lt_of_le_of_lt hle ?_
    rw [lintegral_const_mul _ hFlm.lintegral_prod_right']
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hFlfin
  exact setIntegral_integral_eq_toReal measurableSet_Icc hFcm
    (fun τ _ => (hFcτ τ).aestronglyMeasurable)
    (fun τ hτ q => by
      have hτT : τ ∈ Set.Icc (0 : ℝ) T := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      have g1 := (hfr τ hτT q.1 q.2.1).1
      have g2 := (hfr τ hτT q.1 q.2.2).1
      split_ifs
      · positivity
      · exact le_rfl)
    hJlfin.ne

end CoulombCutoff
