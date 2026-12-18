module

public import CoulombCutoff.Long.S6Visits.SumProb
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The line-integral bound for the cylinder tests (rev3 §6.1, auxiliary)

Auxiliary file for `cylinder_row_le` (rev3 L2113-2114, R3.6.5; node B.6.5): "the row probabilities
are `O(ε²)` by the same line integral bound, integrating along the entire cylinder".

* `cylSet a u r = {x : |(a - x)_⊥| ≤ r}`, the solid cylinder of radius `r` around the line
  `a + ℝ u` (`(·)_⊥` the component orthogonal to `u`, written as in `cylinderTest`);
* `cylSet_ball_volume_le`: a unit ball meets it in volume `≤ 8 r²` (a reflection `Q` taking
  `u/|u|` to `e₀` and a coordinate box `[-1, 1] × [-r, r]²`);
* `cylSet_lintegral_le`: by the Harnack average `vol(B₁) W(X, v') ≤ K ∫_{B(X,1)} W(·, v')`
  (`visitHarnack_avg`) and Tonelli, `vol(B₁) ∫_{cylSet} W(x - b, v') dx ≤ 8 K r² ∫ W(y, v') dy`,
  independently of the length of the cylinder;
* `cylinder_row_core`: the row bound itself (`g_t ≤ C W_t ≤ C' W(x - t v, v)` by `eq:score`,
  `eq:weight`; the `x'`-section of a cylinder test at `v'` lies in `cylSet x (v - v') ((1 + C₂) ε)`
  since `H η = d_* ε ≤ ε`; integrate in `v'`, `∫ W = 1`).

Differs from the paper: the paper integrates `W_t(·, v')` along the cylinder after the change of
variables `x' = x + s u + z`; here the Harnack average over unit balls replaces the line
integral, and only the volume of (cylinder ∩ unit ball) is computed.

Main declarations: `cylSet`, `cylSet_ball_volume_le`, `cylSet_lintegral_le`, `cylinder_row_core`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- The solid cylinder `{x : |(a - x) - ((a - x)·u/|u|²) u| ≤ r}` of radius `r` around the line
`a + ℝ u` (auxiliary; B.6.5). -/
def cylSet (a u : Pos) (r : ℝ) : Set Pos :=
  {x | ‖(a - x) + (-inner ℝ (a - x) u / ‖u‖ ^ 2) • u‖ ≤ r}

theorem cylSet_measurableSet (a u : Pos) (r : ℝ) : MeasurableSet (cylSet a u r) := by
  unfold cylSet
  exact measurableSet_le (by fun_prop) measurable_const

/-- **Cylinder ∩ unit ball** (auxiliary; B.6.5): for `u ≠ 0`, `r ≥ 0`,
`vol(cylSet a u r ∩ B(c, 1)) ≤ 8 r²`. -/
theorem cylSet_ball_volume_le (a c u : Pos) (hu : u ≠ 0) {r : ℝ} (hr : 0 ≤ r) :
    volume {x : Pos | x ∈ cylSet a u r ∧ dist x c < 1} ≤ ENNReal.ofReal (8 * r ^ 2) := by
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
  set lo : Fin 3 → ℝ := ![Φ c 0 - 1, -r, -r] with hlo
  set hi : Fin 3 → ℝ := ![Φ c 0 + 1, r, r] with hhi
  have hsub : {x : Pos | x ∈ cylSet a u r ∧ dist x c < 1} ⊆
      Φ ⁻¹' (WithLp.ofLp ⁻¹' Set.Icc lo hi) := by
    rintro x ⟨hx1, hx2⟩
    simp only [cylSet, Set.mem_ofPred_eq] at hx1
    set w : Pos := (a - x) + (-inner ℝ (a - x) u / ‖u‖ ^ 2) • u with hw
    have hQw : Q w = -Φ x + ((-inner ℝ (a - x) u / ‖u‖ ^ 2) * ‖u‖) • e0 := by
      rw [hw, map_add, map_smul, hQu, smul_smul, hΦ_def]
      simp only
      rw [show a - x = -(x - a) by abel, map_neg]
    have hQwn : ‖Q w‖ ≤ r := by rw [Q.norm_map]; exact hx1
    have hcoord : ∀ i : Fin 3, i ≠ 0 → |Φ x i| ≤ r := by
      intro i hi0
      have h1 : ‖(Q w) i‖ ≤ ‖Q w‖ := PiLp.norm_apply_le _ i
      rw [hQw] at h1
      have h2 : (-Φ x + ((-inner ℝ (a - x) u / ‖u‖ ^ 2) * ‖u‖) • e0) i = -(Φ x i) := by
        simp [he0_def, hi0]
      rw [h2, norm_neg, Real.norm_eq_abs] at h1
      rw [← hQw] at h1
      exact h1.trans hQwn
    have h0 : |Φ x 0 - Φ c 0| < 1 := by
      have h1 : ‖(Φ x - Φ c) 0‖ ≤ ‖Φ x - Φ c‖ := PiLp.norm_apply_le _ 0
      have h2 : Φ x - Φ c = Q (x - c) := by
        rw [hΦ_def]; simp only; rw [← map_sub]; congr 1; abel
      have h3 : (Φ x - Φ c) 0 = Φ x 0 - Φ c 0 := rfl
      rw [h3, Real.norm_eq_abs, h2, Q.norm_map, ← dist_eq_norm] at h1
      exact lt_of_le_of_lt h1 hx2
    simp only [Set.mem_preimage, Set.mem_Icc]
    rw [abs_lt] at h0
    have h1 := abs_le.1 (hcoord 1 (by decide))
    have h2 := abs_le.1 (hcoord 2 (by decide))
    refine ⟨fun i => ?_, fun i => ?_⟩ <;> fin_cases i <;> simp [hlo, hhi] <;> linarith
  have hmeasB : MeasurableSet (WithLp.ofLp ⁻¹' Set.Icc lo hi : Set Pos) :=
    measurableSet_Icc.preimage (PiLp.volume_preserving_ofLp (Fin 3)).measurable
  calc volume {x : Pos | x ∈ cylSet a u r ∧ dist x c < 1}
      ≤ volume (Φ ⁻¹' (WithLp.ofLp ⁻¹' Set.Icc lo hi)) := measure_mono hsub
    _ = volume (WithLp.ofLp ⁻¹' Set.Icc lo hi : Set Pos) :=
        hΦ.measure_preimage hmeasB.nullMeasurableSet
    _ = volume (Set.Icc lo hi) :=
        (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage
          measurableSet_Icc.nullMeasurableSet
    _ = ∏ i, ENNReal.ofReal (hi i - lo i) := Real.volume_Icc_pi
    _ = ENNReal.ofReal (8 * r ^ 2) := by
        rw [Fin.prod_univ_three]
        simp only [hlo, hhi, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by nlinarith)]
        congr 1; ring

/-- **Harnack bound on a cylinder** (rev3 L2113-2114; B.6.5): if
`vol(B₁) W(X, v') ≤ K ∫_{B(X,1)} W(·, v')` for all `X` (`visitHarnack_avg`), then for `u ≠ 0`,
`r ≥ 0` and any shift `b`, `vol(B₁) ∫_{cylSet a u r} W(x - b, v') dx ≤ 8 K r² ∫ W(y, v') dy`
(Tonelli and `cylSet_ball_volume_le`; independent of the length of the cylinder). -/
theorem cylSet_lintegral_le {W : Phase → ℝ} (hWc : Continuous W) {K : ℝ}
    (hK : ∀ X v' : Pos, volume (Metric.ball (0 : Pos) 1) * ENNReal.ofReal (W (X, v')) ≤
      ENNReal.ofReal K * ∫⁻ y in Metric.ball X 1, ENNReal.ofReal (W (y, v')))
    (a u b v' : Pos) (hu : u ≠ 0) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.ball (0 : Pos) 1) * ∫⁻ x in cylSet a u r, ENNReal.ofReal (W (x - b, v')) ≤
      ENNReal.ofReal K * ENNReal.ofReal (8 * r ^ 2) * ∫⁻ y, ENNReal.ofReal (W (y, v')) := by
  set V : ENNReal := volume (Metric.ball (0 : Pos) 1) with hV
  have hVt : V ≠ ⊤ := measure_ball_lt_top.ne
  set S : Set (Pos × Pos) := {p | p.1 ∈ cylSet a u r ∧ dist p.1 (p.2 + b) < 1} with hS_def
  have hS : MeasurableSet S :=
    ((cylSet_measurableSet a u r).preimage measurable_fst).inter
      (measurableSet_lt (f := fun p : Pos × Pos => dist p.1 (p.2 + b)) (g := fun _ => (1 : ℝ))
        (by fun_prop) measurable_const)
  set g : Pos × Pos → ENNReal := fun p => ENNReal.ofReal (W (p.2, v')) with hg
  have hgm : Measurable g :=
    ENNReal.measurable_ofReal.comp (hWc.comp (by fun_prop)).measurable
  set F : Pos × Pos → ENNReal := S.indicator g with hF
  have hFm : Measurable F := hgm.indicator hS
  have hWm : Measurable (fun y : Pos => ENNReal.ofReal (W (y, v'))) :=
    ENNReal.measurable_ofReal.comp (hWc.comp (by fun_prop)).measurable
  -- step 1: Harnack on the cylinder
  have hstep : ∀ x ∈ cylSet a u r, V * ENNReal.ofReal (W (x - b, v')) ≤
      ENNReal.ofReal K * ∫⁻ y, F (x, y) := by
    intro x hx
    refine (hK (x - b) v').trans (le_of_eq ?_)
    congr 1
    rw [← lintegral_indicator Metric.isOpen_ball.measurableSet]
    refine lintegral_congr fun y => ?_
    have hiff : y ∈ Metric.ball (x - b) 1 ↔ (x, y) ∈ S := by
      simp only [Metric.mem_ball, hS_def, Set.mem_ofPred_eq, hx, true_and]
      rw [dist_eq_norm, dist_eq_norm]
      constructor <;> intro h <;> [rw [← norm_neg]; rw [← norm_neg]] <;>
        convert h using 2 <;> abel
    by_cases hy : y ∈ Metric.ball (x - b) 1
    · rw [Set.indicator_of_mem hy, hF, Set.indicator_of_mem (hiff.1 hy)]
    · rw [Set.indicator_of_notMem hy, hF, Set.indicator_of_notMem (fun h => hy (hiff.2 h))]
  -- step 2: the volume of a section
  have hsec : ∀ y : Pos, ∫⁻ x, F (x, y) ≤
      ENNReal.ofReal (W (y, v')) * ENNReal.ofReal (8 * r ^ 2) := by
    intro y
    have hSy : MeasurableSet {x : Pos | (x, y) ∈ S} := measurable_prodMk_right hS
    have e : (fun x => F (x, y)) = {x : Pos | (x, y) ∈ S}.indicator
        (fun _ => ENNReal.ofReal (W (y, v'))) := by
      funext x
      by_cases hx : (x, y) ∈ S
      · rw [hF, Set.indicator_of_mem hx, Set.indicator_of_mem (by exact hx)]
      · rw [hF, Set.indicator_of_notMem hx, Set.indicator_of_notMem (by exact hx)]
    rw [e, lintegral_indicator_const hSy]
    gcongr
    exact cylSet_ball_volume_le a (y + b) u hu hr
  calc V * ∫⁻ x in cylSet a u r, ENNReal.ofReal (W (x - b, v'))
      = ∫⁻ x in cylSet a u r, V * ENNReal.ofReal (W (x - b, v')) :=
        (lintegral_const_mul' _ _ hVt).symm
    _ ≤ ∫⁻ x in cylSet a u r, ENNReal.ofReal K * ∫⁻ y, F (x, y) :=
        setLIntegral_mono' (cylSet_measurableSet a u r) hstep
    _ ≤ ∫⁻ x, ENNReal.ofReal K * ∫⁻ y, F (x, y) := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal K * ∫⁻ x, ∫⁻ y, F (x, y) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal K * ∫⁻ y, ∫⁻ x, F (x, y) := by
        rw [lintegral_lintegral_swap (f := fun x y => F (x, y))
          (by simpa [Function.uncurry_def, Measure.volume_eq_prod] using hFm.aemeasurable)]
    _ ≤ ENNReal.ofReal K * ∫⁻ y, ENNReal.ofReal (W (y, v')) * ENNReal.ofReal (8 * r ^ 2) := by
        gcongr with y
        exact hsec y
    _ = ENNReal.ofReal K * ENNReal.ofReal (8 * r ^ 2) * ∫⁻ y, ENNReal.ofReal (W (y, v')) := by
        rw [lintegral_mul_const _ hWm]; ring

/-- `cylSet_lintegral_le` divided by `vol(B₁)` (auxiliary; B.6.5). -/
theorem cylSet_lintegral_le' {W : Phase → ℝ} (hWc : Continuous W) {K : ℝ}
    (hK : ∀ X v' : Pos, volume (Metric.ball (0 : Pos) 1) * ENNReal.ofReal (W (X, v')) ≤
      ENNReal.ofReal K * ∫⁻ y in Metric.ball X 1, ENNReal.ofReal (W (y, v')))
    (a u b v' : Pos) (hu : u ≠ 0) {r : ℝ} (hr : 0 ≤ r) :
    ∫⁻ x in cylSet a u r, ENNReal.ofReal (W (x - b, v')) ≤
      ENNReal.ofReal (|K| * (8 * r ^ 2) / (volume (Metric.ball (0 : Pos) 1)).toReal) *
        ∫⁻ y, ENNReal.ofReal (W (y, v')) := by
  set V : ENNReal := volume (Metric.ball (0 : Pos) 1) with hV
  have hV0 : V ≠ 0 := (Metric.measure_ball_pos volume (0 : Pos) one_pos).ne'
  have hVt : V ≠ ⊤ := measure_ball_lt_top.ne
  have hVr : 0 < V.toReal := ENNReal.toReal_pos hV0 hVt
  have h := cylSet_lintegral_le hWc hK a u b v' hu hr
  calc ∫⁻ x in cylSet a u r, ENNReal.ofReal (W (x - b, v'))
      = V⁻¹ * (V * ∫⁻ x in cylSet a u r, ENNReal.ofReal (W (x - b, v'))) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hV0 hVt, one_mul]
    _ ≤ V⁻¹ * (ENNReal.ofReal K * ENNReal.ofReal (8 * r ^ 2) *
          ∫⁻ y, ENNReal.ofReal (W (y, v'))) := by gcongr
    _ ≤ ENNReal.ofReal V.toReal⁻¹ * (ENNReal.ofReal |K| * ENNReal.ofReal (8 * r ^ 2) *
          ∫⁻ y, ENNReal.ofReal (W (y, v'))) := by
        rw [ENNReal.ofReal_inv_of_pos hVr, ENNReal.ofReal_toReal hVt]
        gcongr
        exact le_abs_self K
    _ = ENNReal.ofReal (V.toReal⁻¹ * |K| * (8 * r ^ 2)) * ∫⁻ y, ENNReal.ofReal (W (y, v')) := by
        rw [ENNReal.ofReal_mul (by positivity : 0 ≤ V.toReal⁻¹ * |K|),
          ENNReal.ofReal_mul (by positivity : 0 ≤ V.toReal⁻¹)]
        ring
    _ = _ := by
        congr 2
        field_simp

/-- **Row bound for the cylinder tests** (rev3 L2113-2114, R3.6.5; B.6.5): the statement of
`cylinder_row_le`. Proof: `g_t ≤ C_r W_t ≤ C_r C_w W(x - t v, v)` (`referenceDensity_bounds`,
`weight_bound`); the test set lies in `{z' : C₁ η ≤ |u|, x' ∈ cylSet x u ((1 + C₂) ε)}`
(`H η = d_* ε ≤ ε`, `visit_parameters`); Tonelli in `(v', x')`, `cylSet_lintegral_le'` for each
`v'` and `∫ W = 1`. -/
theorem cylinder_row_core :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ C₁ C₂ : ℝ, 0 < C₁ → 0 < C₂ → ∃ C : ℝ, 0 ≤ C ∧
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, 2 ≤ N → ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ l ∈ Set.Icc (0 : ℝ) (visitStep β κ N),
    ∀ σ ∈ ({1, -1} : Set ℝ), ∀ z : Phase,
      vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t
          {z' | cylinderTest σ C₁ C₂ (visitStep β κ N) (etaScale β N) (cutoffScale β N) l z z'} ≤
        ENNReal.ofReal (C * cutoffScale β N ^ 2) := by
  intro ω T β c κ W n fin ϕ Cg hD C₁ C₂ hC₁ hC₂
  obtain ⟨Cw, hCw0, hCw⟩ := weight_bound ω hD.sign T hD.time_pos W n fin hD.datum
  obtain ⟨Cr, Cs, Csα, hR⟩ :=
    referenceDensity_bounds hD.sign hD.time_pos hD.datum hD.mollifier hD.mollifierConstant
  obtain ⟨K, hK⟩ := visitHarnack_avg hD.datum
  obtain ⟨cp, hcp, hpar⟩ := visit_parameters hD.beta_mem hD.kappa_mem
  have hWc : Continuous W := hD.datum.W_contDiff.continuous
  have hWp := hD.datum.W_pos
  set Vr : ℝ := (volume (Metric.ball (0 : Pos) 1)).toReal with hVr
  have hVr0 : 0 < Vr := ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : Pos) one_pos).ne'
    measure_ball_lt_top.ne
  set Cp : ℝ := |Cr| * Cw with hCp
  have hCp0 : 0 ≤ Cp := by positivity
  refine ⟨Cp * (|K| * (8 * (1 + C₂) ^ 2) / Vr), by positivity,
    fun f φ hsol N hN t ht l hl σ hσ z => ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hn0 : (0 : ℝ) < N := by linarith
  set ε : ℝ := cutoffScale β N with hεdef
  set η : ℝ := etaScale β N with hηdef
  have hε : 0 < ε := Real.rpow_pos_of_pos hn0 _
  have hη : 0 < η := Real.rpow_pos_of_pos (mul_pos hn0 hε) _
  have hd1 : dStar β κ N ≤ 1 := by
    refine (hpar N hN1).2.1.trans ?_
    rw [visitPar_L]
    exact Real.rpow_le_one_of_one_le_of_nonpos hn (by linarith)
  have hd0 : 0 ≤ dStar β κ N := by
    unfold dStar
    refine Real.rpow_nonneg ?_ _
    have : 0 ≤ pLong β κ N := Real.rpow_nonneg (Real.rpow_nonneg hn0.le _) _
    positivity
  have hHη : visitStep β κ N * η = dStar β κ N * ε := by
    show dStar β κ N * ε / η * η = dStar β κ N * ε
    field_simp
  set r : ℝ := (1 + C₂) * ε with hrdef
  have hr0 : 0 ≤ r := by positivity
  -- the density bound
  have ht' : t ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨-, -, hRt⟩ := hR f hsol.solution hsol.initial φ hsol.characteristic N hN
  obtain ⟨-, hpos, -, -, -, -, hW, -, -⟩ := hRt t ht'
  have hg : ∀ z' : Phase, referenceDensity ϕ Cg W fin φ N t z' ≤
      Cp * W (z'.1 - t • z'.2, z'.2) := by
    intro z'
    have h1 : referenceDensity ϕ Cg W fin φ N t z' ≤ Cr * transportedWeight W φ t z' := by
      have := hW z'
      have h3 : 0 ≤ ‖fderiv ℝ (referenceDensity ϕ Cg W fin φ N t) z'‖ := norm_nonneg _
      have h4 : 0 ≤ referenceDensity ϕ Cg W fin φ N t z' *
          ‖score (referenceDensity ϕ Cg W fin φ N) t z'‖ ^ 2 := by
        have := (hpos z').le
        positivity
      linarith
    obtain ⟨-, hwb, -⟩ := hCw f hsol.solution hsol.initial φ hsol.characteristic t ht' z'.1 z'.2
    have hWt : 0 ≤ transportedWeight W φ t z' := (hWp _).le
    calc referenceDensity ϕ Cg W fin φ N t z' ≤ Cr * transportedWeight W φ t z' := h1
      _ ≤ |Cr| * transportedWeight W φ t z' := by gcongr; exact le_abs_self _
      _ ≤ |Cr| * (Cw * W (z'.1 - t • z'.2, z'.2)) := by
          gcongr
          exact hwb
      _ = Cp * W (z'.1 - t • z'.2, z'.2) := by rw [hCp]; ring
  -- the enclosing set
  set Tset : Set Phase := {z' | C₁ * η ≤ ‖z.2 - z'.2‖ ∧ z'.1 ∈ cylSet z.1 (z.2 - z'.2) r}
    with hTdef
  have hTm : MeasurableSet Tset := by
    have h1 : MeasurableSet {z' : Phase | C₁ * η ≤ ‖z.2 - z'.2‖} :=
      measurableSet_le measurable_const (by fun_prop)
    have h2 : MeasurableSet {z' : Phase | ‖(z.1 - z'.1) + (-inner ℝ (z.1 - z'.1) (z.2 - z'.2) /
        ‖z.2 - z'.2‖ ^ 2) • (z.2 - z'.2)‖ ≤ r} :=
      measurableSet_le (by fun_prop) measurable_const
    exact h1.inter h2
  have hsub : {z' | cylinderTest σ C₁ C₂ (visitStep β κ N) η ε l z z'} ⊆ Tset := by
    rintro z' ⟨h1, h2, -, -⟩
    refine ⟨h1, ?_⟩
    show ‖(z.1 - z'.1) + (-inner ℝ (z.1 - z'.1) (z.2 - z'.2) / ‖z.2 - z'.2‖ ^ 2) •
      (z.2 - z'.2)‖ ≤ r
    have hb : σ * (C₂ * visitStep β κ N * η) ≤ C₂ * ε := by
      have hk : C₂ * visitStep β κ N * η = C₂ * (dStar β κ N * ε) := by rw [mul_assoc, hHη]
      rw [hk]
      rcases hσ with h | h
      · rw [h, one_mul]
        have : dStar β κ N * ε ≤ ε := by nlinarith
        nlinarith
      · rw [Set.mem_singleton_iff] at h
        rw [h]
        have : 0 ≤ C₂ * (dStar β κ N * ε) := by positivity
        nlinarith
    unfold cylS at h2
    rw [hrdef]
    linarith
  -- Tonelli
  set h : Phase → ENNReal := fun z' => ENNReal.ofReal (Cp * W (z'.1 - t • z'.2, z'.2)) with hh
  have hhm : Measurable h :=
    ENNReal.measurable_ofReal.comp ((continuous_const.mul (hWc.comp (by fun_prop))).measurable)
  have hFm : Measurable (Tset.indicator h) := hhm.indicator hTm
  set B : ENNReal := ENNReal.ofReal Cp *
    ENNReal.ofReal (|K| * (8 * r ^ 2) / Vr) with hB
  have hBt : B ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hinner : ∀ v' : Pos, ∫⁻ x', Tset.indicator h (x', v') ≤
      B * ∫⁻ y, ENNReal.ofReal (W (y, v')) := by
    intro v'
    by_cases hv : C₁ * η ≤ ‖z.2 - v'‖
    · have hu : z.2 - v' ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hv; nlinarith
      have e : (fun x' => Tset.indicator h (x', v')) =
          (cylSet z.1 (z.2 - v') r).indicator (fun x' => h (x', v')) := by
        funext x'
        by_cases hx : x' ∈ cylSet z.1 (z.2 - v') r
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (show (x', v') ∈ Tset from ⟨hv, hx⟩)]
        · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem
            (show (x', v') ∉ Tset by rintro ⟨-, h2⟩; exact hx h2)]
      rw [e, lintegral_indicator (cylSet_measurableSet _ _ _)]
      have e2 : ∀ x', h (x', v') = ENNReal.ofReal Cp * ENNReal.ofReal (W (x' - t • v', v')) :=
        fun x' => ENNReal.ofReal_mul hCp0
      simp_rw [e2]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hB, mul_assoc]
      gcongr
      exact cylSet_lintegral_le' hWc hK z.1 (z.2 - v') (t • v') v' hu hr0
    · have e : (fun x' => Tset.indicator h (x', v')) = fun _ => 0 := by
        funext x'
        exact Set.indicator_of_notMem (show (x', v') ∉ Tset by rintro ⟨h1, -⟩; exact hv h1) _
      rw [e, lintegral_zero]
      exact zero_le
  have hWint : ∫⁻ v', ∫⁻ y, ENNReal.ofReal (W (y, v')) = 1 := by
    have hWm : Measurable (fun z' : Phase => ENNReal.ofReal (W z')) :=
      ENNReal.measurable_ofReal.comp hWc.measurable
    have e1 := lintegral_prod_symm (μ := (volume : Measure Pos)) (ν := (volume : Measure Pos))
      (fun z' : Phase => ENNReal.ofReal (W z')) hWm.aemeasurable
    rw [← Measure.volume_eq_prod] at e1
    rw [← e1, ← ofReal_integral_eq_lintegral_ofReal hD.datum.W_integrable
      (Filter.Eventually.of_forall fun z' => (hWp z').le), hD.datum.W_integral, ENNReal.ofReal_one]
  calc vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t
        {z' | cylinderTest σ C₁ C₂ (visitStep β κ N) η ε l z z'}
      ≤ vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t Tset := measure_mono hsub
    _ = ∫⁻ z' in Tset, ENNReal.ofReal (referenceDensity ϕ Cg W fin φ N t z') := by
        unfold vlasovMeasure; rw [withDensity_apply _ hTm]
    _ ≤ ∫⁻ z' in Tset, h z' := lintegral_mono fun z' => ENNReal.ofReal_le_ofReal (hg z')
    _ = ∫⁻ z', Tset.indicator h z' := (lintegral_indicator hTm h).symm
    _ = ∫⁻ v', ∫⁻ x', Tset.indicator h (x', v') := by
        rw [Measure.volume_eq_prod, lintegral_prod_symm _ hFm.aemeasurable]
    _ ≤ ∫⁻ v', B * ∫⁻ y, ENNReal.ofReal (W (y, v')) := lintegral_mono hinner
    _ = B := by
        rw [lintegral_const_mul' _ _ hBt, hWint, mul_one]
    _ = ENNReal.ofReal (Cp * (|K| * (8 * (1 + C₂) ^ 2) / Vr) * ε ^ 2) := by
        rw [hB, ← ENNReal.ofReal_mul hCp0]
        congr 1
        rw [hrdef]
        ring

end CoulombCutoff
