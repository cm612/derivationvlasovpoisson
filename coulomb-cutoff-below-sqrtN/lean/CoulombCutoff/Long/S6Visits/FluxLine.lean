module

public import CoulombCutoff.Long.S6Visits.FluxFree
public import CoulombCutoff.Long.S2Law.RefDensityMollifier

/-!
# The line-integral bound for the free flux (rev3 `eq:flux`, auxiliary)

Auxiliary file for `flux_free_lintegral_lt_top` (rev3 L2030-2038; node B.6.1, R3.6.1): the measure
of the times at which a line `t ↦ a - t u` meets the unit ball is at most `2/|u|`
(`visitLine_measure_le`), and the Harnack average `W(X, v') ≲ ⨍_{B(X,1)} W(·, v')` for a datum of
`eq:data` (`visitHarnack_avg`).

Main declarations: `visitLine_measure_le`, `visitHarnack_avg`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- The times at which the line `t ↦ t u` is within distance one of `a`: `|u| · |{t : ‖a - t u‖ < 1}| ≤ 2`
(auxiliary; B.6.1). -/
theorem visitLine_measure_le (u a : Pos) :
    ENNReal.ofReal ‖u‖ * volume {t : ℝ | ‖a - t • u‖ < 1} ≤ 2 := by
  by_cases hu : u = 0
  · simp [hu]
  have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hn2 : 0 < ‖u‖ ^ 2 := by positivity
  have hsub : {t : ℝ | ‖a - t • u‖ < 1} ⊆
      Set.Ioo ((inner ℝ a u - ‖u‖) / ‖u‖ ^ 2) ((inner ℝ a u + ‖u‖) / ‖u‖ ^ 2) := by
    intro t ht
    have ht' : ‖a - t • u‖ < 1 := ht
    have h1 : |inner ℝ (a - t • u) u| ≤ ‖a - t • u‖ * ‖u‖ := abs_real_inner_le_norm _ _
    have h2 : inner ℝ (a - t • u) u = inner ℝ a u - t * ‖u‖ ^ 2 := by
      rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq]; simp
    rw [h2] at h1
    have h3 : |inner ℝ a u - t * ‖u‖ ^ 2| < ‖u‖ := by
      calc _ ≤ ‖a - t • u‖ * ‖u‖ := h1
        _ < 1 * ‖u‖ := by gcongr
        _ = ‖u‖ := one_mul _
    rw [abs_lt] at h3
    constructor
    · rw [div_lt_iff₀ hn2]; linarith
    · rw [lt_div_iff₀ hn2]; linarith
  calc ENNReal.ofReal ‖u‖ * volume {t : ℝ | ‖a - t • u‖ < 1}
      ≤ ENNReal.ofReal ‖u‖ * volume (Set.Ioo ((inner ℝ a u - ‖u‖) / ‖u‖ ^ 2)
          ((inner ℝ a u + ‖u‖) / ‖u‖ ^ 2)) := by gcongr
    _ = ENNReal.ofReal ‖u‖ * ENNReal.ofReal (((inner ℝ a u + ‖u‖) / ‖u‖ ^ 2) -
          ((inner ℝ a u - ‖u‖) / ‖u‖ ^ 2)) := by rw [Real.volume_Ioo]
    _ = ENNReal.ofReal (‖u‖ * (2 / ‖u‖)) := by
        rw [← ENNReal.ofReal_mul hn.le]; congr 2; field_simp; ring
    _ = 2 := by
        have : ‖u‖ * (2 / ‖u‖) = 2 := by field_simp
        rw [this]; simp

/-- **Harnack average** (auxiliary; B.6.1): for a datum of `eq:data` there is `K` with
`vol(B₁) · W(X, v') ≤ K ∫_{B(X, 1)} W(y, v') dy` for all `X, v'` (from `|∇W| ≤ C W`). -/
theorem visitHarnack_avg {W : Phase → ℝ} {n : ℝ} {fin : Phase → ℝ} (hD : IsLongDatum W n fin) :
    ∃ K : ℝ, ∀ X v' : Pos, volume (Metric.ball (0 : Pos) 1) * ENNReal.ofReal (W (X, v')) ≤
      ENNReal.ofReal K * ∫⁻ y in Metric.ball X 1, ENNReal.ofReal (W (y, v')) := by
  obtain ⟨C, hC0, hC⟩ := hD.exists_W_le_exp
  refine ⟨Real.exp C, fun X v' => ?_⟩
  have hball : volume (Metric.ball X 1) = volume (Metric.ball (0 : Pos) 1) :=
    Measure.addHaar_ball_center _ _ 1
  calc volume (Metric.ball (0 : Pos) 1) * ENNReal.ofReal (W (X, v'))
      = ∫⁻ y in Metric.ball X 1, ENNReal.ofReal (W (X, v')) := by
        rw [setLIntegral_const, hball, mul_comm]
    _ ≤ ∫⁻ y in Metric.ball X 1, ENNReal.ofReal (Real.exp C) * ENNReal.ofReal (W (y, v')) := by
        refine setLIntegral_mono' Metric.isOpen_ball.measurableSet fun y hy => ?_
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
        apply ENNReal.ofReal_le_ofReal
        have h1 := hC (y, v') (X, v')
        have h2 : ‖((X, v') : Phase) - (y, v')‖ ≤ 1 := by
          rw [Prod.norm_def]
          simp only [Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero]
          have := mem_ball_iff_norm.mp hy
          rw [norm_sub_rev]; exact max_le this.le zero_le_one
        refine h1.trans ?_
        gcongr
        · exact hD.W_pos _ |>.le
        · nlinarith [norm_nonneg (((X, v') : Phase) - (y, v'))]
    _ = ENNReal.ofReal (Real.exp C) * ∫⁻ y in Metric.ball X 1, ENNReal.ofReal (W (y, v')) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- **The flux integral at fixed velocities** (rev3 L2030-2038; B.6.1): with `Wr = ofReal ∘ W`,
`vol(B₁) ∫_0^T ∫ |v - v'| W(x - tv, v) W(x - tv', v') dx dt ≤ 2 K (∫ W(X, v) dX)(∫ W(y, v') dy)`:
translation `x = X + tv`, Harnack average over `B(X + t(v - v'), 1)`, Tonelli in `t` last, and
`visitLine_measure_le`. -/
theorem visitFlux_fixed {W : Phase → ℝ} {n : ℝ} {fin : Phase → ℝ} (hD : IsLongDatum W n fin)
    {K : ℝ} (hK : ∀ X v' : Pos, volume (Metric.ball (0 : Pos) 1) * ENNReal.ofReal (W (X, v')) ≤
      ENNReal.ofReal K * ∫⁻ y in Metric.ball X 1, ENNReal.ofReal (W (y, v')))
    (T : ℝ) (v v' : Pos) :
    volume (Metric.ball (0 : Pos) 1) *
      ∫⁻ t in Set.Icc (0 : ℝ) T, ∫⁻ x : Pos,
        ENNReal.ofReal (‖v - v'‖ * W (x - t • v, v) * W (x - t • v', v')) ≤
      ENNReal.ofReal K * (2 * (∫⁻ X : Pos, ENNReal.ofReal (W (X, v))) *
        ∫⁻ y : Pos, ENNReal.ofReal (W (y, v'))) := by
  set V : ENNReal := volume (Metric.ball (0 : Pos) 1) with hV
  have hVt : V ≠ ⊤ := measure_ball_lt_top.ne
  set u : Pos := v - v' with hu
  have hWc : Continuous W := hD.W_contDiff.continuous
  have hWm1 : Measurable (fun X : Pos => ENNReal.ofReal (W (X, v))) :=
    ENNReal.measurable_ofReal.comp (hWc.comp (by fun_prop)).measurable
  have hWm2 : Measurable (fun y : Pos => ENNReal.ofReal (W (y, v'))) :=
    ENNReal.measurable_ofReal.comp (hWc.comp (by fun_prop)).measurable
  -- the triple integrand
  set H : ℝ → Pos → Pos → ENNReal := fun t X y =>
    ENNReal.ofReal ‖u‖ * ENNReal.ofReal (W (X, v)) * (ENNReal.ofReal K *
      (if dist y (X + t • u) < 1 then ENNReal.ofReal (W (y, v')) else 0)) with hH
  have hHm : Measurable (fun p : (ℝ × Pos) × Pos => H p.1.1 p.1.2 p.2) := by
    simp only [hH]
    refine (measurable_const.mul (hWm1.comp (by fun_prop))).mul (measurable_const.mul ?_)
    refine Measurable.ite ?_ (hWm2.comp measurable_snd) measurable_const
    exact measurableSet_lt (by fun_prop) measurable_const
  -- step 1: shift and Harnack
  have hstep1 : ∀ t : ℝ, V * ∫⁻ x : Pos,
      ENNReal.ofReal (‖u‖ * W (x - t • v, v) * W (x - t • v', v')) ≤ ∫⁻ X : Pos, ∫⁻ y : Pos, H t X y := by
    intro t
    have hshift : ∫⁻ x : Pos, ENNReal.ofReal (‖u‖ * W (x - t • v, v) * W (x - t • v', v')) =
        ∫⁻ X : Pos, ENNReal.ofReal (‖u‖ * W (X, v) * W (X + t • u, v')) := by
      rw [← lintegral_sub_right_eq_self
        (fun X : Pos => ENNReal.ofReal (‖u‖ * W (X, v) * W (X + t • u, v'))) (t • v)]
      refine lintegral_congr fun x => ?_
      have : x - t • v + t • u = x - t • v' := by rw [hu, smul_sub]; abel
      simp only [this]
    rw [hshift, ← lintegral_const_mul' _ _ hVt]
    refine lintegral_mono fun X => ?_
    have hh := hK (X + t • u) v'
    rw [ENNReal.ofReal_mul (mul_nonneg (norm_nonneg _) (hD.W_pos _).le),
      ENNReal.ofReal_mul (norm_nonneg _)]
    calc V * (ENNReal.ofReal ‖u‖ * ENNReal.ofReal (W (X, v)) * ENNReal.ofReal (W (X + t • u, v')))
        = ENNReal.ofReal ‖u‖ * ENNReal.ofReal (W (X, v)) *
            (V * ENNReal.ofReal (W (X + t • u, v'))) := by ring
      _ ≤ ENNReal.ofReal ‖u‖ * ENNReal.ofReal (W (X, v)) *
            (ENNReal.ofReal K * ∫⁻ y in Metric.ball (X + t • u) 1, ENNReal.ofReal (W (y, v'))) := by
          gcongr
      _ = ∫⁻ y : Pos, H t X y := by
          rw [← lintegral_indicator Metric.isOpen_ball.measurableSet,
            ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
              ENNReal.ofReal_ne_top)]
          refine lintegral_congr fun y => ?_
          simp [hH, Set.indicator, Metric.mem_ball]
  -- step 2: Tonelli
  have hswap1 : ∫⁻ t in Set.Icc (0 : ℝ) T, ∫⁻ X : Pos, ∫⁻ y : Pos, H t X y =
      ∫⁻ X : Pos, ∫⁻ t in Set.Icc (0 : ℝ) T, ∫⁻ y : Pos, H t X y := by
    refine lintegral_lintegral_swap ?_
    exact (hHm.lintegral_prod_right').aemeasurable
  have hswap2 : ∀ X : Pos, ∫⁻ t in Set.Icc (0 : ℝ) T, ∫⁻ y : Pos, H t X y =
      ∫⁻ y : Pos, ∫⁻ t in Set.Icc (0 : ℝ) T, H t X y := by
    intro X
    refine lintegral_lintegral_swap ?_
    have : Measurable (fun p : ℝ × Pos => H p.1 X p.2) :=
      hHm.comp (by fun_prop : Measurable fun p : ℝ × Pos => ((p.1, X), p.2))
    exact this.aemeasurable
  -- step 3: the line bound
  have hstep3 : ∀ X y : Pos, ∫⁻ t in Set.Icc (0 : ℝ) T, H t X y ≤
      ENNReal.ofReal K * (2 * ENNReal.ofReal (W (X, v)) * ENNReal.ofReal (W (y, v'))) := by
    intro X y
    set A : Set ℝ := {t | ‖(y - X) - t • u‖ < 1} with hA
    have hHA : ∀ t, H t X y = (ENNReal.ofReal ‖u‖ * ENNReal.ofReal (W (X, v)) * (ENNReal.ofReal K *
        ENNReal.ofReal (W (y, v')))) * A.indicator 1 t := by
      intro t
      have : dist y (X + t • u) = ‖(y - X) - t • u‖ := by
        rw [dist_eq_norm]; congr 1; abel
      simp only [hH, this, Set.indicator_apply, hA, Set.mem_ofPred_eq, Pi.one_apply]
      split_ifs <;> simp
    have hAm : MeasurableSet A := measurableSet_lt (by fun_prop) measurable_const
    calc ∫⁻ t in Set.Icc (0 : ℝ) T, H t X y
        ≤ ∫⁻ t, H t X y := setLIntegral_le_lintegral _ _
      _ = (ENNReal.ofReal ‖u‖ * ENNReal.ofReal (W (X, v)) * (ENNReal.ofReal K *
        ENNReal.ofReal (W (y, v')))) * volume A := by
          simp only [hHA]
          rw [lintegral_const_mul' _ _ (by simp [ENNReal.mul_eq_top]), lintegral_indicator_one hAm]
      _ = ENNReal.ofReal K * ((ENNReal.ofReal ‖u‖ * volume A) * ENNReal.ofReal (W (X, v)) *
          ENNReal.ofReal (W (y, v'))) := by ring
      _ ≤ ENNReal.ofReal K * (2 * ENNReal.ofReal (W (X, v)) * ENNReal.ofReal (W (y, v'))) := by
          gcongr
          exact visitLine_measure_le u (y - X)
  calc V * ∫⁻ t in Set.Icc (0 : ℝ) T, ∫⁻ x : Pos,
        ENNReal.ofReal (‖v - v'‖ * W (x - t • v, v) * W (x - t • v', v'))
      = ∫⁻ t in Set.Icc (0 : ℝ) T, V * ∫⁻ x : Pos,
        ENNReal.ofReal (‖u‖ * W (x - t • v, v) * W (x - t • v', v')) := by
        rw [lintegral_const_mul' _ _ hVt]
    _ ≤ ∫⁻ t in Set.Icc (0 : ℝ) T, ∫⁻ X : Pos, ∫⁻ y : Pos, H t X y :=
        lintegral_mono fun t => hstep1 t
    _ = ∫⁻ X : Pos, ∫⁻ y : Pos, ∫⁻ t in Set.Icc (0 : ℝ) T, H t X y := by
        rw [hswap1]; exact lintegral_congr fun X => hswap2 X
    _ ≤ ∫⁻ X : Pos, ∫⁻ y : Pos, ENNReal.ofReal K * (2 * ENNReal.ofReal (W (X, v)) *
          ENNReal.ofReal (W (y, v'))) :=
        lintegral_mono fun X => lintegral_mono fun y => hstep3 X y
    _ = ENNReal.ofReal K * (2 * (∫⁻ X : Pos, ENNReal.ofReal (W (X, v))) *
        ∫⁻ y : Pos, ENNReal.ofReal (W (y, v'))) := by
        have e1 : ∀ X : Pos, ∫⁻ y : Pos, ENNReal.ofReal K * (2 * ENNReal.ofReal (W (X, v)) *
            ENNReal.ofReal (W (y, v'))) =
            (ENNReal.ofReal K * (2 * ENNReal.ofReal (W (X, v)))) * ∫⁻ y : Pos, ENNReal.ofReal (W (y, v')) := by
          intro X
          rw [← lintegral_const_mul' _ _ (by simp [ENNReal.mul_eq_top])]
          refine lintegral_congr fun y => ?_
          ring
        simp only [e1]
        rw [lintegral_mul_const _ ((hWm1.const_mul 2).const_mul (ENNReal.ofReal K)),
          lintegral_const_mul _ (hWm1.const_mul 2), lintegral_const_mul _ hWm1]
        ring

/-- **The flux integral for the free weight is finite** (rev3 L2030-2038, R3.6.1; B.6.1): the proof of
`flux_free_lintegral_lt_top`. Tonelli to put `t` innermost, then `visitFlux_fixed` for fixed `(v, v')`
and `∫ W = 1`. (No shear change of variables is needed beyond the translation `x = X + tv` inside
`visitFlux_fixed`; the line integral is controlled by Harnack averaging, not by an arclength
parametrisation.) -/
theorem visitFlux_free_lt_top {W : Phase → ℝ} {n : ℝ} {fin : Phase → ℝ} (hD : IsLongDatum W n fin)
    (T : ℝ) :
    ∫⁻ t in Set.Icc (0 : ℝ) T, ∫⁻ q : Pos × Pos × Pos,
      ENNReal.ofReal (‖q.2.1 - q.2.2‖ * W (q.1 - t • q.2.1, q.2.1) *
        W (q.1 - t • q.2.2, q.2.2)) < ⊤ := by
  obtain ⟨K, hK⟩ := visitHarnack_avg hD
  set V : ENNReal := volume (Metric.ball (0 : Pos) 1) with hV
  have hVt : V ≠ ⊤ := measure_ball_lt_top.ne
  have hV0 : V ≠ 0 := (Metric.measure_ball_pos volume (0 : Pos) one_pos).ne'
  have hWc : Continuous W := hD.W_contDiff.continuous
  set Fx : ℝ → Pos → Pos → Pos → ENNReal := fun t v v' x =>
    ENNReal.ofReal (‖v - v'‖ * W (x - t • v, v) * W (x - t • v', v')) with hFx
  have hFxm : Measurable (fun p : ((ℝ × Pos) × Pos) × Pos => Fx p.1.1.1 p.1.1.2 p.1.2 p.2) := by
    simp only [hFx]
    refine ENNReal.measurable_ofReal.comp ?_
    have : Continuous (fun p : ((ℝ × Pos) × Pos) × Pos =>
        ‖p.1.1.2 - p.1.2‖ * W (p.2 - p.1.1.1 • p.1.1.2, p.1.1.2) *
          W (p.2 - p.1.1.1 • p.1.2, p.1.2)) := by fun_prop
    exact this.measurable
  -- rewrite the inner integral
  have hinner : ∀ t : ℝ, ∫⁻ q : Pos × Pos × Pos, ENNReal.ofReal (‖q.2.1 - q.2.2‖ *
      W (q.1 - t • q.2.1, q.2.1) * W (q.1 - t • q.2.2, q.2.2)) =
      ∫⁻ v : Pos, ∫⁻ v' : Pos, ∫⁻ x : Pos, Fx t v v' x := by
    intro t
    have hm : Measurable (fun q : Pos × Pos × Pos => ENNReal.ofReal (‖q.2.1 - q.2.2‖ *
        W (q.1 - t • q.2.1, q.2.1) * W (q.1 - t • q.2.2, q.2.2))) := by
      refine ENNReal.measurable_ofReal.comp ?_
      have : Continuous (fun q : Pos × Pos × Pos => ‖q.2.1 - q.2.2‖ *
        W (q.1 - t • q.2.1, q.2.1) * W (q.1 - t • q.2.2, q.2.2)) := by fun_prop
      exact this.measurable
    set f : Pos × Pos × Pos → ENNReal := fun q => ENNReal.ofReal (‖q.2.1 - q.2.2‖ *
        W (q.1 - t • q.2.1, q.2.1) * W (q.1 - t • q.2.2, q.2.2)) with hf
    have hg : Measurable (fun y : Pos × Pos => ∫⁻ x : Pos, f (x, y)) :=
      hm.lintegral_prod_left'
    calc ∫⁻ q : Pos × Pos × Pos, f q
        = ∫⁻ y : Pos × Pos, ∫⁻ x : Pos, f (x, y) := by
          rw [Measure.volume_eq_prod]
          exact lintegral_prod_symm f hm.aemeasurable
      _ = ∫⁻ v : Pos, ∫⁻ v' : Pos, ∫⁻ x : Pos, Fx t v v' x := by
          rw [Measure.volume_eq_prod]
          exact lintegral_prod (fun y : Pos × Pos => ∫⁻ x : Pos, f (x, y)) hg.aemeasurable
  clear_value Fx
  have hWm1 : Measurable (fun z : Phase => ENNReal.ofReal (W z)) :=
    ENNReal.measurable_ofReal.comp hWc.measurable
  have hAtot : ∫⁻ v : Pos, ∫⁻ X : Pos, ENNReal.ofReal (W (X, v)) ≠ ⊤ := by
    have h1 : ∫⁻ v : Pos, ∫⁻ X : Pos, ENNReal.ofReal (W (X, v)) =
        ∫⁻ z : Phase, ENNReal.ofReal (W z) := by
      rw [Measure.volume_eq_prod]
      exact (lintegral_prod_symm (fun z : Phase => ENNReal.ofReal (W z))
        hWm1.aemeasurable).symm
    rw [h1, ← ofReal_integral_eq_lintegral_ofReal hD.W_integrable
      (Filter.Eventually.of_forall fun z => (hD.W_pos z).le)]
    exact ENNReal.ofReal_ne_top
  have M3 : Measurable (fun p : (ℝ × Pos) × Pos => ∫⁻ x : Pos, Fx p.1.1 p.1.2 p.2 x) :=
    hFxm.lintegral_prod_right'
  have M2 : Measurable (fun p : ℝ × Pos => ∫⁻ v' : Pos, ∫⁻ x : Pos, Fx p.1 p.2 v' x) :=
    M3.lintegral_prod_right'
  have e1 : ∫⁻ t in Set.Icc (0 : ℝ) T, ∫⁻ q : Pos × Pos × Pos, ENNReal.ofReal (‖q.2.1 - q.2.2‖ *
      W (q.1 - t • q.2.1, q.2.1) * W (q.1 - t • q.2.2, q.2.2)) =
      ∫⁻ v : Pos, ∫⁻ v' : Pos, ∫⁻ t in Set.Icc (0 : ℝ) T, ∫⁻ x : Pos, Fx t v v' x := by
    rw [lintegral_congr hinner]
    rw [lintegral_lintegral_swap M2.aemeasurable]
    refine lintegral_congr fun v => ?_
    refine lintegral_lintegral_swap ?_
    have : Measurable (fun p : ℝ × Pos => ∫⁻ x : Pos, Fx p.1 v p.2 x) :=
      M3.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
    exact this.aemeasurable
  rw [e1]
  have hbound : V * ∫⁻ v : Pos, ∫⁻ v' : Pos, ∫⁻ t in Set.Icc (0 : ℝ) T, ∫⁻ x : Pos, Fx t v v' x ≤
      ENNReal.ofReal K * (2 * (∫⁻ v : Pos, ∫⁻ X : Pos, ENNReal.ofReal (W (X, v))) *
        ∫⁻ v' : Pos, ∫⁻ X : Pos, ENNReal.ofReal (W (X, v'))) := by
    calc V * ∫⁻ v : Pos, ∫⁻ v' : Pos, ∫⁻ t in Set.Icc (0 : ℝ) T, ∫⁻ x : Pos, Fx t v v' x
        = ∫⁻ v : Pos, ∫⁻ v' : Pos, V * ∫⁻ t in Set.Icc (0 : ℝ) T, ∫⁻ x : Pos, Fx t v v' x := by
          rw [← lintegral_const_mul' _ _ hVt]
          refine lintegral_congr fun v => ?_
          rw [← lintegral_const_mul' _ _ hVt]
      _ ≤ ∫⁻ v : Pos, ∫⁻ v' : Pos, ENNReal.ofReal K * (2 * (∫⁻ X : Pos, ENNReal.ofReal (W (X, v))) *
          ∫⁻ y : Pos, ENNReal.ofReal (W (y, v'))) :=
          lintegral_mono fun v => lintegral_mono fun v' => by
            rw [hFx]; exact visitFlux_fixed hD hK T v v'
      _ = _ := by
          have hA : Measurable (fun v : Pos => ∫⁻ X : Pos, ENNReal.ofReal (W (X, v))) :=
            hWm1.lintegral_prod_left'
          have e2 : ∀ v : Pos, ∫⁻ v' : Pos, ENNReal.ofReal K * (2 * (∫⁻ X : Pos,
              ENNReal.ofReal (W (X, v))) * ∫⁻ y : Pos, ENNReal.ofReal (W (y, v'))) =
              (ENNReal.ofReal K * (2 * ∫⁻ X : Pos, ENNReal.ofReal (W (X, v)))) *
                ∫⁻ v' : Pos, ∫⁻ y : Pos, ENNReal.ofReal (W (y, v')) := by
            intro v
            rw [← lintegral_const_mul _ hA]
            refine lintegral_congr fun v' => ?_
            ring
          simp only [e2]
          rw [lintegral_mul_const _ ((hA.const_mul 2).const_mul (ENNReal.ofReal K)),
            lintegral_const_mul _ (hA.const_mul 2), lintegral_const_mul _ hA]
          ring
  have hfin : ENNReal.ofReal K * (2 * (∫⁻ v : Pos, ∫⁻ X : Pos, ENNReal.ofReal (W (X, v))) *
        ∫⁻ v' : Pos, ∫⁻ X : Pos, ENNReal.ofReal (W (X, v'))) < ⊤ := by
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) hAtot.lt_top) hAtot.lt_top
  by_contra hcon
  rw [not_lt, top_le_iff] at hcon
  rw [hcon, ENNReal.mul_top hV0] at hbound
  exact absurd (top_le_iff.mp hbound) hfin.ne

end CoulombCutoff
