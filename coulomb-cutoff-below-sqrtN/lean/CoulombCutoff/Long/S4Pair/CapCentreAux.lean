module

public import CoulombCutoff.Long.S4Pair.CapAux

/-!
# rev3 §4.2: centring (one-body) terms of `eq:cap` (node B.4.3)

Generic pieces of the centring clauses of `cap_bound_long` (rev3 `eq:cap`, L1140-1141; port of rev4
`caps_centre`, `caps_centre_grad`, A.S4.4) for the reference measure `μ_τ = g_τ dz`:
* `capAux_shell_mass`: `∫ |Q(x - x')| dμ_τ(x', v') ≤ C_m A_Q r` for `|Q| ≤ A_Q/r²` supported in
  `B_{2r}` and `g_τ ≤ K ⟨v⟩^{-n}` (`vlasovMeasure_fst_le`);
* `capAux_centring`: `|U^Q - h^Q| ≤ 6 Λ m` for a probability `μ`, `|ψ| ≤ Λ` and shell mass `≤ m`
  (rev4 `centring_le`);
* `capAux_intervalIntegrable_Ukernel`: `s ↦ U^Q_{t+s}(z_s, z'_s)` is interval integrable
  (rev4 `intervalIntegrable_Ukernel_path`, with `ψ` jointly continuous only for times in
  `(-1, T+1)`);
* `capCentre_gen`: `|P^l - P^l_unc| + l |B^l - B^l_unc| ≤ 2 N⁻¹ l c` for a pointwise centring bound
  `c` (rev4 `caps_centre`).

Differs from the paper (and rev4): the constants are explicit; the decay of `g_τ` is polynomial
(`⟨v⟩^{-n}`, `n > 3`) instead of exponential.

* `capAux_projSecond_lip` (leaf): `Π₂h_τ` is `C_p Λ A r`-Lipschitz (rev4 `projSecond_shell_lip`);
  `capCentreDiff_gen`: the centring part `P^l - P^l_unc` is then Lipschitz along the paths;
  `cap_gradient_sub_norm_le`: difference of gradients from a Lipschitz bound of the difference.

Main declarations: `capAux_shell_mass`, `capAux_centring`, `capAux_intervalIntegrable_Ukernel`,
`capCentre_gen`, `capAux_projSecond_lip`, `capCentreDiff_gen`, `cap_gradient_sub_norm_le`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- **Mass of a shell under `μ_τ`** (rev4 `shell_mass_le`): for `g_τ ≤ K ⟨v⟩^{-n}` (`n > 3`) and
`|Q| ≤ A/r²` supported in `B_{2r}`, `∫ |Q(x - x')| dμ_τ ≤ C_m A r`, `C_m` depending on `K, n`
(the `x`-marginal of `μ_τ` has density `≤ ∫ K ⟨v⟩^{-n}`, `vlasovMeasure_fst_le`). -/
theorem capAux_shell_mass {n : ℝ} (hn : 3 < n) {K : ℝ} :
    ∃ Cm : ℝ, 0 ≤ Cm ∧ ∀ (g : ℝ → Phase → ℝ) (τ : ℝ), (∀ z, g τ z ≤ K * angleBr z.2 ^ (-n)) →
      IsProbabilityMeasure (vlasovMeasure g τ) →
      ∀ (Q : Pos → Pos) (A r : ℝ), 0 < r → 0 ≤ A → Continuous Q → (∀ x, ‖Q x‖ ≤ A / r ^ 2) →
      (∀ x, 2 * r < ‖x‖ → Q x = 0) →
      ∀ x : Pos, ∫ w, ‖Q (x - w.1)‖ ∂(vlasovMeasure g τ) ≤ Cm * A * r := by
  set J : ENNReal := ∫⁻ v : Pos, ENNReal.ofReal (K * angleBr v ^ (-n)) with hJ
  have hJt : J < ⊤ := by
    have hI := (vpLong_integrable_angleBr_rpow_neg hn).const_mul K
    exact hI.lintegral_lt_top
  set B1 : ENNReal := volume (Metric.ball (0 : Pos) 1) with hB1
  have hB1t : B1 < ⊤ := measure_ball_lt_top
  refine ⟨8 * B1.toReal * J.toReal, by positivity, ?_⟩
  intro g τ hg hprob Q A r hr hA hQc hQb hQ0 x
  set μ := vlasovMeasure g τ with hμ
  set S : Set Pos := Metric.closedBall x (2 * r) with hS
  have hSm : MeasurableSet S := measurableSet_closedBall
  have hpt : ∀ w : Phase, ‖Q (x - w.1)‖ ≤ ({w : Phase | w.1 ∈ S}).indicator (fun _ => A / r ^ 2) w := by
    intro w
    by_cases hw : w.1 ∈ S
    · rw [Set.indicator_of_mem (show w ∈ {w : Phase | w.1 ∈ S} from hw)]; exact hQb _
    · rw [Set.indicator_of_notMem (show w ∉ {w : Phase | w.1 ∈ S} from hw)]
      rw [hQ0 _ (by
        rw [hS, Metric.mem_closedBall, dist_eq_norm] at hw
        rw [norm_sub_rev]; exact not_le.1 hw), norm_zero]
  have hSm' : MeasurableSet {w : Phase | w.1 ∈ S} := hSm.preimage measurable_fst
  have hint : Integrable (({w : Phase | w.1 ∈ S}).indicator (fun _ => A / r ^ 2)) μ :=
    (integrable_const _).indicator hSm'
  have h1 : ∫ w, ‖Q (x - w.1)‖ ∂μ ≤ ∫ w, ({w : Phase | w.1 ∈ S}).indicator (fun _ => A / r ^ 2) w ∂μ :=
    integral_mono_of_nonneg (Filter.Eventually.of_forall fun w => norm_nonneg _) hint
      (Filter.Eventually.of_forall hpt)
  refine h1.trans ?_
  rw [integral_indicator hSm', setIntegral_const, smul_eq_mul]
  have hmass : μ {w : Phase | w.1 ∈ S} ≤ ENNReal.ofReal ((2 * r) ^ 3) * B1 * J := by
    refine (vlasovMeasure_fst_le hn hg S hSm).trans (le_of_eq ?_)
    rw [hS, Measure.addHaar_closedBall _ x (by positivity), finrank_euclideanSpace_fin]
  have hfin : ENNReal.ofReal ((2 * r) ^ 3) * B1 * J ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB1t.ne) hJt.ne
  have hreal : (μ {w : Phase | w.1 ∈ S}).toReal ≤ (2 * r) ^ 3 * B1.toReal * J.toReal := by
    refine (ENNReal.toReal_mono hfin hmass).trans (le_of_eq ?_)
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  rw [measureReal_def]
  calc (μ {w : Phase | w.1 ∈ S}).toReal * (A / r ^ 2) ≤
      (2 * r) ^ 3 * B1.toReal * J.toReal * (A / r ^ 2) :=
        mul_le_mul_of_nonneg_right hreal (by positivity)
    _ = 8 * B1.toReal * J.toReal * A * r := by field_simp; ring

/-- **The centring terms at one time** (rev4 `centring_le`): for a probability `μ`, `|ψ| ≤ Λ` and
`∫ |Q(x - x')| dμ ≤ m`, `∫ |Q(x' - x)| dμ ≤ m` for every `x`, `|U^Q(a, b) - h^Q(a, b)| ≤ 6 Λ m`
(`U - h = -Π₁h(b) - Π₂h(a) + ∫ Π₂h dμ`, each term `≤ 2 Λ m`). -/
theorem capAux_centring (μ : Measure Phase) [IsProbabilityMeasure μ] {ψ : Phase → Pos} {Λ : ℝ}
    (hψb : ∀ z, ‖ψ z‖ ≤ Λ) {Q : Pos → Pos} (hQc : Continuous Q) {B m : ℝ}
    (hQb : ∀ x, ‖Q x‖ ≤ B) (hm : ∀ x, ∫ w, ‖Q (x - w.1)‖ ∂μ ≤ m)
    (hm' : ∀ x, ∫ w, ‖Q (w.1 - x)‖ ∂μ ≤ m) (a b : Phase) :
    |UQ μ ψ Q a b - hQ ψ Q a b| ≤ 6 * Λ * m := by
  have hΛ : 0 ≤ Λ := (norm_nonneg _).trans (hψb 0)
  have key : ∀ (Q' : Pos → Pos), Continuous Q' → (∀ x, ‖Q' x‖ ≤ B) → ∀ (F : Phase → ℝ) (x : Pos),
      ∫ w, ‖Q' (x - w.1)‖ ∂μ ≤ m →
      (∀ w, |F w| ≤ 2 * Λ * ‖Q' (x - w.1)‖) → |∫ w, F w ∂μ| ≤ 2 * Λ * m := by
    intro Q' hQ'c hQ'b F x hmx hF
    have hup : Integrable (fun w : Phase => 2 * Λ * ‖Q' (x - w.1)‖) μ := by
      refine Integrable.of_bound ?_ (2 * Λ * B) (Filter.Eventually.of_forall fun w => ?_)
      · exact (continuous_const.mul
          (hQ'c.comp (continuous_const.sub continuous_fst)).norm).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (hQ'b _) (by positivity)
    have h1 : |∫ w, F w ∂μ| ≤ ∫ w, |F w| ∂μ := by
      simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := μ) F
    refine h1.trans ?_
    refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun w => abs_nonneg _) hup
      (Filter.Eventually.of_forall hF)).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hmx (by positivity)
  have hhb : ∀ z w : Phase, |hQ ψ Q z w| ≤ 2 * Λ * ‖Q (z.1 - w.1)‖ := by
    intro z w
    unfold hQ
    refine (abs_real_inner_le_norm _ _).trans ?_
    have : ‖ψ z - ψ w‖ ≤ 2 * Λ := by
      have := norm_sub_le (ψ z) (ψ w); have := hψb z; have := hψb w; linarith
    exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
  have hP2 : ∀ z : Phase, |projSecond μ (hQ ψ Q) z| ≤ 2 * Λ * m := fun z =>
    key Q hQc hQb _ z.1 (hm z.1) (hhb z)
  have hP1 : |projFirst μ (hQ ψ Q) b| ≤ 2 * Λ * m := by
    refine key (fun x => Q (-x)) (hQc.comp continuous_neg) (fun x => hQb _) _ b.1 ?_ (fun w => ?_)
    · simpa [neg_sub] using hm' b.1
    · have := hhb w b
      simpa [neg_sub] using this
  have hP3 : |∫ w, projSecond μ (hQ ψ Q) w ∂μ| ≤ 2 * Λ * m := by
    have := norm_integral_le_of_norm_le_const (μ := μ) (f := projSecond μ (hQ ψ Q))
      (C := 2 * Λ * m) (Filter.Eventually.of_forall fun w => by
        simpa [Real.norm_eq_abs] using hP2 w)
    simpa [Real.norm_eq_abs] using this
  have e : UQ μ ψ Q a b - hQ ψ Q a b = -projFirst μ (hQ ψ Q) b - projSecond μ (hQ ψ Q) a +
      ∫ w, projSecond μ (hQ ψ Q) w ∂μ := by
    unfold UQ; ring
  rw [e]
  have t1 := hP1
  have t2 := hP2 a
  have t3 := hP3
  rw [abs_le] at *
  constructor <;> linarith

/-- **Interval integrability of the kernel along the paths** (rev4
`AvgCtx.intervalIntegrable_Ukernel_path`): for `f` jointly continuous, `≥ 0` with `μ_τ` a
probability on `[-1, T+1]`, `ψ` bounded there and jointly continuous on `(-1, T+1) × Phase`,
continuous paths, `t ∈ [0, T]`, `0 ≤ l < 1` and `Q` continuous and bounded,
`s ↦ U^Q_{t+s}(z_s, z'_s)` is interval integrable on `[0, l]`.  Bounded by `8 Λ B`
(`UQ_abs_le`); measurable on `(0, l]` by clamping the time to `[0, l]` (`Set.projIcc`), where all
the integrands are jointly continuous (`StronglyMeasurable.integral_prod_right`). -/
theorem capAux_intervalIntegrable_Ukernel {c : AvgCtx} {T t l Λ B : ℝ}
    (hpc : ∀ w, Continuous fun s => c.pathAt t s w)
    (hfc : Continuous fun p : ℝ × Phase => c.f p.1 p.2)
    (hf0 : ∀ τ ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ z, 0 ≤ c.f τ z)
    (hprob : ∀ τ ∈ Set.Icc (-1 : ℝ) (T + 1), IsProbabilityMeasure (vlasovMeasure c.f τ))
    (hψc : ∀ τ ∈ Set.Ioo (-1 : ℝ) (T + 1), ∀ z : Phase,
      ContinuousAt (fun q : ℝ × Phase => c.ψ q.1 q.2) (τ, z))
    (hψb : ∀ τ ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ z, ‖c.ψ τ z‖ ≤ Λ)
    (ht : t ∈ Set.Icc (0 : ℝ) T) (hl0 : 0 ≤ l) (hl1 : l < 1) {Q : Pos → Pos} (hQc : Continuous Q)
    (hQb : ∀ x, ‖Q x‖ ≤ B) (z z' : Phase) :
    IntervalIntegrable (fun s => c.Ukernel Q (t + s) (c.pathAt t s z) (c.pathAt t s z'))
      volume 0 l := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hl0]
  set sc : ℝ → ℝ := fun s => (Set.projIcc 0 l hl0 s : ℝ) with hsc
  have hscc : Continuous sc := continuous_projIcc.subtypeVal
  have hscm : ∀ s, sc s ∈ Set.Icc (0 : ℝ) l := fun s => (Set.projIcc 0 l hl0 s).2
  have hscid : ∀ s ∈ Set.Ioc 0 l, sc s = s := fun s hs => by
    simp only [hsc]; rw [Set.projIcc_of_mem hl0 ⟨hs.1.le, hs.2⟩]
  set τ : ℝ → ℝ := fun s => t + sc s with hτ
  have hτc : Continuous τ := continuous_const.add hscc
  have hτm : ∀ s, τ s ∈ Set.Ioo (-1 : ℝ) (T + 1) := fun s => by
    have := hscm s
    exact ⟨by linarith [ht.1, this.1], by linarith [ht.2, this.2]⟩
  have hfc' : Continuous fun p : ℝ × Phase => c.f (τ p.1) p.2 :=
    hfc.comp ((hτc.comp continuous_fst).prodMk continuous_snd)
  have hψc' : Continuous fun p : ℝ × Phase => c.ψ (τ p.1) p.2 := by
    rw [continuous_iff_continuousAt]
    intro p
    exact ContinuousAt.comp (g := fun q : ℝ × Phase => c.ψ q.1 q.2)
      (f := fun p : ℝ × Phase => (τ p.1, p.2)) (hψc _ (hτm p.1) p.2)
      ((hτc.comp continuous_fst).prodMk continuous_snd).continuousAt
  set ζ : Phase → ℝ → Phase := fun w s => c.pathAt t (sc s) w with hζ
  have hζc : ∀ w, Continuous (ζ w) := fun w => (hpc w).comp hscc
  obtain ⟨hh, hhh⟩ : ∃ hh : ℝ → Phase → Phase → ℝ, hh = fun s w w' =>
      inner ℝ (c.ψ (τ s) w - c.ψ (τ s) w') (Q (w.1 - w'.1)) := ⟨_, rfl⟩
  have hψ1 : Continuous fun p : (ℝ × Phase) × Phase => c.ψ (τ p.1.1) p.1.2 :=
    hψc'.comp continuous_fst
  have hψ2 : Continuous fun p : (ℝ × Phase) × Phase => c.ψ (τ p.1.1) p.2 :=
    hψc'.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  have hhc : Continuous fun p : (ℝ × Phase) × Phase => hh p.1.1 p.1.2 p.2 := by
    rw [hhh]
    exact (hψ1.sub hψ2).inner (hQc.comp ((continuous_fst.comp
      (continuous_snd.comp continuous_fst)).sub (continuous_fst.comp continuous_snd)))
  set fτ : ℝ → Phase → ℝ := fun s w => c.f (τ s) w with hfτ
  have hζz : Continuous fun s => ζ z s := hζc z
  have hζz' : Continuous fun s => ζ z' s := hζc z'
  have m1 : StronglyMeasurable fun s => hh s (ζ z s) (ζ z' s) :=
    (hhc.comp ((continuous_id.prodMk hζz).prodMk hζz')).stronglyMeasurable
  have m2 : StronglyMeasurable fun s => ∫ w, fτ s w * hh s w (ζ z' s) := by
    refine StronglyMeasurable.integral_prod_right (f := fun s w => fτ s w * hh s w (ζ z' s)) ?_
    refine Continuous.stronglyMeasurable ?_
    have hp : Continuous fun p : ℝ × Phase => ((p.1, p.2), ζ z' p.1) :=
      (continuous_fst.prodMk continuous_snd).prodMk (hζz'.comp continuous_fst)
    exact hfc'.mul (hhc.comp hp)
  have m3 : StronglyMeasurable fun s => ∫ w, fτ s w * hh s (ζ z s) w := by
    refine StronglyMeasurable.integral_prod_right (f := fun s w => fτ s w * hh s (ζ z s) w) ?_
    refine Continuous.stronglyMeasurable ?_
    have hp : Continuous fun p : ℝ × Phase => ((p.1, ζ z p.1), p.2) :=
      (continuous_fst.prodMk (hζz.comp continuous_fst)).prodMk continuous_snd
    exact hfc'.mul (hhc.comp hp)
  have m4 : StronglyMeasurable fun s => ∫ w, fτ s w * ∫ w', fτ s w' * hh s w w' := by
    have hin : StronglyMeasurable fun p : ℝ × Phase => ∫ w', fτ p.1 w' * hh p.1 p.2 w' := by
      refine StronglyMeasurable.integral_prod_right' (f := fun q : (ℝ × Phase) × Phase =>
        fτ q.1.1 q.2 * hh q.1.1 q.1.2 q.2) ?_
      refine Continuous.stronglyMeasurable ?_
      have h1 : Continuous fun q : (ℝ × Phase) × Phase => fτ q.1.1 q.2 :=
        hfc'.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
      exact h1.mul (hhc.comp continuous_id)
    refine StronglyMeasurable.integral_prod_right (f := fun s w =>
      fτ s w * ∫ w', fτ s w' * hh s w w') ?_
    exact hfc'.stronglyMeasurable.mul hin
  have hmeas : StronglyMeasurable fun s => hh s (ζ z s) (ζ z' s) -
      (∫ w, fτ s w * hh s w (ζ z' s)) - (∫ w, fτ s w * hh s (ζ z s) w) +
      ∫ w, fτ s w * ∫ w', fτ s w' * hh s w w' := ((m1.sub m2).sub m3).add m4
  have hmemI : ∀ s ∈ Set.Ioc (0 : ℝ) l, t + s ∈ Set.Icc (-1 : ℝ) (T + 1) := fun s hs =>
    ⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.2]⟩
  have hfs : ∀ s ∈ Set.Ioc (0 : ℝ) l,
      (hh s (ζ z s) (ζ z' s) - (∫ w, fτ s w * hh s w (ζ z' s)) -
        (∫ w, fτ s w * hh s (ζ z s) w) + ∫ w, fτ s w * ∫ w', fτ s w' * hh s w w') =
      c.Ukernel Q (t + s) (c.pathAt t s z) (c.pathAt t s z') := by
    intro s hs
    have hf1 : Continuous (c.f (t + s)) := hfc.comp (continuous_const.prodMk continuous_id)
    have hf0' := hf0 (t + s) (hmemI s hs)
    have e1 : τ s = t + s := by simp only [hτ, hscid s hs]
    have e2 : sc s = s := hscid s hs
    unfold AvgCtx.Ukernel UQ projFirst projSecond hQ
    simp only [integral_vlasovMeasure hf1 hf0']
    simp only [hhh, hfτ, hζ, e1, e2]
  have hbd : ∀ s ∈ Set.Ioc (0 : ℝ) l,
      ‖c.Ukernel Q (t + s) (c.pathAt t s z) (c.pathAt t s z')‖ ≤ 8 * Λ * B := by
    intro s hs
    have hmem := hmemI s hs
    have := hprob _ hmem
    have := UQ_abs_le (vlasovMeasure c.f (t + s)) (hψb _ hmem) hQb
      (c.pathAt t s z) (c.pathAt t s z')
    simpa [AvgCtx.Ukernel, Real.norm_eq_abs] using this
  refine Integrable.of_bound (C := 8 * Λ * B) ?_
    ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ hbd))
  exact hmeas.aestronglyMeasurable.congr
    ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ hfs))

/-- **The centring clause of `eq:cap`, generic form** (rev4 `caps_centre`): if
`|U^Q_{t+s} - h^Q_{t+s}| ≤ c₀` along the paths for `s ∈ (0, l]` and both are interval integrable,
then `|P^l - P^l_unc| + l |B^l - B^l_unc| ≤ 2 N⁻¹ c₀ l`. -/
theorem capCentre_gen {c : AvgCtx} {t l c₀ : ℝ} {N : ℕ} (hN : 1 ≤ N) (hl0 : 0 < l)
    {Q : Pos → Pos} {z z' : Phase}
    (iU : IntervalIntegrable (fun s => c.Ukernel Q (t + s) (c.pathAt t s z) (c.pathAt t s z'))
      volume 0 l)
    (iG : IntervalIntegrable (fun s => hQ (c.ψ (t + s)) Q (c.pathAt t s z) (c.pathAt t s z'))
      volume 0 l)
    (hUG : ∀ s ∈ Set.uIoc (0 : ℝ) l,
      |c.Ukernel Q (t + s) (c.pathAt t s z) (c.pathAt t s z') -
        hQ (c.ψ (t + s)) Q (c.pathAt t s z) (c.pathAt t s z')| ≤ c₀) :
    |c.primPQ Q N l t z z' - c.primPUncQ Q N l t z z'| +
        l * |c.primBQ Q N l t z z' - c.primBUncQ Q N l t z z'| ≤ 2 * c₀ * l / N := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨Uf, hUf⟩ : ∃ Uf : ℝ → ℝ, Uf = fun s =>
      c.Ukernel Q (t + s) (c.pathAt t s z) (c.pathAt t s z') := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ, G = fun s =>
      hQ (c.ψ (t + s)) Q (c.pathAt t s z) (c.pathAt t s z') := ⟨_, rfl⟩
  rw [← hUf] at iU
  rw [← hG] at iG
  have hw : ContinuousOn (fun s : ℝ => 1 - s / l) (Set.uIcc 0 l) := by fun_prop
  have iU' : IntervalIntegrable (fun s => (1 - s / l) * Uf s) volume 0 l := iU.continuousOn_mul hw
  have iG' : IntervalIntegrable (fun s => (1 - s / l) * G s) volume 0 l := iG.continuousOn_mul hw
  have hUG' : ∀ s ∈ Set.uIoc (0 : ℝ) l, ‖Uf s - G s‖ ≤ c₀ := fun s hs => by
    rw [hUf, hG, Real.norm_eq_abs]; exact hUG s hs
  have hP : ∀ s ∈ Set.uIoc (0 : ℝ) l, ‖(1 - s / l) * Uf s - (1 - s / l) * G s‖ ≤ c₀ := by
    intro s hs
    have h1 := hUG' s hs
    rw [Set.uIoc_of_le hl0.le] at hs
    have hcoef : |1 - s / l| ≤ 1 := by
      rw [abs_le]
      have : s / l ≤ 1 := (div_le_one hl0).2 hs.2
      have : 0 ≤ s / l := div_nonneg hs.1.le hl0.le
      constructor <;> linarith
    rw [← mul_sub, norm_mul, Real.norm_eq_abs]
    calc |1 - s / l| * ‖Uf s - G s‖ ≤ 1 * c₀ :=
          mul_le_mul hcoef h1 (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  have bP := intervalIntegral.norm_integral_le_of_norm_le_const hP
  have bB := intervalIntegral.norm_integral_le_of_norm_le_const hUG'
  rw [sub_zero, abs_of_pos hl0, Real.norm_eq_abs] at bP bB
  have eP : c.primPQ Q N l t z z' - c.primPUncQ Q N l t z z' =
      (N : ℝ)⁻¹ * ∫ s in (0 : ℝ)..l, ((1 - s / l) * Uf s - (1 - s / l) * G s) := by
    rw [intervalIntegral.integral_sub iU' iG', hUf, hG]
    simp only [AvgCtx.primPQ, AvgCtx.primPUncQ]
    ring
  have eB : c.primBQ Q N l t z z' - c.primBUncQ Q N l t z z' =
      ((N : ℝ) * l)⁻¹ * ∫ s in (0 : ℝ)..l, (Uf s - G s) := by
    rw [intervalIntegral.integral_sub iU iG, hUf, hG]
    simp only [AvgCtx.primBQ, AvgCtx.primBUncQ]
    ring
  rw [eP, eB, abs_mul, abs_mul, abs_of_pos (inv_pos.2 hNpos),
    abs_of_pos (inv_pos.2 (mul_pos hNpos hl0))]
  have e2 : l * (((N : ℝ) * l)⁻¹ * |∫ s in (0 : ℝ)..l, (Uf s - G s)|) =
      (N : ℝ)⁻¹ * |∫ s in (0 : ℝ)..l, (Uf s - G s)| := by
    field_simp
  rw [e2, ← mul_add]
  calc (N : ℝ)⁻¹ * (|∫ s in (0 : ℝ)..l, ((1 - s / l) * Uf s - (1 - s / l) * G s)| +
        |∫ s in (0 : ℝ)..l, (Uf s - G s)|) ≤ (N : ℝ)⁻¹ * (c₀ * l + c₀ * l) := by gcongr
    _ = 2 * c₀ * l / N := by field_simp; ring

/-- **`Π₂h_τ` is Lipschitz** (rev4 `projSecond_shell_lip`; leaf, risk M): for `μ_τ = g_τ dz` with
`g_τ, |∇g_τ| ≤ K ⟨v⟩^{-n}` (`n > 3`), `ψ` bounded by `Λ` and `Λ`-Lipschitz, and `|Q| ≤ A/r²`
supported in `B_{2r}`: `|Π₂h(a) - Π₂h(a')| ≤ C_p Λ A r |a - a'|`.
Informal proof (rev4 L(caps_centre_grad); rev3 L1140-1141): by `hQ_sub_first` under the integral,
`Π₂h(a) - Π₂h(a') = ∫ ⟨ψa - ψa', Q(a.1 - w.1)⟩ dμ + ∫ ⟨ψa' - ψw, Q(a.1 - w.1) - Q(a'.1 - w.1)⟩ dμ`;
the first is `≤ Λ |a - a'| C_m A r` (`capAux_shell_mass`); in the second substitute
`y = a.1 - x'` resp. `y = a'.1 - x'` (Fubini, translation invariance): it is
`∫ ⟨Q(y), Φ(a.1 - y) - Φ(a'.1 - y)⟩ dy` with `Φ(y) = ∫ (ψa' - ψ(y, v)) g_τ(y, v) dv`, which is
`3 Λ K ∫⟨v⟩^{-n}`-Lipschitz (mean value inequality for `g_τ(·, v)`, `ψ` Lipschitz), and
`∫ |Q| ≤ 8 |B_1| A r`. -/
theorem capAux_projSecond_lip {n : ℝ} (hn : 3 < n) {K : ℝ} :
    ∃ Cp : ℝ, 0 ≤ Cp ∧ ∀ (g : ℝ → Phase → ℝ) (τ : ℝ), (∀ z, g τ z ≤ K * angleBr z.2 ^ (-n)) →
      (∀ z, ‖fderiv ℝ (g τ) z‖ ≤ K * angleBr z.2 ^ (-n)) → Differentiable ℝ (g τ) →
      (∀ z, 0 ≤ g τ z) → IsProbabilityMeasure (vlasovMeasure g τ) →
      ∀ (ψ : Phase → Pos) (Λ : ℝ), Continuous ψ → (∀ z, ‖ψ z‖ ≤ Λ) →
      (∀ a b, ‖ψ a - ψ b‖ ≤ Λ * ‖a - b‖) →
      ∀ (Q : Pos → Pos) (A r : ℝ), 0 < r → 0 ≤ A → Continuous Q → (∀ x, ‖Q x‖ ≤ A / r ^ 2) →
      (∀ x, 2 * r < ‖x‖ → Q x = 0) → ∀ a a' : Phase,
        |projSecond (vlasovMeasure g τ) (hQ ψ Q) a - projSecond (vlasovMeasure g τ) (hQ ψ Q) a'| ≤
          Cp * Λ * A * r * ‖a - a'‖ := by
  sorry

/-- **Lipschitz bound of the centring part, generic form** (rev4 `caps_centre_grad`): only `Π₂h`
depends on the first variable (`UQ_sub_hQ_sub_first`), so if
`|Π₂h_{t+s}(w_s) - Π₂h_{t+s}(z_s)| ≤ δ` on `(0, l]` then the centring part `P - P_unc` moves by
`≤ δ l/N` from `z` to `w`. -/
theorem capCentreDiff_gen {c : AvgCtx} {t l δ : ℝ} {N : ℕ} (hN : 1 ≤ N) (hl0 : 0 < l)
    {Q : Pos → Pos} {z z' w : Phase}
    (iUw : IntervalIntegrable (fun s => c.Ukernel Q (t + s) (c.pathAt t s w) (c.pathAt t s z'))
      volume 0 l)
    (iGw : IntervalIntegrable (fun s => hQ (c.ψ (t + s)) Q (c.pathAt t s w) (c.pathAt t s z'))
      volume 0 l)
    (iUz : IntervalIntegrable (fun s => c.Ukernel Q (t + s) (c.pathAt t s z) (c.pathAt t s z'))
      volume 0 l)
    (iGz : IntervalIntegrable (fun s => hQ (c.ψ (t + s)) Q (c.pathAt t s z) (c.pathAt t s z'))
      volume 0 l)
    (hPi : ∀ s ∈ Set.uIoc (0 : ℝ) l,
      |projSecond (vlasovMeasure c.f (t + s)) (hQ (c.ψ (t + s)) Q) (c.pathAt t s w) -
        projSecond (vlasovMeasure c.f (t + s)) (hQ (c.ψ (t + s)) Q) (c.pathAt t s z)| ≤ δ) :
    |(c.primPQ Q N l t w z' - c.primPUncQ Q N l t w z') -
        (c.primPQ Q N l t z z' - c.primPUncQ Q N l t z z')| ≤ δ * l / N := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hw : ContinuousOn (fun s : ℝ => 1 - s / l) (Set.uIcc 0 l) := by fun_prop
  have e : (c.primPQ Q N l t w z' - c.primPUncQ Q N l t w z') -
      (c.primPQ Q N l t z z' - c.primPUncQ Q N l t z z') =
      (N : ℝ)⁻¹ * ∫ s in (0 : ℝ)..l,
        (((1 - s / l) * c.Ukernel Q (t + s) (c.pathAt t s w) (c.pathAt t s z') -
          (1 - s / l) * hQ (c.ψ (t + s)) Q (c.pathAt t s w) (c.pathAt t s z')) -
        ((1 - s / l) * c.Ukernel Q (t + s) (c.pathAt t s z) (c.pathAt t s z') -
          (1 - s / l) * hQ (c.ψ (t + s)) Q (c.pathAt t s z) (c.pathAt t s z'))) := by
    have a1 := iUw.continuousOn_mul hw
    have a2 := iGw.continuousOn_mul hw
    have a3 := iUz.continuousOn_mul hw
    have a4 := iGz.continuousOn_mul hw
    rw [intervalIntegral.integral_sub (a1.sub a2) (a3.sub a4),
      intervalIntegral.integral_sub a1 a2, intervalIntegral.integral_sub a3 a4]
    simp only [AvgCtx.primPQ, AvgCtx.primPUncQ]
    ring
  have hpt : ∀ s ∈ Set.uIoc (0 : ℝ) l,
      ‖((1 - s / l) * c.Ukernel Q (t + s) (c.pathAt t s w) (c.pathAt t s z') -
          (1 - s / l) * hQ (c.ψ (t + s)) Q (c.pathAt t s w) (c.pathAt t s z')) -
        ((1 - s / l) * c.Ukernel Q (t + s) (c.pathAt t s z) (c.pathAt t s z') -
          (1 - s / l) * hQ (c.ψ (t + s)) Q (c.pathAt t s z) (c.pathAt t s z'))‖ ≤ δ := by
    intro s hs
    have h1 := hPi s hs
    rw [Set.uIoc_of_le hl0.le] at hs
    have hcoef : |1 - s / l| ≤ 1 := by
      rw [abs_le]
      have : s / l ≤ 1 := (div_le_one hl0).2 hs.2
      have : 0 ≤ s / l := div_nonneg hs.1.le hl0.le
      constructor <;> linarith
    have ealg : ((1 - s / l) * c.Ukernel Q (t + s) (c.pathAt t s w) (c.pathAt t s z') -
          (1 - s / l) * hQ (c.ψ (t + s)) Q (c.pathAt t s w) (c.pathAt t s z')) -
        ((1 - s / l) * c.Ukernel Q (t + s) (c.pathAt t s z) (c.pathAt t s z') -
          (1 - s / l) * hQ (c.ψ (t + s)) Q (c.pathAt t s z) (c.pathAt t s z')) =
        (1 - s / l) * -(projSecond (vlasovMeasure c.f (t + s)) (hQ (c.ψ (t + s)) Q)
          (c.pathAt t s w) -
          projSecond (vlasovMeasure c.f (t + s)) (hQ (c.ψ (t + s)) Q) (c.pathAt t s z)) := by
      simp only [AvgCtx.Ukernel]
      rw [← UQ_sub_hQ_sub_first]
      ring
    rw [ealg, norm_mul, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs]
    calc |1 - s / l| * |_| ≤ 1 * δ := mul_le_mul hcoef h1 (abs_nonneg _) zero_le_one
      _ = δ := one_mul δ
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [sub_zero, abs_of_pos hl0, Real.norm_eq_abs] at hb
  rw [e, abs_mul, abs_of_pos (inv_pos.2 hNpos)]
  calc (N : ℝ)⁻¹ * |_| ≤ (N : ℝ)⁻¹ * (δ * l) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = δ * l / N := by ring

/-- The difference of two gradients is bounded by a local Lipschitz constant of the difference of
the functions, provided the difference is differentiable (if one function is not differentiable,
neither is the other, and both gradients vanish). -/
theorem cap_gradient_sub_norm_le {F G : Pos → ℝ} {x₀ : Pos} {M : ℝ} (hM : 0 ≤ M)
    (hD : DifferentiableAt ℝ (fun x => F x - G x) x₀)
    (hlip : ∀ᶠ x in nhds x₀, ‖(F x - G x) - (F x₀ - G x₀)‖ ≤ M * ‖x - x₀‖) :
    ‖gradient F x₀ - gradient G x₀‖ ≤ M := by
  by_cases hG : DifferentiableAt ℝ G x₀
  · have hF : DifferentiableAt ℝ F x₀ := by
      have h := hD.add hG
      rwa [show ((fun x => F x - G x) + G) = F from funext fun x => by simp] at h
    have e : gradient F x₀ - gradient G x₀ = gradient (fun x => F x - G x) x₀ := by
      unfold gradient
      rw [show (fun x => F x - G x) = F - G from rfl, fderiv_sub hF hG, map_sub]
    rw [e]
    exact norm_gradient_le_of_lip hM hlip
  · have hF : ¬DifferentiableAt ℝ F x₀ := by
      intro hF
      apply hG
      have h := hF.sub hD
      rwa [show (F - fun x => F x - G x) = G from funext fun x => by simp] at h
    rw [gradient_eq_zero_of_not_differentiableAt hG, gradient_eq_zero_of_not_differentiableAt hF,
      sub_zero, norm_zero]
    exact hM

end CoulombCutoff
