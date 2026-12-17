module

public import CoulombCutoff.Long.S5Paths.Group
public import CoulombCutoff.Long.S4Pair.LipPre
public import CoulombCutoff.Infra.Potential.LocalIntegrability

/-!
# rev3 §5.2: auxiliary facts for the far field (node B.5.2)

Auxiliary lemmas for `far_field_kernel` (rev3 L1597-1598): the radial tail integral
`∫_{|z| ≥ a} |z|^{-4} dz = 4π/a`, the pointwise bound `|K_ε(z)| ≤ 4 max(1,|C₀|) |z|^{-2}`, the
uniform bound on the spatial density of the reference density on `[0, T]` (from
`referenceDensity_bounds`, `vp_bounds_long` and the displacement of the characteristics from the free
flow), and the convolution bound `∫ A(x - y) ρ(y) dy ≤ ‖ρ‖_∞ ∫ h`.

Differs from the paper: the bounded spatial density of `g_t` is derived here from `g_t ≤ C W_t`.

Main declarations: `tail4`, `integral_tail4`, `angleBr_rpow_le`, `farAux_density_le`,
`farAux_conv_le`, `markov_time_set`, `exp_neg_rpow_le`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Metric



/-- The radial tail `|z|^{-4} 1_{|z| ≥ a}`. -/
noncomputable def tail4 (a : ℝ) (z : Pos) : ℝ := (Set.Ici a).indicator (fun y : ℝ => y ^ (-(4 : ℝ))) ‖z‖

/-- The radial reduction of `tail4`. -/
theorem tail4_eq (a : ℝ) (ha : 0 < a) :
    (fun y : ℝ => y ^ (Module.finrank ℝ Pos - 1) • (Set.Ici a).indicator (fun y : ℝ => y ^ (-(4 : ℝ))) y)
      = (Set.Ici a).indicator (fun y : ℝ => y ^ (-(2 : ℝ))) := by
  funext y
  rw [finrank_euclideanSpace_fin]
  by_cases hy : a ≤ y
  · have hy0 : 0 < y := ha.trans_le hy
    simp only [Set.indicator, Set.mem_Ici, hy, ite_true, smul_eq_mul]
    rw [show (3 - 1 : ℕ) = 2 by rfl, ← Real.rpow_natCast, ← Real.rpow_add hy0]
    norm_num
  · simp [Set.indicator, hy]

/-- `tail4 a` is integrable for `a > 0`. -/
theorem integrable_tail4 {a : ℝ} (ha : 0 < a) : Integrable (tail4 a) := by
  unfold tail4
  rw [integrable_fun_norm_addHaar (volume : Measure Pos), tail4_eq a ha]
  rw [IntegrableOn, integrable_indicator_iff measurableSet_Ici, IntegrableOn, Measure.restrict_restrict measurableSet_Ici]
  have : Set.Ici a ∩ Set.Ioi 0 = Set.Ici a := Set.inter_eq_left.2 (fun y hy => ha.trans_le hy)
  rw [this]
  exact (integrableOn_Ici_iff_integrableOn_Ioi).2 (integrableOn_Ioi_rpow_of_lt (by norm_num) ha)

/-- `∫ tail4 a = 4π/a`. -/
theorem integral_tail4 {a : ℝ} (ha : 0 < a) : ∫ z : Pos, tail4 a z = 4 * Real.pi / a := by
  unfold tail4
  rw [integral_fun_norm_addHaar (volume : Measure Pos), tail4_eq a ha]
  have h4 : (volume : Measure Pos).real (ball 0 1) = 4 * Real.pi / 3 := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_three]
    simp [ENNReal.toReal_ofReal (show 0 ≤ Real.pi * 4 / 3 by positivity)]
    ring
  have h5 : ∫ y in Set.Ioi (0 : ℝ), (Set.Ici a).indicator (fun y : ℝ => y ^ (-(2 : ℝ))) y
      = 1 / a := by
    rw [← integral_indicator measurableSet_Ioi]
    have : (Set.Ioi (0:ℝ)).indicator ((Set.Ici a).indicator fun y : ℝ => y ^ (-(2 : ℝ)))
        = (Set.Ici a).indicator fun y : ℝ => y ^ (-(2 : ℝ)) := by
      funext y
      by_cases hy : a ≤ y
      · simp [Set.indicator, hy, ha.trans_le hy]
      · simp [Set.indicator, hy]
    rw [this, integral_indicator measurableSet_Ici, Measure.restrict_congr_set Ioi_ae_eq_Ici.symm,
      integral_Ioi_rpow_of_lt (by norm_num) ha]
    rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
    field_simp
  rw [h5, h4]
  simp only [finrank_euclideanSpace_fin, nsmul_eq_mul, smul_eq_mul]
  push_cast
  field_simp



theorem angleBr_rpow_le {n : ℝ} (hn : 0 ≤ n) {D : ℝ} (v w : Pos) (h : ‖v - w‖ ≤ D) :
    angleBr w ^ (-n) ≤ Real.sqrt (2 + 2 * D ^ 2) ^ n * angleBr v ^ (-n) := by
  have hD : 0 ≤ D := (norm_nonneg _).trans h
  set s := Real.sqrt (2 + 2 * D ^ 2) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hw0 : 0 < angleBr w := Real.sqrt_pos.2 (by positivity)
  have hv0 : 0 < angleBr v := Real.sqrt_pos.2 (by positivity)
  have key : angleBr v ≤ s * angleBr w := by
    unfold angleBr
    rw [hs, ← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    have h1 : ‖v‖ ≤ ‖w‖ + D := by
      have := norm_le_norm_add_norm_sub' v w
      linarith
    have h2 : ‖v‖ ^ 2 ≤ 2 * ‖w‖ ^ 2 + 2 * D ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg v) h1 2
      nlinarith [sq_nonneg (‖w‖ - D)]
    nlinarith [sq_nonneg ‖w‖, sq_nonneg D, mul_nonneg (sq_nonneg D) (sq_nonneg ‖w‖)]
  have h3 : angleBr v / s ≤ angleBr w := by rw [div_le_iff₀ hs0]; linarith
  calc angleBr w ^ (-n) ≤ (angleBr v / s) ^ (-n) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) h3 (by linarith)
    _ = s ^ n * angleBr v ^ (-n) := by
        rw [Real.div_rpow hv0.le hs0.le, Real.rpow_neg hv0.le, Real.rpow_neg hs0.le]
        field_simp


/-- The spatial density of the reference density is bounded on `[0,T]`, uniformly in `f, φ, N`. -/
theorem farAux_density_le {ω T β c C₀ κ : ℝ} {χ : ℝ → ℝ} {W : Phase → ℝ} {n : ℝ}
    {fin ϕ : Phase → ℝ} {Cg : ℝ} (hP : PairDatum ω T β c C₀ κ χ W n fin ϕ Cg) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (N : ℕ) (Kε : Pos → Pos),
      PairSol ω T β c C₀ fin f φ N Kε → ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x,
        0 ≤ spatialDensity (referenceDensity ϕ Cg W fin φ N) t x ∧
        spatialDensity (referenceDensity ϕ Cg W fin φ N) t x ≤ R := by
  obtain ⟨Cb, α, hCb⟩ := vp_bounds_long ω hP.ω_mem T hP.T_pos W n fin hP.datum
  obtain ⟨Cr, Cσ, Csα, hRD⟩ := referenceDensity_bounds hP.ω_mem hP.T_pos hP.datum hP.mollifier
    hP.moll_const
  obtain ⟨CW, hCW⟩ := hP.datum.W_decay
  have hn0 : 0 ≤ n := by linarith [hP.datum.n_gt]
  have hT := hP.T_pos
  set Cb' := |Cb| with hCb'
  set D : ℝ := Cb' * (T + 1 - -1) * T with hD
  have hD0 : 0 ≤ D := mul_nonneg (mul_nonneg (abs_nonneg _) (by linarith)) hT.le
  set I : ℝ := ∫ v : Pos, angleBr v ^ (-n) with hI
  have hint := vpLong_integrable_angleBr_rpow_neg hP.datum.n_gt
  have hI0 : 0 ≤ I := integral_nonneg fun v => Real.rpow_nonneg (Real.sqrt_nonneg _) _
  refine ⟨|Cr| * (|CW| * (Real.sqrt (2 + 2 * D ^ 2) ^ n * I)), by positivity, ?_⟩
  intro f φ N Kε hS t ht x
  have hB := hCb f hS.sol hS.init φ hS.char
  obtain ⟨-, -, hbt⟩ := hRD f hS.sol hS.init φ hS.char N hS.two_le
  obtain ⟨-, hpos, -, -, -, -, hb, -⟩ := hbt t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hgpos : ∀ v : Pos, 0 ≤ referenceDensity ϕ Cg W fin φ N t (x, v) := fun v => (hpos _).le
  refine ⟨integral_nonneg hgpos, ?_⟩
  unfold spatialDensity
  have hdisp : ∀ v : Pos, ‖v - (φ 0 t (x, v)).2‖ ≤ D := by
    intro v
    have hE : ∀ τ ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ y, ‖selfField ω f τ y‖ ≤ Cb' := fun τ hτ y =>
      (hB.field_le τ hτ y).trans (le_abs_self _)
    have h := vpLong_char_free_dist_le hS.char hE (abs_nonneg _) (by linarith)
      (a := -1) (b := T + 1) (t := t) ⟨by linarith, by linarith⟩
      ⟨by linarith [ht.1], by linarith [ht.2]⟩ (x, v)
    have h2 : ‖(φ 0 t (x, v)).2 - v‖ ≤ ‖φ 0 t (x, v) - (x - t • v, v)‖ := by
      have := norm_snd_le (φ 0 t (x, v) - (x - t • v, v))
      simpa using this
    rw [norm_sub_rev]
    refine h2.trans (h.trans ?_)
    rw [hD]
    have : |t| ≤ T := abs_le.2 ⟨by linarith [ht.1], ht.2⟩
    exact mul_le_mul_of_nonneg_left this (mul_nonneg (abs_nonneg _) (by linarith))
  have hle : ∀ v : Pos, referenceDensity ϕ Cg W fin φ N t (x, v) ≤
      |Cr| * (|CW| * (Real.sqrt (2 + 2 * D ^ 2) ^ n * angleBr v ^ (-n))) := by
    intro v
    have h1 := hb (x, v)
    have h2 : ‖fderiv ℝ (referenceDensity ϕ Cg W fin φ N t) (x, v)‖ +
        referenceDensity ϕ Cg W fin φ N t (x, v) *
          ‖score (referenceDensity ϕ Cg W fin φ N) t (x, v)‖ ^ 2 ≥ 0 := by
      have := hpos (x, v); positivity
    have h3 : referenceDensity ϕ Cg W fin φ N t (x, v) ≤
        Cr * transportedWeight W φ t (x, v) := by linarith
    have hW := hCW (φ 0 t (x, v))
    have hpe := angleBr_rpow_le hn0 v (φ 0 t (x, v)).2 (hdisp v)
    have hWn : transportedWeight W φ t (x, v) ≤
        |CW| * (Real.sqrt (2 + 2 * D ^ 2) ^ n * angleBr v ^ (-n)) := by
      unfold transportedWeight
      refine hW.trans ?_
      have : Real.sqrt (1 + ‖(φ 0 t (x, v)).2‖ ^ 2) ^ (-n) = angleBr (φ 0 t (x, v)).2 ^ (-n) := rfl
      rw [this]
      calc CW * angleBr (φ 0 t (x, v)).2 ^ (-n) ≤ |CW| * angleBr (φ 0 t (x, v)).2 ^ (-n) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
        _ ≤ _ := mul_le_mul_of_nonneg_left hpe (abs_nonneg _)
    calc _ ≤ Cr * transportedWeight W φ t (x, v) := h3
      _ ≤ |Cr| * transportedWeight W φ t (x, v) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (hP.datum.W_pos _).le
      _ ≤ _ := mul_le_mul_of_nonneg_left hWn (abs_nonneg _)
  calc ∫ v, referenceDensity ϕ Cg W fin φ N t (x, v)
      ≤ ∫ v : Pos, |Cr| * (|CW| * (Real.sqrt (2 + 2 * D ^ 2) ^ n * angleBr v ^ (-n))) :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall hgpos)
          ((hint.const_mul _).const_mul _ |>.const_mul _) (Filter.Eventually.of_forall hle)
    _ = _ := by
        rw [integral_const_mul, integral_const_mul, integral_const_mul]


/-- Convolution bound: `∫ A(x - y) ρ(y) dy ≤ R ∫ h` for `0 ≤ A ≤ h` integrable and `0 ≤ ρ ≤ R`. -/
theorem farAux_conv_le {h A : Pos → ℝ} (hint : Integrable h) (hA0 : ∀ z, 0 ≤ A z)
    (hAh : ∀ z, A z ≤ h z) {ρ : Pos → ℝ} {R : ℝ} (hρ0 : ∀ y, 0 ≤ ρ y) (hρ : ∀ y, ρ y ≤ R)
    (x : Pos) : ∫ y, A (x - y) * ρ y ≤ R * ∫ z, h z := by
  have h1 : ∫ y, A (x - y) * ρ y ≤ ∫ y, R * h (x - y) :=
    integral_mono_of_nonneg (Filter.Eventually.of_forall fun y => mul_nonneg (hA0 _) (hρ0 y))
      ((hint.comp_sub_left x).const_mul R)
      (Filter.Eventually.of_forall fun y => by
        have := mul_le_mul (hAh (x - y)) (hρ y) (hρ0 y) ((hA0 _).trans (hAh _))
        linarith)
  rw [integral_const_mul, integral_sub_left_eq_self (fun z => h z) volume x] at h1
  exact h1



/-- Fubini and Markov for exceptional times: if every time slice of the measurable set `S` has
`μ`-measure `≤ q`, then `μ{ω | length of the slice of S at ω > M} ≤ T q / M`. -/
theorem markov_time_set {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ] {T q : ℝ}
    (S : Set (ℝ × Ω)) (hS : MeasurableSet S) (hT : 0 ≤ T)
    (h : ∀ s ∈ Set.Icc (0 : ℝ) T, μ {ω | (s, ω) ∈ S} ≤ ENNReal.ofReal q) {M : ℝ} (hM : 0 < M) :
    μ {ω | M < (volume {s ∈ Set.Icc (0 : ℝ) T | (s, ω) ∈ S}).toReal} ≤
      ENNReal.ofReal (T * q / M) := by
  set S' : Set (ℝ × Ω) := S ∩ (Set.Icc (0 : ℝ) T ×ˢ Set.univ) with hS'
  have hmeasS : MeasurableSet S' := hS.inter (measurableSet_Icc.prod MeasurableSet.univ)
  set A : Ω → ENNReal := fun ω => volume ((fun s : ℝ => (s, ω)) ⁻¹' S') with hA
  have hAeq : ∀ ω, A ω = volume {s ∈ Set.Icc (0 : ℝ) T | (s, ω) ∈ S} := by
    intro ω; simp only [hA, hS']; congr 1; ext s; simp [and_comm]
  have hAmeas : Measurable A := measurable_measure_prodMk_right hmeasS
  have hint : ∫⁻ ω, A ω ∂μ ≤ ENNReal.ofReal (T * q) := by
    have h1 : ∫⁻ ω, A ω ∂μ = (volume.prod μ) S' := by
      rw [Measure.prod_apply_symm hmeasS]
    rw [h1, Measure.prod_apply hmeasS]
    have h2 : ∀ s : ℝ, μ (Prod.mk s ⁻¹' S') ≤ (Set.Icc (0 : ℝ) T).indicator
        (fun _ => ENNReal.ofReal q) s := by
      intro s
      by_cases hs : s ∈ Set.Icc (0 : ℝ) T
      · rw [Set.indicator_of_mem hs]
        refine le_trans (measure_mono ?_) (h s hs)
        intro ω hω; exact hω.1
      · rw [Set.indicator_of_notMem hs]
        have : Prod.mk s ⁻¹' S' = ∅ := by
          ext ω; simp only [hS', Set.mem_preimage, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ,
            and_true, Set.mem_empty_iff_false, iff_false]
          intro hh; exact hs hh.2
        rw [this]; simp
    refine (lintegral_mono h2).trans ?_
    rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc, sub_zero, mul_comm,
      ENNReal.ofReal_mul hT]
  have hAfin : ∀ ω, A ω ≠ ⊤ := by
    intro ω
    rw [hAeq]
    refine ne_top_of_le_ne_top (by simp : volume (Set.Icc (0 : ℝ) T) ≠ ⊤) (measure_mono ?_)
    intro s hs; exact hs.1
  have hset : {ω | M < (volume {s ∈ Set.Icc (0 : ℝ) T | (s, ω) ∈ S}).toReal} ⊆
      {ω | ENNReal.ofReal M ≤ A ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [← hAeq] at hω
    rw [← ENNReal.ofReal_toReal (hAfin ω)]
    exact ENNReal.ofReal_le_ofReal hω.le
  refine (measure_mono hset).trans ?_
  refine (meas_ge_le_lintegral_div hAmeas.aemeasurable (by simpa using hM) ENNReal.ofReal_ne_top).trans ?_
  rw [ENNReal.ofReal_div_of_pos hM]
  gcongr


/-- `exp(-c N^a) ≤ C N^{-D}` for `a, c > 0` (stretched exponential beats every power). -/
theorem exp_neg_rpow_le {a c D : ℝ} (ha : 0 < a) (hc : 0 < c) (_hD : 0 < D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N → Real.exp (-(c * (N : ℝ) ^ a)) ≤ C * (N : ℝ) ^ (-D) := by
  obtain ⟨k, hk⟩ := exists_nat_ge (D / a)
  refine ⟨(k.factorial : ℝ) / c ^ k, by positivity, fun N hN => ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  set x : ℝ := c * (N : ℝ) ^ a with hx
  have hx0 : 0 < x := by positivity
  have h1 := Real.pow_div_factorial_le_exp x hx0.le k
  have h2 : (N : ℝ) ^ D ≤ (N : ℝ) ^ (a * k) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by
      have := (div_le_iff₀ ha).1 hk; linarith)
  have h3 : x ^ k = c ^ k * (N : ℝ) ^ (a * k) := by
    rw [hx, mul_pow, ← Real.rpow_mul_natCast hN0.le]
  rw [Real.exp_neg, Real.rpow_neg hN0.le]
  have hfac : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  have hexp : 0 < Real.exp x := Real.exp_pos x
  rw [inv_le_comm₀ hexp (by positivity)]
  rw [h3] at h1
  calc ((k.factorial : ℝ) / c ^ k * ((N : ℝ) ^ D)⁻¹)⁻¹ = c ^ k * (N : ℝ) ^ D / k.factorial := by
        field_simp
    _ ≤ c ^ k * (N : ℝ) ^ (a * k) / k.factorial := by gcongr
    _ ≤ Real.exp x := h1
end CoulombCutoff
