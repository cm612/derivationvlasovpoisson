module

public import VPFPChaos.Stops.Relabel

/-! # Common tools of the exit estimates (Section 5 of the STOPS blueprint)

Shared by `exit_clock`, `exit_V`, `exit_M`, `exit_Q`:

* the set `𝒜_k` is invariant under common translations of the positions (`Aset_translate`);
* for a translation-invariant measurable `h`, the expectation `E[h ∘ ι]` may be computed with `h`
  replaced by `h · 1_{𝒜_k}` (`E_indicator_Aset`), because the law of the first `k` particles is
  carried by `𝒜_k` for `t ≤ T` (`mu_supported`). This is what lets `dual_free_bound`, which needs
  `h = 0` off a subset of `𝒜_k`, be applied to a general `h`. -/

@[expose] public section

open VPFPChaos VPFPChaos.Hierarchy VPFPChaos.Dynkin CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
open Classical

namespace VPFPChaos.Stops

variable {I : Interaction}

/-- The set `𝒜_k` is invariant under a common translation of all positions. -/
theorem Aset_translate (ε : ℝ) (G : Geometry) (N : ℕ) (A : ℝ) (k : ℕ) (a : Pos)
    (z : Fin k → Phase) :
    translate a z ∈ Aset ε G N A k ↔ z ∈ Aset ε G N A k := by
  simp only [Aset, Set.mem_setOf_eq, translate, rd_add_common]

/-- The indicator of `𝒜_k` of a translation-invariant function is translation-invariant. -/
theorem indicator_Aset_translate (ε : ℝ) (G : Geometry) (N : ℕ) (A : ℝ) (k : ℕ)
    {h : (Fin k → Phase) → ℝ≥0∞} (hinv : ∀ a z, h (translate a z) = h z) (a : Pos)
    (z : Fin k → Phase) :
    (Aset ε G N A k).indicator h (translate a z) = (Aset ε G N A k).indicator h z := by
  by_cases hz : z ∈ Aset ε G N A k
  · rw [Set.indicator_of_mem ((Aset_translate ε G N A k a z).2 hz),
      Set.indicator_of_mem hz, hinv]
  · rw [Set.indicator_of_notMem (fun h' => hz ((Aset_translate ε G N A k a z).1 h')),
      Set.indicator_of_notMem hz]

/-- **Restriction to `𝒜_k`.** For a measurable translation-invariant `h` and an injective label
map `ι`, `E[h ∘ ι] = E[(1_{𝒜_k} h) ∘ ι]` for `t ≤ T`: the law of the first `k` particles
is carried by `𝒜_k`. -/
theorem E_indicator_Aset (D : ExitData I) {k : ℕ} (hk : 0 < k) (ι : Fin k → Fin D.N)
    (hι : Function.Injective ι) {t : ℝ≥0} (ht : t ≤ D.T)
    {h : (Fin k → Phase) → ℝ≥0∞} (hm : Measurable h) (hinv : ∀ a z, h (translate a z) = h z) :
    D.E t (fun z => h (fun l => z (ι l))) =
      D.E t (fun z => (Aset I.ε I.geom D.N D.A k).indicator h (fun l => z (ι l))) := by
  have hkN : k ≤ D.N := by
    simpa using Fintype.card_le_of_injective ι hι
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair (Fin.castLE hkN) ι (Fin.castLE_injective hkN) hι
  have hm' : Measurable ((Aset I.ε I.geom D.N D.A k).indicator h) :=
    hm.indicator (measurableSet_Aset _ _ _ _ _)
  have hinv' : ∀ a z, (Aset I.ε I.geom D.N D.A k).indicator h (translate a z) =
      (Aset I.ε I.geom D.N D.A k).indicator h z :=
    indicator_Aset_translate _ _ _ _ _ hinv
  rw [E_relabel D hk hkN ι π hπ hm hinv, E_relabel D hk hkN ι π hπ hm' hinv', ← E_eq_mu D hkN t hm,
    ← E_eq_mu D hkN t hm']
  -- the two integrals against `D.mu` agree since `D.mu` is carried by `𝒜_k`
  have hae : ∀ᵐ z ∂(D.mu hkN t), z ∈ Aset I.ε I.geom D.N D.A k := by
    rw [ae_iff]
    exact mu_supported D hkN ht
  refine lintegral_congr_ae ?_
  filter_upwards [hae] with z hz
  rw [Set.indicator_of_mem hz]

/-- The radial weight `|y|^{-p} 1_{|y| ≤ R}` on the position space (it vanishes at the origin). -/
noncomputable def radPow (p R : ℝ) (y : Pos) : ℝ≥0∞ :=
  if ‖y‖ ≤ R then ENNReal.ofReal (‖y‖ ^ (-p)) else 0

/-- The radial weight is measurable. -/
theorem measurable_radPow (p R : ℝ) : Measurable (radPow p R) := by
  unfold radPow
  refine Measurable.ite ?_ ?_ measurable_const
  · exact measurableSet_le measurable_norm measurable_const
  · exact ENNReal.measurable_ofReal.comp (measurable_norm.pow_const _)

/-- The radial weight `|y|^{-p} 1_{|y| ≤ 1}` has finite integral for `p < 3`. -/
theorem radPow_lintegral_lt_top {p : ℝ} (hp : p < 3) : ∫⁻ y, radPow p 1 y < ⊤ := by
  have hint : IntegrableOn (fun z : Pos => ‖z‖ ^ (-p)) (Metric.ball (0 : Pos) 2) volume := by
    apply integrableOn_ball_of_norm_le_rpow (α := p) (C := 1) (r := 2)
      (by rw [finrank_euclideanSpace_fin]; norm_num)
    · rw [finrank_euclideanSpace_fin]; exact_mod_cast hp
    · exact Filter.Eventually.of_forall fun z => by
        rw [one_mul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _)]
    · exact (measurable_norm.pow_const _).aestronglyMeasurable
  have hind : Integrable (fun z : Pos => (Metric.ball (0 : Pos) 2).indicator (fun z => ‖z‖ ^ (-p)) z)
      volume := hint.integrable_indicator measurableSet_ball
  have hle : ∀ z : Pos, radPow p 1 z ≤
      ENNReal.ofReal ((Metric.ball (0 : Pos) 2).indicator (fun z => ‖z‖ ^ (-p)) z) := by
    intro z
    unfold radPow
    by_cases hz : ‖z‖ ≤ 1
    · have hb : z ∈ Metric.ball (0 : Pos) 2 := by rw [mem_ball_zero_iff]; linarith
      rw [if_pos hz, Set.indicator_of_mem hb]
    · rw [if_neg hz]; exact zero_le
  calc ∫⁻ y, radPow p 1 y ≤ ∫⁻ y, ENNReal.ofReal
          ((Metric.ball (0 : Pos) 2).indicator (fun z => ‖z‖ ^ (-p)) y) := lintegral_mono hle
    _ < ⊤ := hind.lintegral_lt_top

/-- **Scaling of the radial weight.** `∫ |y|^{-p} 1_{|y| ≤ R} dy = R^{3-p} ∫ |y|^{-p} 1_{|y| ≤ 1} dy`. -/
theorem radPow_lintegral_scale {p R : ℝ} (hR : 0 < R) :
    ∫⁻ y, radPow p R y = ENNReal.ofReal (R ^ (3 - p)) * ∫⁻ y, radPow p 1 y := by
  have hmap : Measure.map (fun y : Pos => R • y) (volume : Measure Pos) =
      ENNReal.ofReal |(R ^ 3)⁻¹| • (volume : Measure Pos) := by
    have h := Measure.map_addHaar_smul (μ := (volume : Measure Pos)) hR.ne'
    rw [finrank_euclideanSpace_fin] at h
    exact h
  have hpt : ∀ y : Pos, radPow p R (R • y) = ENNReal.ofReal (R ^ (-p)) * radPow p 1 y := by
    intro y
    unfold radPow
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR]
    by_cases hy : ‖y‖ ≤ 1
    · have hRy : R * ‖y‖ ≤ R := by nlinarith
      rw [if_pos hRy, if_pos hy, Real.mul_rpow hR.le (norm_nonneg y),
        ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _)]
    · have hRy : ¬ R * ‖y‖ ≤ R := fun h => hy (by nlinarith)
      rw [if_neg hRy, if_neg hy, mul_zero]
  have h1 : ∫⁻ y, radPow p R y ∂(Measure.map (fun y : Pos => R • y) (volume : Measure Pos)) =
      ∫⁻ y, radPow p R (R • y) :=
    lintegral_map (measurable_radPow p R) (measurable_const_smul R)
  rw [hmap, lintegral_smul_measure, smul_eq_mul] at h1
  simp only [hpt] at h1
  rw [lintegral_const_mul _ (measurable_radPow p 1)] at h1
  have hc : ENNReal.ofReal (R ^ 3) * ENNReal.ofReal |(R ^ 3)⁻¹| = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), abs_of_pos (by positivity),
      mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one]
  have hp : ENNReal.ofReal (R ^ 3) * ENNReal.ofReal (R ^ (-p)) = ENNReal.ofReal (R ^ (3 - p)) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [show (3 - p) = ((3 : ℕ) : ℝ) + (-p) by push_cast; ring, Real.rpow_add hR,
      Real.rpow_natCast]
  calc ∫⁻ y, radPow p R y
      = ENNReal.ofReal (R ^ 3) * (ENNReal.ofReal |(R ^ 3)⁻¹| * ∫⁻ y, radPow p R y) := by
        rw [← mul_assoc, hc, one_mul]
    _ = ENNReal.ofReal (R ^ 3) * (ENNReal.ofReal (R ^ (-p)) * ∫⁻ y, radPow p 1 y) := by rw [h1]
    _ = (ENNReal.ofReal (R ^ 3) * ENNReal.ofReal (R ^ (-p))) * ∫⁻ y, radPow p 1 y := by
        rw [mul_assoc]
    _ = ENNReal.ofReal (R ^ (3 - p)) * ∫⁻ y, radPow p 1 y := by rw [hp]

/-- The free weight factor `ω(x)^{-1/255}` is dominated by `exp(-‖x‖/255)`. -/
theorem omegaW_rpow_le (x : Pos) :
    omegaW x ^ (-(1 / 255 : ℝ)) ≤ Real.exp (-‖x‖ / 255) := by
  unfold omegaW
  rw [← Real.exp_mul]
  apply Real.exp_le_exp.2
  have hs : ‖x‖ ≤ Real.sqrt (1 + ‖x‖ ^ 2) := by
    have := Real.abs_le_sqrt (x := ‖x‖) (y := 1 + ‖x‖ ^ 2) (by nlinarith)
    rwa [abs_of_nonneg (norm_nonneg x)] at this
  linarith

/-- The lattice sum of `exp(-‖w - n‖/255)` is bounded uniformly in the shift `w`. -/
theorem lattice_weight_sum_le (w : Pos) :
    ∑' n : latticeSub, ENNReal.ofReal (Real.exp (-‖w - (n : Pos)‖ / 255)) ≤
      ENNReal.ofReal (Real.exp (2 / 255)) *
        ∑' n : latticeSub, ENNReal.ofReal (Real.exp (-‖(n : Pos)‖ / 255)) := by
  -- a lattice point `m` with `w - m` in the cell
  let m : Pos := WithLp.toLp 2 (fun i => ((⌊w i⌋ : ℤ) : ℝ))
  have hmi : ∀ i, m i = ((⌊w i⌋ : ℤ) : ℝ) := fun i => rfl
  have hm : m ∈ latticeSub := fun i => ⟨⌊w i⌋, hmi i⟩
  set c : Pos := w - m with hcdef
  have hc : ‖c‖ ≤ 2 := by
    apply Hierarchy.cell_norm_le
    rw [Hierarchy.cell_torus_eq]
    intro i
    have h1 : c i = Int.fract (w i) := by
      rw [hcdef, PiLp.sub_apply, hmi, Int.fract]
    rw [h1]
    exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  let e : latticeSub ≃ latticeSub := Equiv.subLeft (⟨m, hm⟩ : latticeSub)
  have hstep : ∀ n : latticeSub, ENNReal.ofReal (Real.exp (-‖w - (n : Pos)‖ / 255)) ≤
      ENNReal.ofReal (Real.exp (2 / 255)) *
        ENNReal.ofReal (Real.exp (-‖((e n : latticeSub) : Pos)‖ / 255)) := by
    intro n
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have he : ((e n : latticeSub) : Pos) = m - (n : Pos) := rfl
    rw [he]
    have htri : ‖m - (n : Pos)‖ ≤ ‖w - (n : Pos)‖ + ‖c‖ := by
      have : m - (n : Pos) = (w - (n : Pos)) - c := by rw [hcdef]; abel
      rw [this]
      exact norm_sub_le _ _
    linarith
  calc ∑' n : latticeSub, ENNReal.ofReal (Real.exp (-‖w - (n : Pos)‖ / 255))
      ≤ ∑' n : latticeSub, ENNReal.ofReal (Real.exp (2 / 255)) *
          ENNReal.ofReal (Real.exp (-‖((e n : latticeSub) : Pos)‖ / 255)) :=
        ENNReal.tsum_le_tsum (fun n => hstep n)
    _ = ENNReal.ofReal (Real.exp (2 / 255)) *
          ∑' n : latticeSub, ENNReal.ofReal (Real.exp (-‖((e n : latticeSub) : Pos)‖ / 255)) :=
        ENNReal.tsum_mul_left
    _ = ENNReal.ofReal (Real.exp (2 / 255)) *
          ∑' n : latticeSub, ENNReal.ofReal (Real.exp (-‖(n : Pos)‖ / 255)) := by
        rw [e.tsum_eq (fun n : latticeSub => ENNReal.ofReal (Real.exp (-‖(n : Pos)‖ / 255)))]

/-- The weight `ω(x)^{-1/255}` as an extended nonnegative real. -/
noncomputable def omegaWt (x : Pos) : ℝ≥0∞ :=
  ENNReal.ofReal (omegaW x ^ (-(1 / 255 : ℝ)))

theorem measurable_omegaWt : Measurable omegaWt := by
  unfold omegaWt omegaW
  exact ENNReal.measurable_ofReal.comp (by fun_prop)

theorem omegaWt_le (x : Pos) : omegaWt x ≤ ENNReal.ofReal (Real.exp (-‖x‖ / 255)) :=
  ENNReal.ofReal_le_ofReal (omegaW_rpow_le x)

theorem omegaWt_lintegral_lt_top : ∫⁻ x, omegaWt x < ⊤ :=
  lt_of_le_of_lt (lintegral_mono omegaWt_le) exp_integrable_lt_top

/-- **One-particle bound on the torus.** Integrating the last particle against the weight
`ω^{-1/255}`, the distance function `φ(rd)` gives a bound uniform in the other particle `x`. -/
theorem torus_one_particle (x : Pos) {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ y, φ (rd Geometry.torus x y) * omegaWt y ≤
      (ENNReal.ofReal (Real.exp (2 / 255)) *
        ∑' n : latticeSub, ENNReal.ofReal (Real.exp (-‖(n : Pos)‖ / 255))) * ∫⁻ z : Pos, φ ‖z‖ := by
  set C := ENNReal.ofReal (Real.exp (2 / 255)) *
    ∑' n : latticeSub, ENNReal.ofReal (Real.exp (-‖(n : Pos)‖ / 255)) with hC
  have hφn : ∀ n : latticeSub, Measurable (fun z : Pos => φ ‖z - (n : Pos)‖) :=
    fun n => hφ.comp (measurable_norm.comp
      (show Measurable (fun z : Pos => z - (n : Pos)) from measurable_id.sub_const _))
  have hωx : ∀ n : latticeSub, Measurable (fun z : Pos => omegaWt (x - z)) :=
    fun _ => measurable_omegaWt.comp (measurable_const.sub measurable_id)
  -- change variables `z = x - y`
  have hcv : ∫⁻ y, φ (rd Geometry.torus x y) * omegaWt y =
      ∫⁻ z, φ (Metric.infDist z Geometry.torus.periods) * omegaWt (x - z) := by
    have := lintegral_sub_left_eq_self (μ := (volume : Measure Pos))
      (fun z : Pos => φ (Metric.infDist z Geometry.torus.periods) * omegaWt (x - z)) x
    simp only [sub_sub_cancel] at this
    rw [← this]
    apply lintegral_congr
    intro y
    simp [rd]
  rw [hcv]
  -- pointwise: `φ(infDist z)` is dominated by the lattice sum of translates
  have hpt : ∀ z : Pos, φ (Metric.infDist z Geometry.torus.periods) * omegaWt (x - z) ≤
      ∑' n : latticeSub, φ ‖z - (n : Pos)‖ * omegaWt (x - z) := by
    intro z
    obtain ⟨p, hp, hpd⟩ := (isClosed_periods Geometry.torus).exists_infDist_eq_dist
      ⟨0, Geometry.zero_mem_periods _⟩ z
    have hpL : p ∈ latticeSub := hp
    have hle := ENNReal.le_tsum (f := fun n : latticeSub => φ ‖z - (n : Pos)‖ * omegaWt (x - z))
      ⟨p, hpL⟩
    have hdist : Metric.infDist z Geometry.torus.periods = ‖z - p‖ := by
      rw [hpd, dist_eq_norm]
    rw [hdist]
    exact hle
  calc ∫⁻ z, φ (Metric.infDist z Geometry.torus.periods) * omegaWt (x - z)
      ≤ ∫⁻ z, ∑' n : latticeSub, φ ‖z - (n : Pos)‖ * omegaWt (x - z) := lintegral_mono hpt
    _ = ∑' n : latticeSub, ∫⁻ z, φ ‖z - (n : Pos)‖ * omegaWt (x - z) :=
        lintegral_tsum fun n => ((hφn n).mul (hωx n)).aemeasurable
    _ = ∑' n : latticeSub, ∫⁻ u, φ ‖u‖ * omegaWt (x - (n : Pos) - u) := by
        apply tsum_congr
        intro n
        have key : ∀ z : Pos, φ ‖z - (n : Pos)‖ * omegaWt (x - z) =
            (fun u : Pos => φ ‖u‖ * omegaWt (x - (n : Pos) - u)) (z - (n : Pos)) := by
          intro z
          simp only
          rw [show x - (n : Pos) - (z - (n : Pos)) = x - z by abel]
        simp_rw [key]
        exact lintegral_sub_right_eq_self
          (fun u : Pos => φ ‖u‖ * omegaWt (x - (n : Pos) - u)) (n : Pos)
    _ = ∫⁻ u, ∑' n : latticeSub, φ ‖u‖ * omegaWt (x - (n : Pos) - u) := by
        apply (lintegral_tsum fun n => ?_).symm
        have hu : Measurable (fun u : Pos => omegaWt (x - (n : Pos) - u)) :=
          measurable_omegaWt.comp (show Measurable (fun u : Pos => x - (n : Pos) - u) from
            (measurable_const (a := x - (n : Pos))).sub measurable_id)
        exact ((hφ.comp (measurable_norm (α := Pos))).mul hu).aemeasurable
    _ = ∫⁻ u, φ ‖u‖ * ∑' n : latticeSub, omegaWt (x - (n : Pos) - u) := by
        simp_rw [ENNReal.tsum_mul_left]
    _ ≤ ∫⁻ u, φ ‖u‖ * C := by
        apply lintegral_mono
        intro u
        dsimp only
        gcongr
        calc ∑' n : latticeSub, omegaWt (x - (n : Pos) - u)
            ≤ ∑' n : latticeSub, ENNReal.ofReal (Real.exp (-‖(x - u) - (n : Pos)‖ / 255)) := by
              apply ENNReal.tsum_le_tsum
              intro n
              rw [show x - (n : Pos) - u = (x - u) - (n : Pos) by abel]
              exact omegaWt_le _
          _ ≤ C := lattice_weight_sum_le (x - u)
    _ = C * ∫⁻ z : Pos, φ ‖z‖ := by
        rw [lintegral_mul_const _ (show Measurable (fun u : Pos => φ ‖u‖) from hφ.comp measurable_norm),
          mul_comm]

/-- **One-particle bound on `ℝ³`.** -/
theorem whole_one_particle (x : Pos) {φ : ℝ → ℝ≥0∞} :
    ∫⁻ y : Pos, φ (rd Geometry.whole x y) = ∫⁻ z : Pos, φ ‖z‖ := by
  have h : ∀ y : Pos, rd Geometry.whole x y = ‖y - x‖ := by
    intro y
    rw [rd_whole_eq, dist_eq_norm]
  simp_rw [h]
  exact lintegral_sub_right_eq_self (fun z : Pos => φ ‖z‖) x

theorem omegaWt_ne_top (x : Pos) : omegaWt x ≠ ⊤ := ENNReal.ofReal_ne_top

/-- The pair weight of `omegaFac`: `ω(x_0)^{-1/255}` on `ℝ³`, and `ω(x_0)^{-1/255} ω(x_1)^{-1/255}`
on the torus. -/
noncomputable def pairWeight : Geometry → Pos → Pos → ℝ≥0∞
  | .whole, x0, _ => omegaWt x0
  | .torus, x0, x1 => omegaWt x0 * omegaWt x1

/-- The pair weight is at most the constant `1` on the whole space (and `C_L` on the torus); the
lattice constant `C_L` is at least `1`. -/
theorem one_le_latticeC : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (2 / 255)) *
    ∑' n : latticeSub, ENNReal.ofReal (Real.exp (-‖(n : Pos)‖ / 255)) := by
  have h0 : (1 : ℝ≥0∞) ≤ ∑' n : latticeSub, ENNReal.ofReal (Real.exp (-‖(n : Pos)‖ / 255)) := by
    refine le_trans (le_of_eq ?_) (ENNReal.le_tsum (0 : latticeSub))
    simp
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (2 / 255)) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by norm_num))
  exact le_trans h0 (le_mul_of_one_le_left zero_le h1)

/-- The weight `pairWeight` and the position density are measurable. -/
theorem measurable_pairWeight (G : Geometry) :
    Measurable (fun p : Pos × Pos => pairWeight G p.1 p.2) := by
  cases G
  · exact measurable_omegaWt.comp measurable_fst
  · exact (measurable_omegaWt.comp measurable_fst).mul (measurable_omegaWt.comp measurable_snd)

theorem measurable_rd_pair (G : Geometry) :
    Measurable (fun p : Pos × Pos => rd G p.1 p.2) :=
  (Metric.continuous_infDist_pt _).measurable.comp (measurable_fst.sub measurable_snd)

/-- **Pair integral over positions.** Integrating `φ(rd)` against the pair weight gives
`(∫ ω^{-1/255}) C_L ∫ φ(|z|)`, for both geometries. -/
theorem pair_position (G : Geometry) {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ p : Pos × Pos, φ (rd G p.1 p.2) * pairWeight G p.1 p.2 ≤
      ((∫⁻ x : Pos, omegaWt x) * (ENNReal.ofReal (Real.exp (2 / 255)) *
        ∑' n : latticeSub, ENNReal.ofReal (Real.exp (-‖(n : Pos)‖ / 255)))) *
        ∫⁻ z : Pos, φ ‖z‖ := by
  set C := ENNReal.ofReal (Real.exp (2 / 255)) *
    ∑' n : latticeSub, ENNReal.ofReal (Real.exp (-‖(n : Pos)‖ / 255)) with hC
  have hF : Measurable (fun p : Pos × Pos => φ (rd G p.1 p.2) * pairWeight G p.1 p.2) :=
    (hφ.comp (measurable_rd_pair G)).mul (measurable_pairWeight G)
  rw [Measure.volume_eq_prod, lintegral_prod _ hF.aemeasurable]
  cases G with
  | whole =>
    calc ∫⁻ x0 : Pos, ∫⁻ x1 : Pos, φ (rd Geometry.whole x0 x1) * pairWeight Geometry.whole x0 x1
        = ∫⁻ x0 : Pos, omegaWt x0 * ∫⁻ z : Pos, φ ‖z‖ := by
          apply lintegral_congr
          intro x0
          simp only [pairWeight]
          rw [lintegral_mul_const' _ _ (omegaWt_ne_top x0), whole_one_particle x0, mul_comm]
      _ = (∫⁻ x : Pos, omegaWt x) * ∫⁻ z : Pos, φ ‖z‖ :=
          lintegral_mul_const _ measurable_omegaWt
      _ ≤ (∫⁻ x : Pos, omegaWt x) * (C * ∫⁻ z : Pos, φ ‖z‖) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_left zero_le one_le_latticeC) zero_le
      _ = ((∫⁻ x : Pos, omegaWt x) * C) * ∫⁻ z : Pos, φ ‖z‖ := by ring
  | torus =>
    calc ∫⁻ x0 : Pos, ∫⁻ x1 : Pos, φ (rd Geometry.torus x0 x1) * pairWeight Geometry.torus x0 x1
        ≤ ∫⁻ x0 : Pos, omegaWt x0 * (C * ∫⁻ z : Pos, φ ‖z‖) := by
          apply lintegral_mono
          intro x0
          have hmeas : Measurable (fun x1 : Pos => φ (rd Geometry.torus x0 x1) * omegaWt x1) :=
            (hφ.comp ((measurable_rd_pair Geometry.torus).comp (measurable_const.prodMk measurable_id))).mul
              measurable_omegaWt
          calc ∫⁻ x1 : Pos, φ (rd Geometry.torus x0 x1) * pairWeight Geometry.torus x0 x1
              = omegaWt x0 * ∫⁻ x1 : Pos, φ (rd Geometry.torus x0 x1) * omegaWt x1 := by
                rw [← lintegral_const_mul _ hmeas]
                apply lintegral_congr
                intro x1
                simp only [pairWeight]
                ring
            _ ≤ omegaWt x0 * (C * ∫⁻ z : Pos, φ ‖z‖) :=
                mul_le_mul_of_nonneg_left (torus_one_particle x0 hφ) zero_le
      _ = (∫⁻ x : Pos, omegaWt x) * (C * ∫⁻ z : Pos, φ ‖z‖) :=
          lintegral_mul_const _ measurable_omegaWt
      _ = ((∫⁻ x : Pos, omegaWt x) * C) * ∫⁻ z : Pos, φ ‖z‖ := by ring

/-- The Gaussian velocity factor `exp(-(l0/510)|v|²)` of one particle. -/
noncomputable def qv (l0 : ℝ) (v : Pos) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(l0 / 510) * ‖v‖ ^ 2))

theorem measurable_qv (l0 : ℝ) : Measurable (qv l0) := by
  unfold qv
  exact ENNReal.measurable_ofReal.comp (by fun_prop)

/-- The Gaussian velocity integral is finite. -/
theorem qv_lintegral_lt_top {l0 : ℝ} (hl0 : 0 < l0) : ∫⁻ u : Pos, qv l0 u < ⊤ := by
  unfold qv
  exact gauss_lintegral_lt_top (l0 / 510) (by positivity)

/-- The position part of `freeW` for two particles is the pair weight. -/
theorem omegaFac_rpow_eq (G : Geometry) (hk : 0 < 2) (w : Fin 2 → Phase) :
    ENNReal.ofReal (omegaFac G hk w ^ (-(1 / 255 : ℝ))) = pairWeight G (w 0).1 (w 1).1 := by
  cases G with
  | whole =>
    unfold omegaFac
    rw [if_pos rfl]
    rfl
  | torus =>
    have h1 : omegaFac Geometry.torus hk w = omegaW (w 0).1 * omegaW (w 1).1 := by
      unfold omegaFac
      rw [if_neg (by decide), Fin.prod_univ_two]
    have hp : ∀ x : Pos, 0 < omegaW x := fun x => Real.exp_pos _
    rw [h1, Real.mul_rpow (hp _).le (hp _).le, ENNReal.ofReal_mul
      (Real.rpow_nonneg (hp _).le _)]
    rfl

/-- **Free weight of a pair.** `ofReal(freeW) = pairWeight · qv(v_0) · qv(v_1)`. -/
theorem ofReal_freeW (G : Geometry) (l0 : ℝ) (hk : 0 < 2) (w : Fin 2 → Phase) :
    ENNReal.ofReal (freeW G l0 hk w) =
      pairWeight G (w 0).1 (w 1).1 * (qv l0 (w 0).2 * qv l0 (w 1).2) := by
  have hexp : -(l0 / 2) * ∑ i, ‖(w i).2‖ ^ 2 / 255 =
      -(l0 / 510) * ‖(w 0).2‖ ^ 2 + -(l0 / 510) * ‖(w 1).2‖ ^ 2 := by
    rw [Fin.sum_univ_two]
    ring
  have ha : 0 ≤ omegaFac G hk w ^ (-(1 / 255 : ℝ)) :=
    Real.rpow_nonneg (omegaFac_pos G hk w).le _
  rw [← omegaFac_rpow_eq G hk w]
  unfold freeW qv
  rw [hexp, Real.exp_add, ENNReal.ofReal_mul ha, ENNReal.ofReal_mul (Real.exp_pos _).le]

/-- **Free weight integral for a pair.** The position integral is the pair estimate
`pair_position`; the velocities factor into two Gaussian integrals. -/
theorem pair_free_integral (G : Geometry) {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) (l0 : ℝ)
    (hl0 : 0 < l0) (hk : 0 < 2) :
    ∫⁻ w : Fin 2 → Phase, φ (rd G (w 0).1 (w 1).1) * ENNReal.ofReal (freeW G l0 hk w) ≤
      (((∫⁻ x : Pos, omegaWt x) * (ENNReal.ofReal (Real.exp (2 / 255)) *
        ∑' n : latticeSub, ENNReal.ofReal (Real.exp (-‖(n : Pos)‖ / 255)))) *
        ((∫⁻ u : Pos, qv l0 u) * (∫⁻ u : Pos, qv l0 u))) * ∫⁻ z : Pos, φ ‖z‖ := by
  set e := MeasurableEquiv.arrowProdEquivProdArrow Pos Pos (Fin 2) with he
  have hmp := measurePreserving_arrowProdEquivProdArrow Pos Pos (Fin 2)
    (fun _ => (volume : Measure Pos)) (fun _ => (volume : Measure Pos))
  let g : (Fin 2 → Pos) × (Fin 2 → Pos) → ℝ≥0∞ := fun q =>
    (φ (rd G (q.1 0) (q.1 1)) * pairWeight G (q.1 0) (q.1 1)) * (qv l0 (q.2 0) * qv l0 (q.2 1))
  have hg : Measurable g := by
    have h1 : Measurable (fun q : (Fin 2 → Pos) × (Fin 2 → Pos) => (q.1 0, q.1 1)) :=
      ((measurable_pi_apply 0).comp measurable_fst).prodMk ((measurable_pi_apply 1).comp measurable_fst)
    have h2 : Measurable (fun q : (Fin 2 → Pos) × (Fin 2 → Pos) => (q.2 0, q.2 1)) :=
      ((measurable_pi_apply 0).comp measurable_snd).prodMk ((measurable_pi_apply 1).comp measurable_snd)
    have hF : Measurable (fun q : (Fin 2 → Pos) × (Fin 2 → Pos) =>
        φ (rd G (q.1 0) (q.1 1)) * pairWeight G (q.1 0) (q.1 1)) :=
      (hφ.comp ((measurable_rd_pair G).comp h1)).mul ((measurable_pairWeight G).comp h1)
    have hV : Measurable (fun q : (Fin 2 → Pos) × (Fin 2 → Pos) => qv l0 (q.2 0) * qv l0 (q.2 1)) :=
      ((measurable_qv l0).comp ((measurable_pi_apply 0).comp measurable_snd)).mul
        ((measurable_qv l0).comp ((measurable_pi_apply 1).comp measurable_snd))
    exact hF.mul hV
  have hint : ∀ w : Fin 2 → Phase, φ (rd G (w 0).1 (w 1).1) * ENNReal.ofReal (freeW G l0 hk w) =
      g (e w) := by
    intro w
    rw [ofReal_freeW, ← mul_assoc]
    rfl
  set F : (Fin 2 → Pos) → ℝ≥0∞ := fun x => φ (rd G (x 0) (x 1)) * pairWeight G (x 0) (x 1) with hFdef
  set Q : (Fin 2 → Pos) → ℝ≥0∞ := fun v => qv l0 (v 0) * qv l0 (v 1) with hQdef
  have hFm : Measurable F := by
    have h1 : Measurable (fun x : Fin 2 → Pos => (x 0, x 1)) :=
      ((measurable_pi_apply 0)).prodMk (measurable_pi_apply 1)
    exact (hφ.comp ((measurable_rd_pair G).comp h1)).mul ((measurable_pairWeight G).comp h1)
  have hQm : Measurable Q :=
    ((measurable_qv l0).comp (measurable_pi_apply 0)).mul ((measurable_qv l0).comp (measurable_pi_apply 1))
  have hsplit : ∫⁻ q, g q ∂((Measure.pi fun _ => (volume : Measure Pos)).prod
      (Measure.pi fun _ => (volume : Measure Pos))) =
      (∫⁻ x, F x ∂(Measure.pi fun _ => (volume : Measure Pos))) *
        ∫⁻ v, Q v ∂(Measure.pi fun _ => (volume : Measure Pos)) :=
    lintegral_prod_mul hFm.aemeasurable hQm.aemeasurable
  have hFx : ∫⁻ x, F x ∂(Measure.pi fun _ => (volume : Measure Pos)) =
      ∫⁻ p : Pos × Pos, φ (rd G p.1 p.2) * pairWeight G p.1 p.2 :=
    (measurePreserving_finTwoArrow (volume : Measure Pos)).lintegral_comp
      ((hφ.comp (measurable_rd_pair G)).mul (measurable_pairWeight G))
  have hQx : ∫⁻ v, Q v ∂(Measure.pi fun _ => (volume : Measure Pos)) =
      ∫⁻ p : Pos × Pos, qv l0 p.1 * qv l0 p.2 :=
    (measurePreserving_finTwoArrow (volume : Measure Pos)).lintegral_comp
      (((measurable_qv l0).comp measurable_fst).mul ((measurable_qv l0).comp measurable_snd))
  have hVV : ∫⁻ p : Pos × Pos, qv l0 p.1 * qv l0 p.2 =
      (∫⁻ u : Pos, qv l0 u) * (∫⁻ u : Pos, qv l0 u) := by
    rw [Measure.volume_eq_prod]
    exact lintegral_prod_mul (measurable_qv l0).aemeasurable (measurable_qv l0).aemeasurable
  calc ∫⁻ w : Fin 2 → Phase, φ (rd G (w 0).1 (w 1).1) * ENNReal.ofReal (freeW G l0 hk w)
      = ∫⁻ w : Fin 2 → Phase, g (e w) := lintegral_congr hint
    _ = ∫⁻ q, g q ∂((Measure.pi fun _ => (volume : Measure Pos)).prod
          (Measure.pi fun _ => (volume : Measure Pos))) := hmp.lintegral_comp hg
    _ = (∫⁻ x, F x ∂(Measure.pi fun _ => (volume : Measure Pos))) *
          ∫⁻ v, Q v ∂(Measure.pi fun _ => (volume : Measure Pos)) := hsplit
    _ = (∫⁻ p : Pos × Pos, φ (rd G p.1 p.2) * pairWeight G p.1 p.2) *
          (∫⁻ p : Pos × Pos, qv l0 p.1 * qv l0 p.2) := by rw [hFx, hQx]
    _ ≤ (((∫⁻ x : Pos, omegaWt x) * (ENNReal.ofReal (Real.exp (2 / 255)) *
          ∑' n : latticeSub, ENNReal.ofReal (Real.exp (-‖(n : Pos)‖ / 255)))) * ∫⁻ z : Pos, φ ‖z‖) *
          ((∫⁻ u : Pos, qv l0 u) * (∫⁻ u : Pos, qv l0 u)) :=
        mul_le_mul' (pair_position G hφ) (le_of_eq hVV)
    _ = (((∫⁻ x : Pos, omegaWt x) * (ENNReal.ofReal (Real.exp (2 / 255)) *
          ∑' n : latticeSub, ENNReal.ofReal (Real.exp (-‖(n : Pos)‖ / 255)))) *
          ((∫⁻ u : Pos, qv l0 u) * (∫⁻ u : Pos, qv l0 u))) * ∫⁻ z : Pos, φ ‖z‖ := by ring

/-- The pair kernel `Cs U_ij 1_{r_ij ≤ R}` on the first two particles of a tuple. -/
noncomputable def pairKern (G : Geometry) (N : ℕ) (Cs : ℝ) (w : Fin 2 → Phase) : ℝ≥0∞ :=
  ENNReal.ofReal (Cs * (if rd G (w 0).1 (w 1).1 ≤ Rr N then Uij G N (w 0).1 (w 1).1 else 0))

/-- The radial cut-off weight `r^{-256/255} 1_{r ≤ R}` on the real line. -/
noncomputable def radCut (R r : ℝ) : ℝ≥0∞ :=
  if r ≤ R then ENNReal.ofReal (r ^ (-(256 / 255 : ℝ))) else 0

theorem measurable_radCut (R : ℝ) : Measurable (radCut R) := by
  unfold radCut
  exact Measurable.ite (measurableSet_le measurable_id measurable_const)
    (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)) measurable_const

theorem measurable_rd_fn (G : Geometry) :
    Measurable (fun w : Fin 2 → Phase => rd G (w 0).1 (w 1).1) := by
  have hfst : ∀ i : Fin 2, Measurable (fun w : Fin 2 → Phase => (w i).1) :=
    fun i => measurable_fst.comp (measurable_pi_apply i)
  have h := (measurable_rd_pair G).comp ((hfst 0).prodMk (hfst 1))
  exact h

theorem measurable_pairKern (G : Geometry) (N : ℕ) (Cs : ℝ) :
    Measurable (pairKern G N Cs) := by
  have hr : Measurable (fun w : Fin 2 → Phase => rd G (w 0).1 (w 1).1) := measurable_rd_fn G
  have hU : Measurable (fun w : Fin 2 → Phase => Uij G N (w 0).1 (w 1).1) := by
    have hinv : Measurable (fun w : Fin 2 → Phase => ((N : ℝ) * rd G (w 0).1 (w 1).1)⁻¹) :=
      (measurable_const.mul hr).inv
    exact hinv
  have hite : Measurable (fun w : Fin 2 → Phase =>
      if rd G (w 0).1 (w 1).1 ≤ Rr N then Uij G N (w 0).1 (w 1).1 else 0) :=
    Measurable.ite (measurableSet_le hr measurable_const) hU measurable_const
  have hmul : Measurable (fun w : Fin 2 → Phase =>
      Cs * (if rd G (w 0).1 (w 1).1 ≤ Rr N then Uij G N (w 0).1 (w 1).1 else 0)) :=
    measurable_const.mul hite
  unfold pairKern
  exact ENNReal.measurable_ofReal.comp hmul

theorem Uij_add_common (G : Geometry) (N : ℕ) (x y a : Pos) :
    Uij G N (x + a) (y + a) = Uij G N x y := by
  unfold Uij
  rw [rd_add_common]

theorem pairKern_translate (G : Geometry) (N : ℕ) (Cs : ℝ) (a : Pos) (w : Fin 2 → Phase) :
    pairKern G N Cs (translate a w) = pairKern G N Cs w := by
  unfold pairKern
  simp only [translate, rd_add_common, Uij_add_common]

/-- **Pointwise power bound.** `pairKern^{256/255} ≤ Cs^{256/255} N^{-256/255} radCut(R)`. -/
theorem pairKern_pow_le (G : Geometry) (N : ℕ) (hN : 0 < N) (Cs : ℝ) (hCs : 0 ≤ Cs)
    (w : Fin 2 → Phase) :
    pairKern G N Cs w ^ (256 / 255 : ℝ) ≤
      ENNReal.ofReal (Cs ^ (256 / 255 : ℝ) * (N : ℝ) ^ (-(256 / 255 : ℝ))) *
        radCut (Rr N) (rd G (w 0).1 (w 1).1) := by
  have hr : 0 ≤ rd G (w 0).1 (w 1).1 := rd_nonneg G _ _
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  unfold pairKern radCut
  by_cases hrR : rd G (w 0).1 (w 1).1 ≤ Rr N
  · rw [if_pos hrR, if_pos hrR]
    rcases eq_or_lt_of_le hr with h0 | hpos
    · unfold Uij
      rw [← h0]
      simp
    · unfold Uij
      rw [← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hCs _) (Real.rpow_nonneg hN0.le _)),
        ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hCs (inv_nonneg.2 (mul_nonneg hN0.le hr)))
          (by norm_num)]
      apply ENNReal.ofReal_le_ofReal
      have key : (Cs * ((N : ℝ) * rd G (w 0).1 (w 1).1)⁻¹) ^ (256 / 255 : ℝ) =
          Cs ^ (256 / 255 : ℝ) * ((N : ℝ) ^ (-(256 / 255 : ℝ)) *
            (rd G (w 0).1 (w 1).1) ^ (-(256 / 255 : ℝ))) := by
        rw [Real.mul_rpow hCs (inv_nonneg.2 (mul_nonneg hN0.le hr)),
          Real.inv_rpow (mul_nonneg hN0.le hr), Real.mul_rpow hN0.le hpos.le,
          Real.rpow_neg hN0.le, Real.rpow_neg hpos.le, mul_inv]
      rw [key, mul_assoc]
  · rw [if_neg hrR, if_neg hrR]
    simp

/-- The constant of the pair integral: `(∫ ω^{-1/255}) C_L (∫ e^{-(l0/510)|v|²})²`. -/
noncomputable def pairConst (l0 : ℝ) : ℝ≥0∞ :=
  ((∫⁻ x : Pos, omegaWt x) * (ENNReal.ofReal (Real.exp (2 / 255)) *
    ∑' n : latticeSub, ENNReal.ofReal (Real.exp (-‖(n : Pos)‖ / 255)))) *
    ((∫⁻ u : Pos, qv l0 u) * (∫⁻ u : Pos, qv l0 u))

/-- **Pair estimate.** For an injective pair of labels, `E[pairKern(Z∘ι)]` is bounded by the
dual free estimate with the potential factor `exp(l0 B/256)` and the pair integral. -/
theorem pair_bound (D : ExitData I) (ι : Fin 2 → Fin D.N) (hι : Function.Injective ι)
    {t : ℝ≥0} (ht : t ≤ D.T) (hN : 2 ≤ D.N) (B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∀ z ∈ Aset I.ε I.geom D.N D.A 2,
      -(2 / (D.N : ℝ)) * ∑ i, ∑ j, (if i < j then I.g ((z i).1 - (z j).1) else 0) ≤ B) :
    D.E t (fun z => pairKern I.geom D.N D.Cs (fun l => z (ι l))) ≤
      ENNReal.ofReal (D.C0 ^ 2) ^ (1 / 256 : ℝ) * ENNReal.ofReal (Real.exp (D.l0 * B / 256)) *
        (ENNReal.ofReal (D.Cs ^ (256 / 255 : ℝ) * (D.N : ℝ) ^ (-(256 / 255 : ℝ))) *
          (pairConst D.l0 * ∫⁻ z : Pos, radCut (Rr D.N) ‖z‖)) ^ (255 / 256 : ℝ) := by
  have hk : (0 : ℕ) < 2 := by norm_num
  have hN0 : 0 < D.N := by omega
  have hm := measurable_pairKern I.geom D.N D.Cs
  have h1 := E_indicator_Aset D hk ι hι ht hm (fun a z => pairKern_translate I.geom D.N D.Cs a z)
  rw [h1]
  have hmI : Measurable ((Aset I.ε I.geom D.N D.A 2).indicator (pairKern I.geom D.N D.Cs)) :=
    hm.indicator (measurableSet_Aset _ _ _ _ _)
  have hinvI : ∀ a z, (Aset I.ε I.geom D.N D.A 2).indicator (pairKern I.geom D.N D.Cs) (translate a z) =
      (Aset I.ε I.geom D.N D.A 2).indicator (pairKern I.geom D.N D.Cs) z :=
    indicator_Aset_translate I.ε I.geom D.N D.A 2 (fun a z => pairKern_translate I.geom D.N D.Cs a z)
  have hS0 : ∀ z : Fin 2 → Phase, z ∉ Aset I.ε I.geom D.N D.A 2 →
      (Aset I.ε I.geom D.N D.A 2).indicator (pairKern I.geom D.N D.Cs) z = 0 :=
    fun z hz => Set.indicator_of_notMem hz _
  have hd := dual_free_bound D hk ι hι ht hmI hinvI (Aset I.ε I.geom D.N D.A 2) subset_rfl B hB0
    hB hS0
  refine hd.trans ?_
  gcongr
  have hind : ∀ z : Fin 2 → Phase,
      (Aset I.ε I.geom D.N D.A 2).indicator (pairKern I.geom D.N D.Cs) z ≤ pairKern I.geom D.N D.Cs z := by
    intro z
    unfold Set.indicator
    split_ifs <;> simp
  have hpt : ∀ z : Fin 2 → Phase,
      (Aset I.ε I.geom D.N D.A 2).indicator (pairKern I.geom D.N D.Cs) z ^ (256 / 255 : ℝ) *
          ENNReal.ofReal (freeW I.geom D.l0 hk z) ≤
        ENNReal.ofReal (D.Cs ^ (256 / 255 : ℝ) * (D.N : ℝ) ^ (-(256 / 255 : ℝ))) *
          (radCut (Rr D.N) (rd I.geom (z 0).1 (z 1).1) * ENNReal.ofReal (freeW I.geom D.l0 hk z)) := by
    intro z
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ zero_le
    exact (ENNReal.rpow_le_rpow (hind z) (by norm_num)).trans (pairKern_pow_le I.geom D.N hN0 D.Cs D.hCs z)
  calc ∫⁻ z, (Aset I.ε I.geom D.N D.A 2).indicator (pairKern I.geom D.N D.Cs) z ^ (256 / 255 : ℝ) *
          ENNReal.ofReal (freeW I.geom D.l0 hk z)
      ≤ ∫⁻ z, ENNReal.ofReal (D.Cs ^ (256 / 255 : ℝ) * (D.N : ℝ) ^ (-(256 / 255 : ℝ))) *
          (radCut (Rr D.N) (rd I.geom (z 0).1 (z 1).1) * ENNReal.ofReal (freeW I.geom D.l0 hk z)) :=
        lintegral_mono hpt
    _ = ENNReal.ofReal (D.Cs ^ (256 / 255 : ℝ) * (D.N : ℝ) ^ (-(256 / 255 : ℝ))) *
          ∫⁻ z, radCut (Rr D.N) (rd I.geom (z 0).1 (z 1).1) * ENNReal.ofReal (freeW I.geom D.l0 hk z) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (D.Cs ^ (256 / 255 : ℝ) * (D.N : ℝ) ^ (-(256 / 255 : ℝ))) *
          (pairConst D.l0 * ∫⁻ z : Pos, radCut (Rr D.N) ‖z‖) :=
        mul_le_mul_of_nonneg_left (pair_free_integral I.geom (measurable_radCut _) D.l0 D.hl0 hk)
          zero_le

end VPFPChaos.Stops
