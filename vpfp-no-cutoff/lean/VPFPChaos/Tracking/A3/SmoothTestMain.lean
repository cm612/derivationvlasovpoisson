module

public import VPFPChaos.Tracking.A3.SmoothTestIntegral

/-!
# A3 smooth-test reduction: main theorem

Proves `trkA3_lp_le_of_smooth_pairing`: for a bounded measurable vector field
`F : ℝ³ → ℝ³`, a bound `|∫ ⟨F, g⟩| ≤ K ‖g‖_{p'}` against all smooth compactly
supported fields `g` implies `‖F‖_p ≤ K`.  This is the duality step of block A3,
isolated from the Riesz/oscillation/coupling chain.
-/

@[expose] public section

noncomputable section

namespace VPFPChaos.Tracking.A3

open CoulombCutoff MeasureTheory Set Metric
open scoped NNReal ENNReal Pointwise Topology Classical ContDiff

open VPFPChaos.Tracking.Interface

/-- Core real estimate: on each exhaustion set the `L^p` mass of `‖F‖` is at most
`K^p`, using the smooth-test pairing bound. -/
lemma trkA3_exh_real_bound {p : ℝ} (hp : 1 < p) {F : Pos → Pos} (hF : Measurable F)
    {B : ℝ} (hB : 0 ≤ B) (hFb : ∀ x, ‖F x‖ ≤ B) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ g : Pos → Pos, ContDiff ℝ ∞ g → HasCompactSupport g →
      ENNReal.ofReal |∫ x, inner ℝ (F x) (g x)| ≤
        ENNReal.ofReal K * trkA3_lp (p / (p - 1)) g) (n : ℕ) :
    (∫ x in trkA3_exh F n, ‖F x‖ ^ p) ≤ K ^ p := by
  classical
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hq0 : 0 < p / (p - 1) := div_pos hp0 hp1
  have hq1 : 1 < p / (p - 1) := by rw [one_lt_div hp1]; linarith
  have hq1le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (p / (p - 1)) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hq1.le
  set a : ℝ := ∫ x in trkA3_exh F n, ‖F x‖ ^ p with hadef
  have ha_nonneg : 0 ≤ a := trkA3_integral_exh_nonneg p hF n
  set V : ℝ≥0∞ := (volume (closedBall (0 : Pos) ((n : ℝ) + 2))) ^ (1 / p) with hVdef
  have hVtop : V < ⊤ := by
    rw [hVdef]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) (measure_closedBall_lt_top.ne)
  set M : ℝ := V.toReal with hMdef
  have hM_nonneg : 0 ≤ M := ENNReal.toReal_nonneg
  have hkey : ∀ ε : ℝ, 0 < ε →
      a ≤ K * a ^ (1 / (p / (p - 1))) + (K + B * M) * ε := by
    intro ε hε
    obtain ⟨g, hgcd, hgsupp, hgzero, hgapprox⟩ :=
      trkA3_exists_smooth_approx hp hF hB hFb n hε
    -- integrability and pairing data for `g`
    have hg_cont : Continuous g := hgcd.continuous
    have hg_ae : AEStronglyMeasurable g (volume : Measure Pos) :=
      hg_cont.measurable.aestronglyMeasurable
    have hg_int : Integrable g (volume : Measure Pos) :=
      hg_cont.integrable_of_hasCompactSupport hgsupp
    have hg_mem : MemLp g (ENNReal.ofReal (p / (p - 1))) (volume : Measure Pos) :=
      hg_cont.memLp_of_hasCompactSupport hgsupp
    -- integrability of the pairing with F
    have hinng_meas : AEStronglyMeasurable (fun x => inner ℝ (F x) (g x)) (volume : Measure Pos) := by
      have hm : Measurable (fun x : Pos => inner ℝ (F x) (g x)) :=
        continuous_inner.measurable.comp (hF.prodMk hg_cont.measurable)
      exact hm.aestronglyMeasurable
    have hinng_int : Integrable (fun x => inner ℝ (F x) (g x)) (volume : Measure Pos) := by
      refine Integrable.mono' (g := fun x => B * ‖g x‖) (hg_int.norm.const_mul B)
        hinng_meas (Filter.Eventually.of_forall fun x => ?_)
      calc ‖inner ℝ (F x) (g x)‖ ≤ ‖F x‖ * ‖g x‖ := norm_inner_le_norm _ _
        _ ≤ B * ‖g x‖ := mul_le_mul_of_nonneg_right (hFb x) (norm_nonneg _)
    have hgn_meas : Measurable (trkA3_extremal p F n) := trkA3_extremal_measurable hF
    have hgn_supp : HasCompactSupport (trkA3_extremal p F n) :=
      trkA3_extremal_hasCompactSupport p F n
    have hgn_int : Integrable (trkA3_extremal p F n) (volume : Measure Pos) := by
      have hmem : MemLp (trkA3_extremal p F n) (1 : ℝ≥0∞) (volume : Measure Pos) :=
        hgn_supp.memLp_of_bound hgn_meas.aestronglyMeasurable _
          (Filter.Eventually.of_forall (trkA3_extremal_bound hp hB hFb n))
      exact memLp_one_iff_integrable.mp hmem
    have hinngn_meas : AEStronglyMeasurable
        (fun x => inner ℝ (F x) (trkA3_extremal p F n x)) (volume : Measure Pos) := by
      have hm : Measurable (fun x : Pos => inner ℝ (F x) (trkA3_extremal p F n x)) :=
        continuous_inner.measurable.comp (hF.prodMk hgn_meas)
      exact hm.aestronglyMeasurable
    have hinngn_int : Integrable (fun x => inner ℝ (F x) (trkA3_extremal p F n x))
        (volume : Measure Pos) := by
      refine Integrable.mono' (g := fun x => B * ‖trkA3_extremal p F n x‖)
        (hgn_int.norm.const_mul B) hinngn_meas (Filter.Eventually.of_forall fun x => ?_)
      calc ‖inner ℝ (F x) (trkA3_extremal p F n x)‖
          ≤ ‖F x‖ * ‖trkA3_extremal p F n x‖ := norm_inner_le_norm _ _
        _ ≤ B * ‖trkA3_extremal p F n x‖ := mul_le_mul_of_nonneg_right (hFb x) (norm_nonneg _)
    have hdiff_int : Integrable
        (fun x => inner ℝ (F x) (trkA3_extremal p F n x - g x)) (volume : Measure Pos) := by
      have hfun : (fun x => inner ℝ (F x) (trkA3_extremal p F n x - g x)) =
          (fun x => inner ℝ (F x) (trkA3_extremal p F n x) - inner ℝ (F x) (g x)) := by
        funext x
        rw [inner_sub_right]
      rw [hfun]
      exact hinngn_int.sub hinng_int
    -- the pairing bound for `g`
    have hg_pair : |∫ x, inner ℝ (F x) (g x)| ≤
        K * (trkA3_lp (p / (p - 1)) g).toReal := by
      have hraw := h g hgcd hgsupp
      have hfin : trkA3_lp (p / (p - 1)) g ≠ ⊤ := by
        rw [trkA3_lp_eq_eLpNorm hq0 hg_ae]
        exact ne_of_lt hg_mem.eLpNorm_lt_top
      have hbne : (ENNReal.ofReal K * trkA3_lp (p / (p - 1)) g) ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
      have hmono := ENNReal.toReal_mono hbne hraw
      rw [ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_mul,
        ENNReal.toReal_ofReal hK] at hmono
      exact hmono
    have hgn_fin : trkA3_lp (p / (p - 1)) (trkA3_extremal p F n) ≠ ⊤ := by
      have hfree : MemLp (trkA3_extremal p F n) (ENNReal.ofReal (p / (p - 1)))
          (volume : Measure Pos) :=
        hgn_supp.memLp_of_bound hgn_meas.aestronglyMeasurable _
          (Filter.Eventually.of_forall (trkA3_extremal_bound hp hB hFb n))
      rw [trkA3_lp_eq_eLpNorm hq0 hgn_meas.aestronglyMeasurable]
      exact ne_of_lt hfree.eLpNorm_lt_top
    -- `h` is close to the extremal field in `L^{p'}`
    have hg_lp_bound : trkA3_lp (p / (p - 1)) g ≤
        trkA3_lp (p / (p - 1)) (trkA3_extremal p F n) + ENNReal.ofReal ε := by
      rw [trkA3_lp_eq_eLpNorm hq0 hg_ae,
        trkA3_lp_eq_eLpNorm hq0 hgn_meas.aestronglyMeasurable]
      have hadd : g = trkA3_extremal p F n + (g - trkA3_extremal p F n) := by
        funext x; simp
      have hstep : eLpNorm g (ENNReal.ofReal (p / (p - 1))) (volume : Measure Pos)
          = eLpNorm (trkA3_extremal p F n + (g - trkA3_extremal p F n))
              (ENNReal.ofReal (p / (p - 1))) (volume : Measure Pos) := by
        conv_lhs => rw [hadd]
      calc eLpNorm g (ENNReal.ofReal (p / (p - 1))) (volume : Measure Pos)
          = eLpNorm (trkA3_extremal p F n + (g - trkA3_extremal p F n))
              (ENNReal.ofReal (p / (p - 1))) (volume : Measure Pos) := hstep
        _ ≤ eLpNorm (trkA3_extremal p F n) (ENNReal.ofReal (p / (p - 1)))
              (volume : Measure Pos) +
            eLpNorm (g - trkA3_extremal p F n) (ENNReal.ofReal (p / (p - 1)))
              (volume : Measure Pos) := eLpNorm_add_le hq1le
        _ ≤ eLpNorm (trkA3_extremal p F n) (ENNReal.ofReal (p / (p - 1)))
              (volume : Measure Pos) + ENNReal.ofReal ε := by
            exact add_le_add (le_refl _) hgapprox
    have hg_lp_toReal : (trkA3_lp (p / (p - 1)) g).toReal ≤
        a ^ (1 / (p / (p - 1))) + ε := by
      have hne_sum : (trkA3_lp (p / (p - 1)) (trkA3_extremal p F n) +
          ENNReal.ofReal ε) ≠ ⊤ := by
        apply ENNReal.add_ne_top.mpr
        exact ⟨hgn_fin, ENNReal.ofReal_ne_top⟩
      have hmono := ENNReal.toReal_mono hne_sum hg_lp_bound
      rw [ENNReal.toReal_add hgn_fin ENNReal.ofReal_ne_top,
        trkA3_lp_extremal_toReal hp hF hB hFb n,
        ENNReal.toReal_ofReal hε.le] at hmono
      exact hmono
    -- bound the difference integral
    have hdiff_abs : |∫ x, inner ℝ (F x) (trkA3_extremal p F n x - g x)| ≤
        B * ∫ x, ‖trkA3_extremal p F n x - g x‖ := by
      refine (abs_integral_le_integral_abs).trans ?_
      have hint_l : Integrable
          (fun x => |inner ℝ (F x) (trkA3_extremal p F n x - g x)|)
          (volume : Measure Pos) := by
        have := hdiff_int.norm
        simpa [Real.norm_eq_abs] using this
      have hint_r : Integrable
          (fun x => B * ‖trkA3_extremal p F n x - g x‖) (volume : Measure Pos) :=
        (hgn_int.sub hg_int).norm.const_mul B
      have hmono := integral_mono hint_l hint_r (fun x => ?_)
      · calc ∫ x, |inner ℝ (F x) (trkA3_extremal p F n x - g x)|
            ≤ ∫ x, B * ‖trkA3_extremal p F n x - g x‖ := hmono
          _ = B * ∫ x, ‖trkA3_extremal p F n x - g x‖ := integral_const_mul B _
      · calc |inner ℝ (F x) (trkA3_extremal p F n x - g x)|
            = ‖inner ℝ (F x) (trkA3_extremal p F n x - g x)‖ := by rw [Real.norm_eq_abs]
          _ ≤ ‖F x‖ * ‖trkA3_extremal p F n x - g x‖ := norm_inner_le_norm _ _
          _ ≤ B * ‖trkA3_extremal p F n x - g x‖ :=
              mul_le_mul_of_nonneg_right (hFb x) (norm_nonneg _)
    -- Hölder bound on the difference
    have hdiff_norm_le : ∫ x, ‖trkA3_extremal p F n x - g x‖ ≤ M * ε := by
      have hu_ae : AEStronglyMeasurable
          (fun x => trkA3_extremal p F n x - g x) (volume : Measure Pos) :=
        hgn_meas.aestronglyMeasurable.sub hg_ae
      have hu_int : Integrable (fun x => ‖trkA3_extremal p F n x - g x‖)
          (volume : Measure Pos) := (hgn_int.sub hg_int).norm
      have hu_supp : ∀ x : Pos, (n : ℝ) + 2 < ‖x‖ →
          trkA3_extremal p F n x - g x = 0 := by
        intro x hx
        have hnot : x ∉ trkA3_exh F n := by
          intro hmem
          have hle : ‖x‖ ≤ (n : ℝ) + 1 := by simpa using hmem.1
          linarith
        have hgn0 : trkA3_extremal p F n x = 0 := by simp [trkA3_extremal, hnot]
        rw [hgn0, hgzero x hx]
        simp
      have hexp : (p / (p - 1)) / ((p / (p - 1)) - 1) = p := by
        have hp1ne : p - 1 ≠ 0 := by linarith
        field_simp [hp1ne]
        ring
      have hhold := trkA3_ofReal_integral_norm_le_eLpNorm (q := p / (p - 1)) hq1
        hu_ae hu_int hu_supp
      rw [hexp] at hhold
      have hu_eq : (fun x => trkA3_extremal p F n x - g x) =
          -(g - trkA3_extremal p F n) := by
        funext x; simp
      have hE : eLpNorm (fun x => trkA3_extremal p F n x - g x)
            (ENNReal.ofReal (p / (p - 1))) (volume : Measure Pos) ≤ ENNReal.ofReal ε := by
        rw [hu_eq, eLpNorm_neg]
        exact hgapprox
      have hVeq : (volume (closedBall (0 : Pos) ((n : ℝ) + 2))) ^ (1 / p) = V := rfl
      have hhelp : ENNReal.ofReal (∫ x, ‖trkA3_extremal p F n x - g x‖) ≤
          ENNReal.ofReal ε * V := by
        calc ENNReal.ofReal (∫ x, ‖trkA3_extremal p F n x - g x‖)
            ≤ eLpNorm (fun x => trkA3_extremal p F n x - g x)
                (ENNReal.ofReal (p / (p - 1))) (volume : Measure Pos) *
              (volume (closedBall (0 : Pos) ((n : ℝ) + 2))) ^ (1 / p) := hhold
          _ ≤ ENNReal.ofReal ε * V := by
            rw [hVeq]
            gcongr
      have hRne : ENNReal.ofReal ε * V ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_of_lt hVtop)
      have hto := ENNReal.toReal_mono hRne hhelp
      have hint_nonneg : 0 ≤ ∫ x, ‖trkA3_extremal p F n x - g x‖ :=
        integral_nonneg (fun x => norm_nonneg _)
      rw [ENNReal.toReal_ofReal hint_nonneg, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal hε.le] at hto
      simpa [hMdef, mul_comm] using hto
    -- combine everything
    have hpair_eq : ∫ x, inner ℝ (F x) (trkA3_extremal p F n x) =
        ∫ x, (inner ℝ (F x) (g x) +
          inner ℝ (F x) (trkA3_extremal p F n x - g x)) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      change inner ℝ (F x) (trkA3_extremal p F n x) =
        inner ℝ (F x) (g x) + inner ℝ (F x) (trkA3_extremal p F n x - g x)
      rw [inner_sub_right]
      ring
    have hbase : a ≤ |∫ x, inner ℝ (F x) (g x)| +
        |∫ x, inner ℝ (F x) (trkA3_extremal p F n x - g x)| := by
      have ha_eq2 : a = ∫ x, inner ℝ (F x) (trkA3_extremal p F n x) :=
        (trkA3_integral_inner_extremal p hF n).symm
      rw [ha_eq2, hpair_eq, integral_add hinng_int hdiff_int]
      exact add_le_add (le_abs_self _) (le_abs_self _)
    calc a ≤ |∫ x, inner ℝ (F x) (g x)| +
          |∫ x, inner ℝ (F x) (trkA3_extremal p F n x - g x)| := hbase
      _ ≤ K * (trkA3_lp (p / (p - 1)) g).toReal +
            B * ∫ x, ‖trkA3_extremal p F n x - g x‖ := add_le_add hg_pair hdiff_abs
      _ ≤ K * (a ^ (1 / (p / (p - 1))) + ε) + B * (M * ε) := by
        refine add_le_add ?_ ?_
        · exact mul_le_mul_of_nonneg_left hg_lp_toReal hK
        · exact mul_le_mul_of_nonneg_left hdiff_norm_le hB
      _ = K * a ^ (1 / (p / (p - 1))) + (K + B * M) * ε := by ring
  have ha_le : a ≤ K * a ^ (1 / (p / (p - 1))) := by
    have hc_nonneg : 0 ≤ K + B * M := by positivity
    rcases lt_or_ge 0 (K + B * M) with hpos | hnonpos
    · refine le_of_forall_pos_le_add ?_
      intro δ hδ
      have hε : 0 < δ / (K + B * M) := div_pos hδ hpos
      have hstep := hkey (δ / (K + B * M)) hε
      have hcalc : (K + B * M) * (δ / (K + B * M)) = δ := by
        field_simp [ne_of_gt hpos]
      rw [hcalc] at hstep
      exact hstep
    · have hzero : K + B * M = 0 := le_antisymm hnonpos hc_nonneg
      have hstep := hkey 1 one_pos
      rw [hzero, zero_mul, add_zero] at hstep
      exact hstep
  rcases eq_or_lt_of_le ha_nonneg with hzero | hpos
  · rw [← hzero]
    exact Real.rpow_nonneg hK p
  · have haq_pos : 0 < a ^ (1 / (p / (p - 1))) := Real.rpow_pos_of_pos hpos _
    have hsum : 1 / p + 1 / (p / (p - 1)) = 1 := by
      have hp1ne : p - 1 ≠ 0 := by linarith
      field_simp [hp1ne, hp0.ne']
      ring
    have h1 : a ^ (1 / p) ≤ K := by
      have heq : a ^ (1 / p) = a / a ^ (1 / (p / (p - 1))) := by
        rw [eq_div_iff (ne_of_gt haq_pos)]
        rw [← Real.rpow_add hpos, hsum, Real.rpow_one]
      rw [heq, div_le_iff₀ haq_pos]
      exact ha_le
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hpos.le _) h1 hp0.le
    have hlhs : (a ^ (1 / p)) ^ p = a := by
      rw [← Real.rpow_mul hpos.le]
      rw [show (1 / p) * p = 1 by field_simp]
      exact Real.rpow_one a
    rwa [hlhs] at h2

/-- **Smooth-test duality reduction**: a measurable vector field `F` bounded by `B`
whose pairing against every smooth compactly supported field is bounded by
`K ‖g‖_{p'}` satisfies `‖F‖_p ≤ K`. -/
theorem trkA3_lp_le_of_smooth_pairing
    {p : ℝ} (hp : 1 < p) {F : Pos → Pos} (hF : Measurable F) {B : ℝ} (hB : 0 ≤ B)
    (hFb : ∀ x, ‖F x‖ ≤ B) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ g : Pos → Pos, ContDiff ℝ ∞ g → HasCompactSupport g →
      ENNReal.ofReal |∫ x, inner ℝ (F x) (g x)| ≤
        ENNReal.ofReal K * trkA3_lp (p / (p - 1)) g) :
    trkA3_lp p F ≤ ENNReal.ofReal K := by
  classical
  have hp0 : 0 < p := by linarith
  set I : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (‖F x‖ ^ p) with hIdef
  set fn : ℕ → Pos → ℝ≥0∞ := fun n =>
      (trkA3_exh F n).indicator (fun x => ENNReal.ofReal (‖F x‖ ^ p)) with hfndef
  set J : ℕ → ℝ≥0∞ := fun n => ∫⁻ x, fn n x with hJdef
  have hfn_meas : ∀ n, Measurable (fn n) := by
    intro n
    have hgmeas : Measurable (fun x : Pos => ENNReal.ofReal (‖F x‖ ^ p)) :=
      ENNReal.measurable_ofReal.comp ((trkA3_measurable_real_rpow p).comp hF.norm)
    exact hgmeas.indicator (trkA3_measurableSet_exh hF n)
  have hfn_mono : Monotone fn := by
    intro m n hmn x
    by_cases hx : x ∈ trkA3_exh F m
    · have hx' : x ∈ trkA3_exh F n := trkA3_exh_mono F hmn hx
      rw [hfndef]
      simp only [Set.indicator_of_mem hx, Set.indicator_of_mem hx']
      exact le_refl _
    · have hzero : fn m x = 0 := by
        rw [hfndef]
        simp [Set.indicator_of_notMem hx]
      rw [hzero]
      exact zero_le
  have hIeq : I = ⨆ n, J n := by
    rw [hIdef]
    have hpt : (fun x : Pos => ENNReal.ofReal (‖F x‖ ^ p)) = ⨆ n, fn n := by
      funext x
      rw [iSup_apply]
      by_cases hx : ‖F x‖ = 0
      · have hx' : ‖F x‖ ^ p = 0 := by rw [hx, Real.zero_rpow hp0.ne']
        apply le_antisymm
        · rw [hx']; simp
        · refine iSup_le fun n => ?_
          by_cases hmem : x ∈ trkA3_exh F n
          · simp [hfndef, Set.indicator_of_mem hmem, hx']
          · simp [hfndef, Set.indicator_of_notMem hmem]
      · obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (trkA3_exh_eventually_mem (F := F) hx)
        have hNmem : x ∈ trkA3_exh F N := hN N le_rfl
        have heq : fn N x = ENNReal.ofReal (‖F x‖ ^ p) := by
          simp [hfndef, Set.indicator_of_mem hNmem]
        apply le_antisymm
        · rw [← heq]
          exact le_iSup (fun n => fn n x) N
        · refine iSup_le fun n => ?_
          by_cases hmem : x ∈ trkA3_exh F n
          · simp [hfndef, Set.indicator_of_mem hmem]
          · simp [hfndef, Set.indicator_of_notMem hmem]
    rw [hpt]
    rw [show (⨆ n, fn n) = fun x => ⨆ n, fn n x from by funext x; rw [iSup_apply]]
    rw [lintegral_iSup hfn_meas hfn_mono]
  have hJn_le : ∀ n, J n ≤ ENNReal.ofReal (K ^ p) := by
    intro n
    set a : ℝ := ∫ x in trkA3_exh F n, ‖F x‖ ^ p with hadef
    have hJn_eq : J n = ENNReal.ofReal a := by
      rw [hJdef]
      simp only [hfndef]
      rw [lintegral_indicator (trkA3_measurableSet_exh hF n)]
      exact (trkA3_ofReal_integral_exh hp0 hF hB hFb n).symm
    rw [hJn_eq]
    exact ENNReal.ofReal_le_ofReal (trkA3_exh_real_bound hp hF hB hFb hK h n)
  have hI_le : I ≤ ENNReal.ofReal (K ^ p) := by
    rw [hIeq]
    exact iSup_le hJn_le
  unfold trkA3_lp
  calc (∫⁻ x, ENNReal.ofReal (‖F x‖ ^ p)) ^ (1 / p)
      = I ^ (1 / p) := by rw [hIdef]
    _ ≤ (ENNReal.ofReal (K ^ p)) ^ (1 / p) := ENNReal.rpow_le_rpow hI_le (by positivity)
    _ = ENNReal.ofReal K := by
        rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hK p) (by positivity : (0 : ℝ) ≤ 1 / p)]
        congr 1
        rw [← Real.rpow_mul hK]
        rw [show p * (1 / p) = 1 by field_simp]
        exact Real.rpow_one K

end VPFPChaos.Tracking.A3
