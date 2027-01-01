module

public import VPFPChaos.Tracking.Interface.A3
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# A3 smooth-test reduction layer

Abstract duality reduction used by block A3: a measurable vector field `F : ℝ³ → ℝ³`
whose pairing `∫ ⟨F x, g x⟩` with every smooth compactly supported field is bounded
by `K ‖g‖_{p'}` satisfies `‖F‖_p ≤ K`.  The proof uses the extremal field
`‖F‖^{p-2} F` on an increasing exhaustion, smooth compactly supported approximation
in `L^{p'}` (`MemLp.exist_eLpNorm_sub_le`), and the boundedness of `F`.

The companion `Pairing.lean` proves the Coulomb pairing identity used to feed this
reduction into the oscillation/coupling chain of block A3.
-/

@[expose] public section

noncomputable section

namespace VPFPChaos.Tracking.A3

open CoulombCutoff MeasureTheory Set Metric
open scoped NNReal ENNReal Pointwise Topology Classical ContDiff

open VPFPChaos.Tracking.Interface

/-- The conjugate exponent `p / (p - 1)` is Hölder conjugate to `p` for `1 < p`. -/
lemma trkA3_holderConjugate {p : ℝ} (hp : 1 < p) : p.HolderConjugate (p / (p - 1)) := by
  rw [Real.holderConjugate_iff]
  refine ⟨hp, ?_⟩
  have hp0 : p ≠ 0 := by linarith
  have hp1 : p - 1 ≠ 0 := by linarith
  field_simp [hp0, hp1]
  ring

/-- For positive exponent `q`, the interface `L^q` norm agrees with `eLpNorm`. -/
lemma trkA3_lp_eq_eLpNorm {q : ℝ} (hq : 0 < q) {G : Pos → Pos}
    (hG : AEStronglyMeasurable G (volume : Measure Pos)) :
    trkA3_lp q G = eLpNorm G (ENNReal.ofReal q) volume := by
  unfold trkA3_lp
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal
    (ENNReal.ofReal_ne_zero_iff.mpr hq) ENNReal.ofReal_ne_top hG]
  rw [show (ENNReal.ofReal q).toReal = q from ENNReal.toReal_ofReal hq.le]
  congr 1
  refine lintegral_congr fun x => ?_
  rw [eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal]
  exact (ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le).symm

/-- Measurability of real power functions with arbitrary real exponent. -/
lemma trkA3_measurable_real_rpow (r : ℝ) : Measurable (fun t : ℝ => t ^ r) := by
  refine measurable_of_continuousOn_compl_singleton (0 : ℝ) ?_
  exact continuousOn_of_forall_continuousAt fun x hx =>
    Real.continuousAt_rpow_const x r (Or.inl hx)


/-! ### Exhaustion and extremal field -/

section Exhaustion

/-- The exhaustion set `B(0,n+1) ∩ {‖F‖ ≥ 1/(n+1)}` used for the extremal field. -/
def trkA3_exh (F : Pos → Pos) (n : ℕ) : Set Pos :=
  closedBall (0 : Pos) ((n : ℝ) + 1) ∩ {x : Pos | 1 / ((n : ℝ) + 1) ≤ ‖F x‖}

/-- The exhaustion sets are increasing in the index. -/
lemma trkA3_exh_mono (F : Pos → Pos) : Monotone (trkA3_exh F) := by
  intro a b hab x hx
  have hle : ((a : ℝ) + 1) ≤ (b : ℝ) + 1 := by
    have := Nat.cast_le (α := ℝ).mpr hab
    linarith
  refine ⟨closedBall_subset_closedBall hle hx.1, ?_⟩
  have ha : 0 < (a : ℝ) + 1 := by positivity
  have hpos : 1 / ((b : ℝ) + 1) ≤ 1 / ((a : ℝ) + 1) :=
    one_div_le_one_div_of_le ha hle
  exact hpos.trans hx.2

/-- The exhaustion set is measurable for measurable `F`. -/
lemma trkA3_measurableSet_exh {F : Pos → Pos} (hF : Measurable F) (n : ℕ) :
    MeasurableSet (trkA3_exh F n) := by
  refine measurableSet_closedBall.inter ?_
  exact measurableSet_le measurable_const hF.norm

/-- Every point where `F` does not vanish lies in `trkA3_exh F n` eventually. -/
lemma trkA3_exh_eventually_mem {F : Pos → Pos} {x : Pos} (hx : ‖F x‖ ≠ 0) :
    ∀ᶠ n : ℕ in Filter.atTop, x ∈ trkA3_exh F n := by
  have hxpos : 0 < ‖F x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx)
  have h0 : ∀ᶠ n : ℕ in Filter.atTop, ‖x‖ ≤ (n : ℝ) + 1 := by
    obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
    have hle : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    linarith
  have h1 : ∀ᶠ n : ℕ in Filter.atTop, ‖F x‖ ≤ (n : ℝ) + 1 := by
    obtain ⟨N, hN⟩ := exists_nat_gt ‖F x‖
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
    have hle : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    linarith
  have h2 : ∀ᶠ n : ℕ in Filter.atTop, 1 / ((n : ℝ) + 1) ≤ ‖F x‖ := by
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ‖F x‖)
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
    have hle : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    have hlt : 1 / ‖F x‖ < (n : ℝ) + 1 := by linarith
    have hmul : 1 < ‖F x‖ * ((n : ℝ) + 1) := by
      have := (div_lt_iff₀ hxpos).mp hlt
      simpa [mul_comm] using this
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mpr (by linarith)
  filter_upwards [h0, h2] with m hm0 hm2
  exact ⟨by simpa using hm0, hm2⟩

/-- The truncated extremal field `‖F‖^{p-2} F` on `trkA3_exh F n`. -/
noncomputable def trkA3_extremal (p : ℝ) (F : Pos → Pos) (n : ℕ) : Pos → Pos :=
  fun x => if x ∈ trkA3_exh F n then (‖F x‖ ^ (p - 2)) • F x else 0

/-- The truncated extremal field is measurable. -/
lemma trkA3_extremal_measurable {p : ℝ} {F : Pos → Pos} {n : ℕ} (hF : Measurable F) :
    Measurable (trkA3_extremal p F n) := by
  unfold trkA3_extremal
  have hscal : Measurable (fun x : Pos => ‖F x‖ ^ (p - 2)) :=
    (trkA3_measurable_real_rpow (p - 2)).comp hF.norm
  exact Measurable.ite (trkA3_measurableSet_exh hF n) (hscal.smul hF) measurable_const

/-- The truncated extremal field has compact support. -/
lemma trkA3_extremal_hasCompactSupport (p : ℝ) (F : Pos → Pos) (n : ℕ) :
    HasCompactSupport (trkA3_extremal p F n) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Pos) ((n : ℝ) + 1)) ?_
  intro x hx
  have hx' : x ∉ trkA3_exh F n := fun hmem => hx hmem.1
  simp [trkA3_extremal, hx']

/-- Pointwise norm of the truncated extremal field. -/
lemma trkA3_extremal_norm (p : ℝ) (F : Pos → Pos) (n : ℕ) (x : Pos) :
    ‖trkA3_extremal p F n x‖ =
      if x ∈ trkA3_exh F n then ‖F x‖ ^ (p - 1) else 0 := by
  unfold trkA3_extremal
  split_ifs with hx
  · have hpos : 0 < ‖F x‖ := by
      have h1 : 0 < 1 / ((n : ℝ) + 1) := by positivity
      exact lt_of_lt_of_le h1 hx.2
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    have h : ‖F x‖ ^ (p - 1) = ‖F x‖ ^ (p - 2) * ‖F x‖ := by
      have := Real.rpow_add hpos (p - 2) 1
      rw [show p - 2 + 1 = p - 1 by ring, Real.rpow_one] at this
      exact this
    rw [h]
  · simp

/-- A bound for the truncated extremal field on the ball `B(0, n+1)`. -/
lemma trkA3_extremal_bound {p : ℝ} (hp : 1 < p) {B : ℝ} (hB : 0 ≤ B)
    {F : Pos → Pos} (hFb : ∀ x, ‖F x‖ ≤ B) (n : ℕ) (x : Pos) :
    ‖trkA3_extremal p F n x‖ ≤ (B + 1) ^ (p - 1) := by
  rw [trkA3_extremal_norm]
  split_ifs with hx
  · refine Real.rpow_le_rpow (norm_nonneg _) ?_ (by linarith)
    linarith [hFb x]
  · positivity

/-- The pairing of `F` with its truncated extremal field. -/
lemma trkA3_extremal_inner (p : ℝ) (F : Pos → Pos) (n : ℕ) (x : Pos) :
    inner ℝ (F x) (trkA3_extremal p F n x) =
      if x ∈ trkA3_exh F n then ‖F x‖ ^ p else 0 := by
  unfold trkA3_extremal
  split_ifs with hx
  · have hpos : 0 < ‖F x‖ := by
      have h1 : 0 < 1 / ((n : ℝ) + 1) := by positivity
      exact lt_of_lt_of_le h1 hx.2
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    have h2 : ‖F x‖ ^ p = ‖F x‖ ^ (p - 2) * ‖F x‖ ^ 2 := by
      have hsq : ‖F x‖ ^ 2 = ‖F x‖ ^ ((2 : ℕ) : ℝ) := (Real.rpow_natCast _ 2).symm
      rw [hsq, ← Real.rpow_add hpos]
      congr 1
      ring
    rw [h2]
  · simp

/-- The `L^q` lintegral of the extremal field equals the `L^p` lintegral of `F` on the exhaustion set. -/
lemma trkA3_extremal_lintegral {p : ℝ} (hp : 1 < p) {F : Pos → Pos} (hF : Measurable F)
    (n : ℕ) :
    (∫⁻ x, ENNReal.ofReal (‖trkA3_extremal p F n x‖ ^ (p / (p - 1))))
      = ∫⁻ x in trkA3_exh F n, ENNReal.ofReal (‖F x‖ ^ p) := by
  have hp1 : p - 1 ≠ 0 := by linarith
  have hqne : p / (p - 1) ≠ 0 := by
    have : p ≠ 0 := by linarith
    positivity
  have hpt : ∀ x : Pos, ENNReal.ofReal (‖trkA3_extremal p F n x‖ ^ (p / (p - 1))) =
      (trkA3_exh F n).indicator (fun x => ENNReal.ofReal (‖F x‖ ^ p)) x := by
    intro x
    rw [trkA3_extremal_norm]
    split_ifs with hx
    · rw [Set.indicator_of_mem hx]
      congr 1
      rw [← Real.rpow_mul (norm_nonneg _)]
      congr 1
      field_simp [hp1]
    · rw [Set.indicator_of_notMem hx, Real.zero_rpow hqne]
      simp
  simp_rw [hpt]
  exact lintegral_indicator (trkA3_measurableSet_exh hF n) _

/-- The `L^q` norm of the extremal field on the exhaustion set. -/
lemma trkA3_extremal_lp_eq {p : ℝ} (hp : 1 < p) {F : Pos → Pos} (hF : Measurable F) (n : ℕ) :
    trkA3_lp (p / (p - 1)) (trkA3_extremal p F n) =
      (∫⁻ x in trkA3_exh F n, ENNReal.ofReal (‖F x‖ ^ p)) ^ (1 / (p / (p - 1))) := by
  unfold trkA3_lp
  rw [trkA3_extremal_lintegral hp hF n]

end Exhaustion


/-! ### A Hölder bound converting `L^q` smallness into `L^1` smallness on a ball -/

/-- Hölder on a ball: an `L^q` small function supported in `closedBall 0 R` has small
`L^1` norm, with the explicit volume factor `(volume (closedBall 0 R))^{1/q'}`. -/
lemma trkA3_ofReal_integral_norm_le_eLpNorm {q : ℝ} (hq : 1 < q) {u : Pos → Pos}
    (hu : AEStronglyMeasurable u (volume : Measure Pos))
    (hint : Integrable (fun x => ‖u x‖) (volume : Measure Pos))
    {R : ℝ} (hsupp : ∀ x : Pos, R < ‖x‖ → u x = 0) :
    ENNReal.ofReal (∫ x, ‖u x‖) ≤
      eLpNorm u (ENNReal.ofReal q) (volume : Measure Pos) *
        (volume (closedBall (0 : Pos) R)) ^ (1 / (q / (q - 1))) := by
  classical
  have hq0 : 0 < q := by linarith
  have hqne : q ≠ 0 := by linarith
  have hq1ne : q - 1 ≠ 0 := by linarith
  set p' : ℝ := q / (q - 1) with hp'def
  have hp'pos : 0 < p' := by
    rw [hp'def]
    exact div_pos hq0 (by linarith)
  have hpq : q.HolderConjugate p' := by
    rw [Real.holderConjugate_iff]
    refine ⟨hq, ?_⟩
    rw [hp'def]
    field_simp [hqne, hq1ne]
    ring
  set s : Set Pos := closedBall (0 : Pos) R with hsdef
  have hsmeas : MeasurableSet s := measurableSet_closedBall
  set f : Pos → ℝ≥0∞ := fun x => ENNReal.ofReal ‖u x‖ with hfdef
  set g : Pos → ℝ≥0∞ := s.indicator (fun _ => 1) with hgdef
  have hfaemeas : AEMeasurable f (volume : Measure Pos) :=
    ENNReal.measurable_ofReal.comp_aemeasurable hu.norm.aemeasurable
  have hgaemeas : AEMeasurable g (volume : Measure Pos) :=
    (measurable_const.indicator hsmeas).aemeasurable
  have hfg : ∀ x : Pos, f x = f x * g x := by
    intro x
    by_cases hx : x ∈ s
    · rw [hgdef, Set.indicator_of_mem hx, mul_one]
    · rw [hgdef, Set.indicator_of_notMem hx, mul_zero]
      have hx' : R < ‖x‖ := by
        have h' : ¬ ‖x‖ ≤ R := by
          simpa [hsdef, mem_closedBall, dist_zero_right] using hx
        exact not_le.mp h'
      change ENNReal.ofReal ‖u x‖ = 0
      rw [hsupp x hx']
      simp
  have h1 : ENNReal.ofReal (∫ x, ‖u x‖) = ∫⁻ x, f x := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall (fun x => norm_nonneg _))]
  have h2 : (∫⁻ x, f x) = ∫⁻ x, f x * g x :=
    lintegral_congr hfg
  have h3 : (∫⁻ x, f x * g x) ≤
      (∫⁻ x, f x ^ q) ^ (1 / q) * (∫⁻ x, g x ^ p') ^ (1 / p') :=
    ENNReal.lintegral_mul_le_Lp_mul_Lq (volume : Measure Pos) hpq hfaemeas hgaemeas
  have h4 : (∫⁻ x, f x ^ q) ^ (1 / q) = eLpNorm u (ENNReal.ofReal q) (volume : Measure Pos) := by
    rw [← trkA3_lp_eq_eLpNorm hq0 hu]
    unfold trkA3_lp
    congr 1
    refine lintegral_congr fun x => ?_
    simp only [hfdef]
    exact ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le
  have h5 : (∫⁻ x, g x ^ p') = volume s := by
    have hgp : (fun x => g x ^ p') = g := by
      funext x
      by_cases hx : x ∈ s
      · rw [hgdef, Set.indicator_of_mem hx]
        simp
      · rw [hgdef, Set.indicator_of_notMem hx]
        exact ENNReal.zero_rpow_of_pos hp'pos
    rw [hgp, hgdef]
    simpa using lintegral_indicator_const (μ := (volume : Measure Pos)) hsmeas (1 : ℝ≥0∞)
  calc ENNReal.ofReal (∫ x, ‖u x‖) = ∫⁻ x, f x := h1
    _ = ∫⁻ x, f x * g x := h2
    _ ≤ (∫⁻ x, f x ^ q) ^ (1 / q) * (∫⁻ x, g x ^ p') ^ (1 / p') := h3
    _ = eLpNorm u (ENNReal.ofReal q) (volume : Measure Pos) *
          (volume s) ^ (1 / p') := by rw [h4, h5]
    _ = eLpNorm u (ENNReal.ofReal q) (volume : Measure Pos) *
          (volume (closedBall (0 : Pos) R)) ^ (1 / (q / (q - 1))) := by rw [hsdef, hp'def]


/-! ### Smooth compactly supported approximation of the extremal field -/

/-- For every `ε > 0` there is a smooth compactly supported `g`, vanishing outside
`closedBall 0 (n+2)`, whose `L^{p'}` distance to the truncated extremal field is at most
`ε`. -/
lemma trkA3_exists_smooth_approx {p : ℝ} (hp : 1 < p) {F : Pos → Pos} (hF : Measurable F)
    {B : ℝ} (hB : 0 ≤ B) (hFb : ∀ x, ‖F x‖ ≤ B) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : Pos → Pos, ContDiff ℝ ∞ h ∧ HasCompactSupport h ∧
      (∀ x : Pos, (n : ℝ) + 2 < ‖x‖ → h x = 0) ∧
      eLpNorm (h - trkA3_extremal p F n) (ENNReal.ofReal (p / (p - 1)))
          (volume : Measure Pos) ≤ ENNReal.ofReal ε := by
  classical
  have hp1 : 0 < p - 1 := by linarith
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < p / (p - 1) := div_pos hp0 hp1
  have hq1 : 1 < p / (p - 1) := by
    rw [one_lt_div hp1]
    linarith
  have hq1le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (p / (p - 1)) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hq1.le
  have hgn_meas : Measurable (trkA3_extremal p F n) := trkA3_extremal_measurable hF
  have hgn_supp : HasCompactSupport (trkA3_extremal p F n) :=
    trkA3_extremal_hasCompactSupport p F n
  have hgn_bound : ∀ x, ‖trkA3_extremal p F n x‖ ≤ (B + 1) ^ (p - 1) :=
    trkA3_extremal_bound hp hB hFb n
  have hgn_mem : MemLp (trkA3_extremal p F n) (ENNReal.ofReal (p / (p - 1)))
      (volume : Measure Pos) :=
    hgn_supp.memLp_of_bound hgn_meas.aestronglyMeasurable _ (Filter.Eventually.of_forall hgn_bound)
  obtain ⟨h0, hh0supp, hh0cd, hh0e⟩ :=
    MemLp.exist_eLpNorm_sub_le ENNReal.ofReal_ne_top hq1le hgn_mem hε
  let χ : ContDiffBump (0 : Pos) :=
    ⟨(n : ℝ) + 1, (n : ℝ) + 2, by positivity, by linarith⟩
  let h : Pos → Pos := fun x => χ x • h0 x
  have hzero : ∀ x : Pos, (n : ℝ) + 2 < ‖x‖ → h x = 0 := by
    intro x hx
    have hdist : χ.rOut ≤ dist x (0 : Pos) := by
      have : dist x (0 : Pos) = ‖x‖ := dist_zero_right x
      rw [this]
      exact hx.le
    have hχ0 : χ x = 0 := χ.zero_of_le_dist hdist
    simp [h, hχ0]
  have hsd : HasCompactSupport h := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Pos) ((n : ℝ) + 2)) ?_
    intro x hx
    apply hzero x
    have h' : ¬ ‖x‖ ≤ (n : ℝ) + 2 := by
      simpa [mem_closedBall, dist_zero_right] using hx
    exact not_le.mp h'
  have hcd : ContDiff ℝ ∞ h := χ.contDiff.smul hh0cd
  have hpw : ∀ x : Pos, h x - trkA3_extremal p F n x =
      χ x • (h0 x - trkA3_extremal p F n x) := by
    intro x
    by_cases hx : x ∈ trkA3_exh F n
    · have hχ1 : χ x = 1 := χ.one_of_mem_closedBall hx.1
      simp [h, hχ1]
    · have hgn0 : trkA3_extremal p F n x = 0 := by
        simp [trkA3_extremal, hx]
      simp [h, hgn0]
  have hEm : AEStronglyMeasurable (fun x => h x - trkA3_extremal p F n x)
      (volume : Measure Pos) := by
    have hcont : Continuous h := hcd.continuous
    exact ((hcont.measurable.sub hgn_meas).aemeasurable).aestronglyMeasurable
  have hmono : eLpNorm (fun x => h x - trkA3_extremal p F n x)
        (ENNReal.ofReal (p / (p - 1))) (volume : Measure Pos) ≤
      eLpNorm (fun x => h0 x - trkA3_extremal p F n x)
        (ENNReal.ofReal (p / (p - 1))) (volume : Measure Pos) := by
    refine eLpNorm_mono hEm ?_
    intro x
    rw [hpw x, norm_smul, Real.norm_eq_abs]
    have hχ0 : 0 ≤ χ x := χ.nonneg
    have hχ1 : χ x ≤ 1 := χ.le_one
    have hle1 : |χ x| ≤ 1 := by rw [abs_of_nonneg hχ0]; exact hχ1
    have hmul := mul_le_mul_of_nonneg_right hle1
      (norm_nonneg (h0 x - trkA3_extremal p F n x))
    simpa using hmul
  refine ⟨h, hcd, hsd, hzero, ?_⟩
  refine hmono.trans ?_
  have hfun : (fun x => h0 x - trkA3_extremal p F n x) =
      (h0 - trkA3_extremal p F n) := rfl
  rw [hfun]
  rw [eLpNorm_sub_comm h0 (trkA3_extremal p F n) (ENNReal.ofReal (p / (p - 1)))
    (volume : Measure Pos)]
  exact hh0e

end VPFPChaos.Tracking.A3
