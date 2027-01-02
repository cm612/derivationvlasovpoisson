module

public import VPFPChaos.Tracking.H4.Close.FCompBd
public import VPFPChaos.Tracking.H4.H4CompSource

/-!
# H4 closing: interval integrability of the comparison integrand (item 3)

`trkH4_compIntegrand` is interval integrable on `[0,t]` when `U, g_1, g_2` are integrable and
the `Y_j` (`j ≤ n+2`) are a.e. measurable and uniformly bounded on `[0,t]`. The boundedness and
measurability of `Y_j` are hypotheses here (they come from the density analysis); the
integrability is proved from them, using `q ≥ 2` for the ratio `Y_{k+1}²/Y_k`.

Main declarations: `trkH4f_compInt_abs`, `trkH4f_compInt`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H4.Close

open CoulombCutoff MeasureTheory Set Filter
open scoped NNReal ENNReal
open VPFPChaos.Tracking.H4
open VPFPChaos.Tracking.Interface

/-- Abstract form of item 3: interval integrability of `trkH4_compIntegrand` on `[0,t]`. -/
theorem trkH4f_compInt_abs {C N ν α a B : ℝ} {q : ℕ} (hq : 2 ≤ q)
    {U g1 g2 : ℝ → ℝ} {Y : ℕ → ℝ → ℝ} {n : ℕ} {t : ℝ} (ht : 0 ≤ t)
    (hU : IntervalIntegrable U volume 0 t) (hg1 : IntervalIntegrable g1 volume 0 t)
    (hg2 : IntervalIntegrable g2 volume 0 t)
    (hYm : ∀ j ≤ n + 2, AEStronglyMeasurable (Y j) (volume.restrict (Icc 0 t)))
    (hYb : ∃ K : ℝ, ∀ j ≤ n + 2, ∀ r ∈ Icc (0 : ℝ) t, |Y j r| ≤ K)
    (k : ℕ) (hk : k ≤ n) :
    IntervalIntegrable (fun v => trkH4_compIntegrand C N ν α a B q U g1 g2 Y k v) volume 0 t := by
  obtain ⟨K, hK⟩ := hYb
  have hW_int : IntervalIntegrable (fun v => 1 + |U v| + |g1 v| + |g2 v|) volume 0 t :=
    ((((continuous_const.intervalIntegrable 0 t).add hU.abs).add hg1.abs).add hg2.abs)
  have hYm' : ∀ j ≤ n + 2, AEStronglyMeasurable (Y j) (volume.restrict (Ioc 0 t)) :=
    fun j hj => (hYm j hj).mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
  have hUm : AEStronglyMeasurable U (volume.restrict (Ioc 0 t)) := hU.1.aestronglyMeasurable
  have hg1m : AEStronglyMeasurable g1 (volume.restrict (Ioc 0 t)) := hg1.1.aestronglyMeasurable
  have hg2m : AEStronglyMeasurable g2 (volume.restrict (Ioc 0 t)) := hg2.1.aestronglyMeasurable
  have hKY : ∀ j ≤ n + 2, ∀ r ∈ Ioc (0 : ℝ) t, |Y j r| ≤ K :=
    fun j hj r hr => hK j hj r ⟨hr.1.le, hr.2⟩
  have hU0 : ∀ v : ℝ, |U v| ≤ 1 + |U v| + |g1 v| + |g2 v| := fun v => by
    linarith [abs_nonneg (g1 v), abs_nonneg (g2 v)]
  have hx0 : ∀ v : ℝ, |g1 v| ≤ 1 + |U v| + |g1 v| + |g2 v| := fun v => by
    linarith [abs_nonneg (U v), abs_nonneg (g2 v)]
  have hw0 : ∀ v : ℝ, |g2 v| ≤ 1 + |U v| + |g1 v| + |g2 v| := fun v => by
    linarith [abs_nonneg (U v), abs_nonneg (g1 v)]
  have hW1 : ∀ v : ℝ, 1 ≤ 1 + |U v| + |g1 v| + |g2 v| := fun v => by
    linarith [abs_nonneg (U v), abs_nonneg (g1 v), abs_nonneg (g2 v)]
  by_cases hk0 : k = 0
  · subst hk0
    refine IntervalIntegrable.mono_fun' (hW_int.const_mul
      (|(q : ℝ)| * K ^ q * (|C * N * |α| * a| + |C * N * ν * α ^ 2|))) ?_ ?_
    · rw [Set.uIoc_of_le ht]
      simp only [trkH4_compIntegrand, trkH4_compSource, ↓reduceIte]
      have hY0 := hYm' 0 (by omega)
      have hY1 := hYm' 1 (by omega)
      have hY2 := hYm' 2 (by omega)
      fun_prop
    · rw [Set.uIoc_of_le ht]
      refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun v hv => ?_)
      dsimp only
      rw [Real.norm_eq_abs]
      simp only [trkH4_compIntegrand, trkH4_compSource, ↓reduceIte]
      exact trkH4f_pt_k0 hq (hKY 0 (by omega) v hv) (hKY 1 (by omega) v hv)
        (hKY 2 (by omega) v hv) (hx0 v) (hw0 v) (hW1 v)
  · refine IntervalIntegrable.mono_fun' (hW_int.const_mul
      (|(q : ℝ)| * K ^ q * (|C * (k : ℝ) * (1 + (q : ℝ) * B ^ 2 / ν)| + |C * (k : ℝ) * |α| * B| +
        |C * (k : ℝ) * ((q : ℝ) * a ^ 2 / ν)| + |C * (k : ℝ) * |α| * a| +
        |C * N * |α| * a| + |C * N * ν * α ^ 2|))) ?_ ?_
    · rw [Set.uIoc_of_le ht]
      simp only [trkH4_compIntegrand, trkH4_compSource, if_neg hk0, div_eq_mul_inv]
      have hY0 := hYm' k (by omega)
      have hY1 := hYm' (k + 1) (by omega)
      have hY2 := hYm' (k + 2) (by omega)
      fun_prop
    · rw [Set.uIoc_of_le ht]
      refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun v hv => ?_)
      dsimp only
      rw [Real.norm_eq_abs]
      simp only [trkH4_compIntegrand, trkH4_compSource, if_neg hk0]
      exact trkH4f_pt_else hq (hKY k (by omega) v hv) (hKY (k + 1) (by omega) v hv)
        (hKY (k + 2) (by omega) v hv) (hU0 v) (hx0 v) (hw0 v) (hW1 v)

/-- **Item 3.** Interval integrability of the comparison integrand for `trkH4_Yc`. -/
theorem trkH4f_compInt (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 T : ℝ) (E : ℝ → Pos → Pos)
    {n : ℕ} (q : ℕ) (hq : 2 ≤ q) (C ν α : ℝ) (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos)
    (mfun : ℝ → ℝ) (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
    (Z : Config n × Noise n → ℝ → Config n) (lam : ℝ → ℝ) (t : ℝ) (ht : 0 ≤ t)
    (hU : IntervalIntegrable (trkH4_U Gfun) volume 0 t)
    (hg1 : IntervalIntegrable (fun v => trkH4_gj m q 1 (lam T) Gfun v) volume 0 t)
    (hg2 : IntervalIntegrable (fun v => trkH4_gj m q 2 (lam T) Gfun v) volume 0 t)
    (hYm : ∀ k'' ≤ n + 2, AEStronglyMeasurable
      (fun r => trkH4_Yc φ m N b M0 T E k'' q α u Gfun mfun fIn W Z lam t r)
      (volume.restrict (Icc 0 t)))
    (hYb : ∃ K : ℝ, ∀ k'' ≤ n + 2, ∀ r ∈ Icc (0 : ℝ) t,
      |trkH4_Yc φ m N b M0 T E k'' q α u Gfun mfun fIn W Z lam t r| ≤ K) :
    ∀ (k' : ℕ) (hk' : k' ≤ n), IntervalIntegrable (fun v : ℝ => trkH4_compIntegrand C (N : ℝ) ν α
        (trkH4_a N) (trkH4_B b N) q (trkH4_U Gfun)
        (trkH4_gj m q 1 (lam T) Gfun) (trkH4_gj m q 2 (lam T) Gfun)
        (fun k'' r' => trkH4_Yc φ m N b M0 T E k'' q α u Gfun mfun fIn W Z lam t r')
        k' v) volume 0 t :=
  fun k' hk' => trkH4f_compInt_abs hq ht hU hg1 hg2 hYm hYb k' hk'

end VPFPChaos.Tracking.H4.Close
