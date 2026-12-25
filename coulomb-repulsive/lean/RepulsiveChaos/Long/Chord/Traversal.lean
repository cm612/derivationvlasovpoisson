module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Interval
public import Mathlib.Topology.EMetricSpace.Diam
public import Mathlib.Topology.ContinuousOn
public import Mathlib.Topology.Order.Monotone

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
namespace RepulsiveChaos
open MeasureTheory Set
open scoped ENNReal
open Classical

/-- A continuous function on `[b,d]` with nonnegative derivative on `(b,d)` is monotone. -/
theorem trav_mono {b d : ℝ} {w w' : ℝ → ℝ} (hw : ContinuousOn w (Icc b d))
    (hw' : ∀ y ∈ Ioo b d, HasDerivAt w (w' y) y) (hnn : ∀ y ∈ Ioo b d, 0 ≤ w' y) :
    MonotoneOn w (Icc b d) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := w') (convex_Icc b d) hw ?_ ?_
  · intro x hx
    rw [interior_Icc] at hx ⊢
    exact (hw' x hx).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact hnn x hx

/-- Fast part of the traversal: where `|w| ≥ V` the function `u` moves at speed at least
`V/4`, so a set on which `u` stays in `(R/2,R]` has diameter at most `2R/V`. -/
theorem trav_fast {b d R V : ℝ} {u w g : ℝ → ℝ} (hR : 0 < R) (hV : 0 < V)
    (hu : ContinuousOn u (Icc b d))
    (hwm : MonotoneOn w (Icc b d))
    (hg : ∀ y ∈ Ioo b d, 1 ≤ g y ∧ g y ≤ 2)
    (hu' : ∀ y ∈ Ioo b d, HasDerivAt u (w y / g y ^ 2) y)
    (T : Set ℝ) (hT : T ⊆ Ioo b d)
    (hTw : ∀ y1 ∈ T, ∀ y2 ∈ T, y1 ≤ y2 → ∀ c ∈ Ioo y1 y2, V ≤ |w c|)
    (hTu : ∀ y ∈ T, R/2 < u y ∧ u y ≤ R) :
    volume T ≤ ENNReal.ofReal (2*R/V) := by
  have key : ∀ y1 ∈ T, ∀ y2 ∈ T, y1 ≤ y2 → y2 - y1 ≤ 2*R/V := by
    intro y1 h1 y2 h2 h12
    rcases eq_or_lt_of_le h12 with heq | hlt
    · rw [← heq, sub_self]
      exact div_nonneg (by linarith) hV.le
    have hmem : ∀ x ∈ Ioo y1 y2, x ∈ Ioo b d := fun x hx =>
      ⟨lt_trans (hT h1).1 hx.1, lt_trans hx.2 (hT h2).2⟩
    have hsub : Icc y1 y2 ⊆ Icc b d :=
      Icc_subset_Icc (hT h1).1.le (hT h2).2.le
    obtain ⟨c, hc, hder⟩ := exists_hasDerivAt_eq_slope u (fun y => w y / g y ^ 2) hlt
      (hu.mono hsub) (fun x hx => hu' x (hmem x hx))
    have hder' : w c / g c ^ 2 = (u y2 - u y1) / (y2 - y1) := hder
    have hgc := hg c (hmem c hc)
    have hg2pos : 0 < g c ^ 2 := by nlinarith [hgc.1]
    have hwc : V ≤ |w c| := hTw y1 h1 y2 h2 h12 c hc
    have hfast : V/4 ≤ |w c / g c ^ 2| := by
      rw [abs_div, abs_of_pos hg2pos, le_div_iff₀ hg2pos]
      have hg4 : g c ^ 2 ≤ 4 := by nlinarith [hgc.1, hgc.2]
      have h4 : V/4 * g c ^ 2 ≤ V := by
        have := mul_le_mul_of_nonneg_left hg4 (by linarith : (0:ℝ) ≤ V/4)
        linarith
      linarith [le_abs_self (w c), abs_nonneg (w c)]
    rw [hder'] at hfast
    have hq : u y2 - u y1 = (u y2 - u y1) / (y2 - y1) * (y2 - y1) :=
      (div_mul_cancel₀ _ (sub_pos.2 hlt).ne').symm
    have hpos : 0 < y2 - y1 := sub_pos.2 hlt
    have h1' : V/4 * (y2 - y1) ≤ |u y2 - u y1| := by
      rw [hq, abs_mul, abs_of_pos hpos]
      exact mul_le_mul_of_nonneg_right hfast hpos.le
    have hu1 := hTu y1 h1
    have hu2 := hTu y2 h2
    have h2' : |u y2 - u y1| ≤ R/2 :=
      abs_le.2 ⟨by linarith, by linarith⟩
    rw [le_div_iff₀ hV]
    nlinarith
  have hdiam : Metric.ediam T ≤ ENNReal.ofReal (2*R/V) := by
    rw [Metric.ediam_le_iff]
    intro x hx y hy
    rw [edist_dist, Real.dist_eq]
    apply ENNReal.ofReal_le_ofReal
    rcases le_total x y with h | h
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]
      exact key x hx y hy h
    · rw [abs_of_nonneg (sub_nonneg.2 h)]
      exact key y hy x hx h
  exact (Real.volume_le_diam T).trans hdiam

/-- Slow part of the traversal: on the set where `|w| ≤ V` the monotone function `w`
has total increase at most `2V`, and `w' ≥ κ` there. -/
theorem trav_mid {b d κ V : ℝ} {w w' : ℝ → ℝ} (hκ : 0 < κ)
    (hw : ContinuousOn w (Icc b d))
    (hw' : ∀ y ∈ Ioo b d, HasDerivAt w (w' y) y) (hnn : ∀ y ∈ Ioo b d, 0 ≤ w' y)
    (T : Set ℝ) (hTm : MeasurableSet T) (hT : T ⊆ Ioo b d)
    (hTV : ∀ y ∈ T, -V ≤ w y ∧ w y ≤ V)
    (hκw : ∀ y ∈ T, κ ≤ w' y) :
    volume T ≤ ENNReal.ofReal (2*V/κ) := by
  rcases eq_empty_or_nonempty T with hT0 | hTne
  · simp [hT0]
  set K := Icc b d ∩ w ⁻¹' Icc (-V) V with hKdef
  have hKc : IsClosed K := hw.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Icc
  obtain ⟨y0, hy0⟩ := hTne
  have hKne : K.Nonempty := ⟨y0, ⟨⟨(hT hy0).1.le, (hT hy0).2.le⟩, hTV y0 hy0⟩⟩
  have hKbdd : BddBelow K := ⟨b, fun x hx => hx.1.1⟩
  have hKbdd' : BddAbove K := ⟨d, fun x hx => hx.1.2⟩
  have hα : sInf K ∈ K := hKc.csInf_mem hKne hKbdd
  have hβ : sSup K ∈ K := hKc.csSup_mem hKne hKbdd'
  have hTK : T ⊆ K := fun y hy => ⟨⟨(hT hy).1.le, (hT hy).2.le⟩, hTV y hy⟩
  have hTI : T ⊆ Icc (sInf K) (sSup K) := fun y hy =>
    ⟨csInf_le hKbdd (hTK hy), le_csSup hKbdd' (hTK hy)⟩
  have hαβ : sInf K ≤ sSup K := csInf_le hKbdd hβ
  have hsub : Icc (sInf K) (sSup K) ⊆ Icc b d :=
    Icc_subset_Icc hα.1.1 hβ.1.2
  have hsubo : Ioo (sInf K) (sSup K) ⊆ Ioo b d := Ioo_subset_Ioo hα.1.1 hβ.1.2
  have hwα : -V ≤ w (sInf K) := hα.2.1
  have hwβ : w (sSup K) ≤ V := hβ.2.2
  have hcont : ContinuousOn w (Icc (sInf K) (sSup K)) := hw.mono hsub
  have hd' : ∀ y ∈ Ioo (sInf K) (sSup K), HasDerivAt w (w' y) y :=
    fun y hy => hw' y (hsubo hy)
  have hnn' : ∀ y ∈ Ioo (sInf K) (sSup K), 0 ≤ w' y := fun y hy => hnn y (hsubo hy)
  have hint : IntegrableOn w' (Ioo (sInf K) (sSup K)) :=
    (intervalIntegral.integrableOn_deriv_of_nonneg hcont hd' hnn').mono_set Ioo_subset_Ioc_self
  have hintI : IntegrableOn w' (Icc (sInf K) (sSup K)) :=
    by rw [integrableOn_Icc_iff_integrableOn_Ioo]; exact hint
  have hFTC : ∫ x in Ioo (sInf K) (sSup K), w' x = w (sSup K) - w (sInf K) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hαβ]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hαβ hcont (fun y hy => hd' y hy)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hαβ).2
        (intervalIntegral.integrableOn_deriv_of_nonneg hcont hd' hnn'))
  have hae : T ≤ᵐ[volume] Ioo (sInf K) (sSup K) := by
    have h := Filter.eventuallyEqSet_iff.1
      (Ioo_ae_eq_Icc (μ := (volume : Measure ℝ)) (a := sInf K) (b := sSup K))
    exact h.mono (fun x hx hxT => (hx.2 (hTI hxT)))
  have hTfin : volume T < ⊤ :=
    lt_of_le_of_lt (measure_mono hTI) (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
  have hlow : κ * (volume T).toReal ≤ ∫ x in T, w' x := by
    have hc : ∫ _ in T, κ = κ * (volume T).toReal := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, mul_comm]
    rw [← hc]
    exact setIntegral_mono_on (integrableOn_const (ne_top_of_lt hTfin))
      (hintI.mono_set hTI) hTm hκw
  have hup : ∫ x in T, w' x ≤ ∫ x in Ioo (sInf K) (sSup K), w' x :=
    setIntegral_mono_set hint
      (ae_restrict_of_forall_mem measurableSet_Ioo hnn') hae
  have hbound : κ * (volume T).toReal ≤ 2*V := by
    linarith [hlow, hup, hFTC, hwα, hwβ]
  have hmeas : (volume T).toReal ≤ 2*V/κ := by
    rw [le_div_iff₀ hκ]
    linarith
  calc volume T = ENNReal.ofReal (volume T).toReal := (ENNReal.ofReal_toReal hTfin.ne).symm
    _ ≤ ENNReal.ofReal (2*V/κ) := ENNReal.ofReal_le_ofReal hmeas

/-- L4 (weighted traversal). With `u' = w/g²`, `1 ≤ g ≤ 2`, `w` nondecreasing, the
time spent in `S ⊆ (b,d)` with `u ∈ (R/2,R]` and `w' ≥ κ` is at most `8R/V + 2V/κ`. -/
theorem traversal_measure {b d R V κ : ℝ} {u w w' g : ℝ → ℝ}
    (hR : 0 < R) (hV : 0 < V) (hκ : 0 < κ)
    (hu : ContinuousOn u (Icc b d)) (hw : ContinuousOn w (Icc b d))
    (hg : ∀ y ∈ Ioo b d, 1 ≤ g y ∧ g y ≤ 2)
    (hu' : ∀ y ∈ Ioo b d, HasDerivAt u (w y / g y ^ 2) y)
    (hw' : ∀ y ∈ Ioo b d, HasDerivAt w (w' y) y) (hnn : ∀ y ∈ Ioo b d, 0 ≤ w' y)
    (S : Set ℝ) (hSm : MeasurableSet S) (hS : S ⊆ Ioo b d)
    (hSu : ∀ y ∈ S, R/2 < u y ∧ u y ≤ R) (hSw : ∀ y ∈ S, κ ≤ w' y) :
    volume S ≤ ENNReal.ofReal (8*R/V + 2*V/κ) := by
  have hwm : MonotoneOn w (Icc b d) := trav_mono hw hw' hnn
  have hIcc : ∀ y ∈ S, y ∈ Icc b d := fun y hy => Ioo_subset_Icc_self (hS hy)
  have hpw : Measurable (S.piecewise w (fun _ => 0)) :=
    ContinuousOn.measurable_piecewise (hw.mono (hS.trans Ioo_subset_Icc_self))
      continuousOn_const hSm
  set Sp := S ∩ {y | V < w y} with hSp
  set Sn := S ∩ {y | w y < -V} with hSn
  set S0 := S ∩ {y | -V ≤ w y ∧ w y ≤ V} with hS0
  have hcover : S ⊆ Sp ∪ Sn ∪ S0 := by
    intro y hy
    rcases lt_or_ge V (w y) with h1 | h1
    · exact Or.inl (Or.inl ⟨hy, h1⟩)
    rcases lt_or_ge (w y) (-V) with h2 | h2
    · exact Or.inl (Or.inr ⟨hy, h2⟩)
    exact Or.inr ⟨hy, h2, h1⟩
  have hp : volume Sp ≤ ENNReal.ofReal (2*R/V) := by
    apply trav_fast hR hV hu hwm hg hu' Sp (fun y hy => hS hy.1)
    · intro y1 h1 y2 h2 h12 c hc
      have hw1 : V < w y1 := h1.2
      have hcI : c ∈ Icc b d := ⟨le_trans (hS h1.1).1.le hc.1.le, (hc.2.trans (hS h2.1).2).le⟩
      have hwc : w y1 ≤ w c := hwm (hIcc y1 h1.1) hcI hc.1.le
      exact le_abs.2 (Or.inl (by linarith))
    · intro y hy; exact hSu y hy.1
  have hn : volume Sn ≤ ENNReal.ofReal (2*R/V) := by
    apply trav_fast hR hV hu hwm hg hu' Sn (fun y hy => hS hy.1)
    · intro y1 h1 y2 h2 h12 c hc
      have hw2 : w y2 < -V := h2.2
      have hcI : c ∈ Icc b d := ⟨le_trans (hS h1.1).1.le hc.1.le, (hc.2.trans (hS h2.1).2).le⟩
      have hwc : w c ≤ w y2 := hwm hcI (hIcc y2 h2.1) hc.2.le
      exact le_abs.2 (Or.inr (by linarith))
    · intro y hy; exact hSu y hy.1
  have h0 : volume S0 ≤ ENNReal.ofReal (2*V/κ) := by
    apply trav_mid hκ hw hw' hnn S0 ?_ (fun y hy => hS hy.1) (fun y hy => hy.2) (fun y hy => hSw y hy.1)
    have hS0eq : S0 = S ∩ {y | -V ≤ S.piecewise w (fun _ => 0) y ∧
        S.piecewise w (fun _ => 0) y ≤ V} := by
      ext y
      constructor
      · rintro ⟨hy, h⟩
        exact ⟨hy, by simpa [Set.piecewise_eq_of_mem _ _ _ hy] using h⟩
      · rintro ⟨hy, h⟩
        exact ⟨hy, by simpa [Set.piecewise_eq_of_mem _ _ _ hy] using h⟩
    rw [hS0eq]
    exact hSm.inter ((measurableSet_le measurable_const hpw).inter
      (measurableSet_le hpw measurable_const))
  have hsum : ENNReal.ofReal (2*R/V) + ENNReal.ofReal (2*R/V) + ENNReal.ofReal (2*V/κ)
      = ENNReal.ofReal (4*(R/V) + 2*V/κ) := by
    rw [← ENNReal.ofReal_add (div_nonneg (by linarith) hV.le) (div_nonneg (by linarith) hV.le),
      ← ENNReal.ofReal_add (by positivity) (div_nonneg (by linarith) hκ.le)]
    congr 1
    ring
  calc volume S ≤ volume (Sp ∪ Sn ∪ S0) := measure_mono hcover
    _ ≤ volume (Sp ∪ Sn) + volume S0 := measure_union_le _ _
    _ ≤ volume Sp + volume Sn + volume S0 := add_le_add_left (measure_union_le _ _) _
    _ ≤ ENNReal.ofReal (2*R/V) + ENNReal.ofReal (2*R/V) + ENNReal.ofReal (2*V/κ) :=
        add_le_add (add_le_add hp hn) h0
    _ = ENNReal.ofReal (4*(R/V) + 2*V/κ) := hsum
    _ ≤ ENNReal.ofReal (8*R/V + 2*V/κ) := by
        apply ENNReal.ofReal_le_ofReal
        have : 0 ≤ R/V := div_nonneg hR.le hV.le
        have e : 8*R/V = 8*(R/V) := by ring
        linarith

end RepulsiveChaos
