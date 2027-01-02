module

public import VPFPChaos.Tracking.Core.Close.Cls
public import VPFPChaos.Tracking.Core.Close.Mixed
public import VPFPChaos.Tracking.Core.Close.Slab
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Pairs `(f,g)` with `f s z = f t z - ∫ r in s..t, g r z`

`trkCL_I t f g` says that `f` and `g` lie in every class `P n` and that `f` is the backward
integral of `g` on `[0,t]`.  Directional derivatives preserve this property, and it gives
`ContDiffOn ℝ 1` of `f` on `[0,t] × V` (via the slab lemma).

Main declarations: `trkCL_ftc_within`, `trkCL_I`, `trkCL_I_deriv`, `trkCL_I_hasDerivWithin`,
`trkCL_I_contDiffOn`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.Core

open Set Filter Topology MeasureTheory
open scoped Interval

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Derivative of `r ↦ c - ∫ u in r..t, g u` within `[0,t]`. -/
theorem trkCL_ftc_within {g : ℝ → ℝ} {t s c : ℝ} (hc : ContinuousOn g (Icc 0 t))
    (hs : s ∈ Icc (0 : ℝ) t) :
    HasDerivWithinAt (fun r => c - ∫ u in r..t, g u) (g s) (Icc 0 t) s := by
  have hint : ∀ r ∈ Icc (0 : ℝ) t, IntervalIntegrable g volume 0 r := fun r hr =>
    (hc.mono (uIcc_subset_Icc ⟨le_rfl, hs.1.trans hs.2⟩ hr)).intervalIntegrable
  have hint' : ∀ r ∈ Icc (0 : ℝ) t, IntervalIntegrable g volume r t := fun r hr =>
    (hc.mono (uIcc_subset_Icc hr ⟨hs.1.trans hs.2, le_rfl⟩)).intervalIntegrable
  have hG : HasDerivWithinAt (fun r => (c - ∫ u in (0:ℝ)..t, g u) + ∫ u in (0:ℝ)..r, g u)
      (g s) (Icc 0 t) s := by
    have : Fact (s ∈ Icc (0 : ℝ) t) := ⟨hs⟩
    have := intervalIntegral.integral_hasDerivWithinAt_right (a := 0) (b := s) (s := Icc 0 t)
      (t := Icc 0 t) (hint s hs) (hc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc s)
      (hc s hs)
    exact this.const_add _
  refine hG.congr (fun r hr => ?_) ?_
  · have h1 := intervalIntegral.integral_add_adjacent_intervals (hint r hr) (hint' r hr)
    linarith
  · have h1 := intervalIntegral.integral_add_adjacent_intervals (hint s hs) (hint' s hs)
    linarith

/-- The class of pairs: `f` and `g` lie in every `P n`, and `f` is the backward integral of `g`. -/
def trkCL_I (t : ℝ) (f g : ℝ → V → ℝ) : Prop :=
  (∀ n : ℕ, trkCL_P (V := V) t n f) ∧ (∀ n : ℕ, trkCL_P (V := V) t n g) ∧
    ∀ s ∈ Icc (0 : ℝ) t, ∀ z : V, f s z = f t z - ∫ r in s..t, g r z

/-- Directional derivatives of a pair form a pair. -/
theorem trkCL_I_deriv {t : ℝ} {f g : ℝ → V → ℝ} (hI : trkCL_I t f g) (h : V) :
    trkCL_I t (fun s z => fderiv ℝ (f s) z h) (fun s z => fderiv ℝ (g s) z h) := by
  obtain ⟨hf, hg, hid⟩ := hI
  have hf1 := (trkCL_P_succ_def 0 f).mp (hf 1)
  have hg1 := (trkCL_P_succ_def 0 g).mp (hg 1)
  refine ⟨fun n => ?_, fun n => ?_, fun s hs z => ?_⟩
  · exact ((trkCL_P_succ_def n f).mp (hf (n + 1))).2.2 h
  · exact ((trkCL_P_succ_def n g).mp (hg (n + 1))).2.2 h
  · exact trkCL_mixed_identity (h := h) (fun s hs z => hid s hs z)
      (fun s hs w => hf1.2.1 s hs w) (fun r hr w => hg1.2.1 r hr w)
      ((trkCL_P_zero_def g).mp (hg 0)) ((trkCL_P_zero_def _).mp (hg1.2.2 h)) hs z

omit [NormedSpace ℝ V] in
/-- The backward-integral identity gives the derivative of `r ↦ f r z` within `[0,t]`. -/
theorem trkCL_hasDerivWithin_of_id {t : ℝ} {f g : ℝ → V → ℝ}
    (hg : ContinuousOn (fun p : ℝ × V => g p.1 p.2) (Icc 0 t ×ˢ univ))
    (hid : ∀ s ∈ Icc (0 : ℝ) t, ∀ z : V, f s z = f t z - ∫ r in s..t, g r z)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) t) (z : V) :
    HasDerivWithinAt (fun r => f r z) (g s z) (Icc 0 t) s := by
  have hc : ContinuousOn (fun u => g u z) (Icc 0 t) :=
    hg.comp (f := fun u : ℝ => (u, z)) (s := Icc 0 t) (by fun_prop)
      (fun u hu => ⟨hu, mem_univ _⟩)
  have hD := trkCL_ftc_within (c := f t z) hc hs
  exact hD.congr (fun r hr => hid r hr z) (hid s hs z)

/-- `C¹` of `f` on `[0,t] × V` for a pair `(f,g)`, when `t > 0`. -/
theorem trkCL_I_contDiffOn {t : ℝ} [FiniteDimensional ℝ V] (ht : 0 < t) {f g : ℝ → V → ℝ}
    (hI : trkCL_I t f g) :
    ContDiffOn ℝ 1 (fun p : ℝ × V => f p.1 p.2) (Icc 0 t ×ˢ univ) := by
  obtain ⟨hf, hg, hid⟩ := hI
  have hf1 := (trkCL_P_succ_def 0 f).mp (hf 1)
  have hft : ContinuousOn (fun p : ℝ × V => g p.1 p.2) (Icc 0 t ×ˢ univ) :=
    (trkCL_P_zero_def g).mp (hg 0)
  have hfz : ContinuousOn (fun p : ℝ × V => fderiv ℝ (f p.1) p.2) (Icc 0 t ×ˢ univ) := by
    refine trkCL_clm_continuousOn_of_basis (Module.finBasis ℝ V) _ (fun i => ?_)
    exact (trkCL_P_zero_def _).mp (hf1.2.2 (Module.finBasis ℝ V i))
  refine trkCL_contDiffOn_one_slab (F := fun p : ℝ × V => f p.1 p.2)
    (ft := fun p : ℝ × V => g p.1 p.2) (fz := fun p : ℝ × V => fderiv ℝ (f p.1) p.2)
    ht hft hfz (fun z s hs => trkCL_hasDerivWithin_of_id hft hid hs z) ?_
  intro s hs z
  exact (hf1.2.1 s hs z).hasFDerivAt

end VPFPChaos.Tracking.Core
