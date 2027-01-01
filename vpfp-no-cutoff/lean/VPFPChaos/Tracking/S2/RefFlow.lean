module

public import VPFPChaos.Tracking.S2.GlobalFlow
public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.Normed.Group.Bounded

/-!
# The fixed-noise reference flow equation (S2)

This file relates the integral equation `trkS2IsRefFrom` with the Carathéodory flow of the
transformed field `(x, η) ↦ (η + √(2ν)(p(r) - p(s)), E_r(x))`, constructs the flow map
`trkS2_flowMap`, and proves `trkS2FlowEq` (the existence/flow-equation part of `trkS2Flow`).
-/

@[expose] public section

namespace VPFPChaos.Tracking.S2

open CoulombCutoff MeasureTheory Set Metric Filter Topology
open VPFPChaos.Tracking.Interface
open scoped NNReal ENNReal

/-- The velocity shift `√(2ν) (p(r) - p(s))`. -/
noncomputable def trkS2_noise (ν : ℝ) (p : C(ℝ≥0, Pos)) (s r : ℝ) : Pos :=
  (Real.sqrt (2 * ν) : ℝ) • (noiseAt p r - noiseAt p s)

lemma trkS2_noise_continuous (ν : ℝ) (p : C(ℝ≥0, Pos)) (s : ℝ) :
    Continuous (fun r : ℝ => trkS2_noise ν p s r) := by
  unfold trkS2_noise noiseAt
  have h1 : Continuous (fun r : ℝ => p r.toNNReal) :=
    p.continuous.comp continuous_real_toNNReal
  have h2 : Continuous (fun r : ℝ => p r.toNNReal - p s.toNNReal) :=
    h1.sub (continuous_const : Continuous fun _ : ℝ => p s.toNNReal)
  exact (continuous_const (y := (Real.sqrt (2 * ν) : ℝ))).smul h2

lemma trkS2_noise_zero (ν : ℝ) (p : C(ℝ≥0, Pos)) (s : ℝ) :
    trkS2_noise ν p s s = 0 := by
  simp [trkS2_noise]

/-- The transformed reference field on `[0,T]` (clamped in time outside `[0,T]`). -/
noncomputable def trkS2_refField (T ν : ℝ) (E : ℝ → Pos → Pos) (p : C(ℝ≥0, Pos)) (s : ℝ) :
    ℝ → Phase → Phase :=
  fun r z =>
    let r' := trkS2_clamp 0 T r
    (z.2 + trkS2_noise ν p s r', E r' z.1)

/-- Uniform bounds and Carathéodory regularity of a field `E` on `[0,T]`. -/
structure trkS2_FieldData (T C₀ : ℝ) (E : ℝ → Pos → Pos) : Prop where
  bounded : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos, ‖E t x‖ ≤ C₀
  lip : ∀ t ∈ Icc (0 : ℝ) T, ∀ x y : Pos, ‖E t x - E t y‖ ≤ C₀ * ‖x - y‖
  cont : ∀ t ∈ Icc (0 : ℝ) T, Continuous (fun x : Pos => E t x)
  meas : ∀ x : Pos, Measurable (fun t : ℝ => E t x)

lemma trkS2_intervals_fst {f : ℝ → Phase} {a b : ℝ}
    (h : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun r => (f r).1) volume a b := by
  rw [intervalIntegrable_iff] at h ⊢
  have h' := (ContinuousLinearMap.fst ℝ Pos Pos).integrableOn_comp h
  simpa [Function.comp_def] using h'

lemma trkS2_intervals_snd {f : ℝ → Phase} {a b : ℝ}
    (h : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun r => (f r).2) volume a b := by
  rw [intervalIntegrable_iff] at h ⊢
  have h' := (ContinuousLinearMap.snd ℝ Pos Pos).integrableOn_comp h
  simpa [Function.comp_def] using h'

lemma trkS2_integral_fst {f : ℝ → Phase} {a b : ℝ}
    (h : IntervalIntegrable f volume a b) :
    (∫ r in a..b, f r).1 = ∫ r in a..b, (f r).1 := by
  have h' := (ContinuousLinearMap.fst ℝ Pos Pos).intervalIntegral_comp_comm (μ := volume) h
  exact h'.symm

lemma trkS2_integral_snd {f : ℝ → Phase} {a b : ℝ}
    (h : IntervalIntegrable f volume a b) :
    (∫ r in a..b, f r).2 = ∫ r in a..b, (f r).2 := by
  have h' := (ContinuousLinearMap.snd ℝ Pos Pos).intervalIntegral_comp_comm (μ := volume) h
  exact h'.symm

lemma trkS2_refField_fieldBound {T C₀ ν s : ℝ} (hT : 0 ≤ T) (_hν : 0 ≤ ν)
    {E : ℝ → Pos → Pos} (hE : trkS2_FieldData T C₀ E)
    (p : C(ℝ≥0, Pos)) (_hs : 0 ≤ s) (_hsT : s ≤ T) :
    ∃ L M, trkS2_FieldBound (trkS2_refField T ν E p s) T L M := by
  classical
  have hC₀ : 0 ≤ C₀ := (norm_nonneg (E 0 0)).trans (hE.bounded 0 ⟨le_rfl, hT⟩ 0)
  set L : ℝ := max 1 C₀
  have hL1 : 1 ≤ L := le_max_left _ _
  have hLC : C₀ ≤ L := le_max_right _ _
  have hLnn : 0 ≤ L := by linarith
  have hqcont : Continuous (fun r : ℝ => trkS2_noise ν p s r) := trkS2_noise_continuous ν p s
  obtain ⟨Q, hQ⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    hqcont.continuousOn
  set M : ℝ := max Q C₀
  have hmem : ∀ r ∈ Icc (0 : ℝ) T, trkS2_clamp 0 T r = r := fun r hr => trkS2_clamp_eq hT hr
  refine ⟨L, M, ?_⟩
  refine ⟨?_, ?_, ?_, hLnn⟩
  · constructor
    · intro z
      unfold trkS2_refField
      have hcl : Continuous (fun r : ℝ => trkS2_clamp 0 T r) := trkS2_clamp_continuous 0 T
      have h1 : Measurable (fun r : ℝ => z.2 + trkS2_noise ν p s (trkS2_clamp 0 T r)) :=
        measurable_const.add (hqcont.comp hcl).measurable
      have h2 : Measurable (fun r : ℝ => E (trkS2_clamp 0 T r) z.1) :=
        (hE.meas z.1).comp hcl.measurable
      exact h1.prodMk h2
    · intro r
      unfold trkS2_refField
      have hr : trkS2_clamp 0 T r ∈ Icc (0 : ℝ) T := trkS2_clamp_mem hT r
      have h1 : Continuous (fun z : Phase => z.2 + trkS2_noise ν p s (trkS2_clamp 0 T r)) :=
        continuous_snd.add continuous_const
      have h2 : Continuous (fun z : Phase => E (trkS2_clamp 0 T r) z.1) :=
        (hE.cont _ hr).comp continuous_fst
      exact h1.prodMk h2
  · intro r hr z z'
    have hr' : trkS2_clamp 0 T r = r := hmem r hr
    have hFst : (trkS2_refField T ν E p s r z - trkS2_refField T ν E p s r z').1 =
        z.2 - z'.2 := by
      simp only [trkS2_refField, Prod.fst_sub]
      abel
    have hSnd : (trkS2_refField T ν E p s r z - trkS2_refField T ν E p s r z').2 =
        E r z.1 - E r z'.1 := by
      simp only [trkS2_refField, Prod.snd_sub]
      rw [hr']
    rw [Prod.norm_def, hFst, hSnd]
    have hn1 : ‖z.1 - z'.1‖ ≤ ‖z - z'‖ := by
      simpa using norm_fst_le (z - z')
    have hn2 : ‖z.2 - z'.2‖ ≤ ‖z - z'‖ := by
      simpa using norm_snd_le (z - z')
    have hmax1 : ‖z.2 - z'.2‖ ≤ L * ‖z - z'‖ := by
      have hn0 : 0 ≤ ‖z - z'‖ := norm_nonneg _
      have hLzz : ‖z - z'‖ ≤ L * ‖z - z'‖ := by nlinarith
      exact hn2.trans hLzz
    have hmax2 : ‖E r z.1 - E r z'.1‖ ≤ L * ‖z - z'‖ := by
      have hEl := hE.lip r hr z.1 z'.1
      have hC : C₀ * ‖z.1 - z'.1‖ ≤ L * ‖z - z'‖ :=
        mul_le_mul hLC hn1 (norm_nonneg _) hLnn
      exact hEl.trans hC
    exact max_le hmax1 hmax2
  · intro r hr
    have hr' : trkS2_clamp 0 T r = r := hmem r hr
    have h1 : ‖trkS2_noise ν p s r‖ ≤ Q := hQ r hr
    have h2 : ‖E r 0‖ ≤ C₀ := hE.bounded r hr 0
    have hval : trkS2_refField T ν E p s r 0 = (trkS2_noise ν p s r, E r 0) := by
      simp [trkS2_refField, hr']
    rw [hval, Prod.norm_def]
    exact max_le (h1.trans (le_max_left _ _)) (h2.trans (le_max_right _ _))

/-- A solution of the transformed field equation yields a solution of `trkS2IsRefFrom`. -/
lemma trkS2_isRefFrom_of_fieldSol {T ν s t : ℝ} {E : ℝ → Pos → Pos} {p : C(ℝ≥0, Pos)}
    {y : ℝ → Phase} (hy : trkS2_IsSolOn (trkS2_refField T ν E p s) s T y)
    (hs : 0 ≤ s) (ht : t ∈ Icc s T) :
    trkS2IsRefFrom ν E s t (y s) p
      (fun u : ℝ => ((y u).1, (y u).2 + trkS2_noise ν p s u)) := by
  have hT : 0 ≤ T := hs.trans (ht.1.trans ht.2)
  have hsub : Icc s t ⊆ Icc s T := fun u hu => ⟨hu.1, hu.2.trans ht.2⟩
  have hycont : ContinuousOn y (Icc s t) := hy.continuousOn.mono hsub
  have hqcont : Continuous (fun u : ℝ => trkS2_noise ν p s u) := trkS2_noise_continuous ν p s
  have hγcont : ContinuousOn (fun u : ℝ => ((y u).1, (y u).2 + trkS2_noise ν p s u))
      (Icc s t) := by
    have h1 : ContinuousOn (fun u : ℝ => (y u).1) (Icc s t) :=
      continuous_fst.comp_continuousOn hycont
    have h2 : ContinuousOn (fun u : ℝ => (y u).2 + trkS2_noise ν p s u) (Icc s t) :=
      (continuous_snd.comp_continuousOn hycont).add hqcont.continuousOn
    exact h1.prodMk h2
  have hsub_u : uIcc s t ⊆ uIcc s T := by
    rw [uIcc_of_le ht.1, uIcc_of_le hy.1]
    exact Icc_subset_Icc le_rfl ht.2
  have hintY : IntervalIntegrable (fun r => trkS2_refField T ν E p s r (y r)) volume s t :=
    hy.integrable.mono_set hsub_u
  have hintY2 : IntervalIntegrable
      (fun r => (trkS2_refField T ν E p s r (y r)).2) volume s t :=
    trkS2_intervals_snd hintY
  have hintE : IntervalIntegrable (fun r => E r ((fun u => ((y u).1,
      (y u).2 + trkS2_noise ν p s u)) r).1) volume s t := by
    refine hintY2.congr_ae ?_
    rw [uIoc_of_le ht.1]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr0
    have hr : r ∈ Icc s t := ⟨hr0.1.le, hr0.2⟩
    have hrT : r ∈ Icc (0 : ℝ) T := ⟨hs.trans hr.1, hr.2.trans ht.2⟩
    have hcl : trkS2_clamp 0 T r = r := trkS2_clamp_eq hT hrT
    simp [trkS2_refField, hcl]
  refine ⟨hγcont, hintE, ?_, ?_, ?_⟩
  · apply Prod.ext
    · simp
    · simp [trkS2_noise_zero]
  · intro u hu
    have huT : u ∈ Icc s T := ⟨hu.1, hu.2.trans ht.2⟩
    have hEq := hy.eq huT
    have hsub_uI : uIcc s u ⊆ uIcc s T := by
      rw [uIcc_of_le hu.1, uIcc_of_le hy.1]
      exact Icc_subset_Icc le_rfl huT.2
    have hint_u : IntervalIntegrable (fun r => trkS2_refField T ν E p s r (y r))
        volume s u := hy.integrable.mono_set hsub_uI
    calc ((fun u : ℝ => ((y u).1, (y u).2 + trkS2_noise ν p s u)) u).1 = (y u).1 := rfl
      _ = (y s).1 + (∫ r in s..u, trkS2_refField T ν E p s r (y r)).1 := by
          rw [hEq]; rfl
      _ = (y s).1 + ∫ r in s..u, (trkS2_refField T ν E p s r (y r)).1 := by
          rw [trkS2_integral_fst hint_u]
      _ = (y s).1 + ∫ r in s..u,
          ((fun u : ℝ => ((y u).1, (y u).2 + trkS2_noise ν p s u)) r).2 := by
          congr 1
          refine intervalIntegral.integral_congr ?_
          intro r hr
          rw [uIcc_of_le hu.1] at hr
          have hrT : r ∈ Icc (0 : ℝ) T := ⟨hs.trans hr.1, (hr.2.trans hu.2).trans ht.2⟩
          have hcl : trkS2_clamp 0 T r = r := trkS2_clamp_eq hT hrT
          simp [trkS2_refField, hcl]
  · intro u hu
    have huT : u ∈ Icc s T := ⟨hu.1, hu.2.trans ht.2⟩
    have hEq := hy.eq huT
    have hsub_uI : uIcc s u ⊆ uIcc s T := by
      rw [uIcc_of_le hu.1, uIcc_of_le hy.1]
      exact Icc_subset_Icc le_rfl huT.2
    have hint_u : IntervalIntegrable (fun r => trkS2_refField T ν E p s r (y r))
        volume s u := hy.integrable.mono_set hsub_uI
    have hint_u2 : IntervalIntegrable
        (fun r => (trkS2_refField T ν E p s r (y r)).2) volume s u :=
      trkS2_intervals_snd hint_u
    have hcongE : ∫ r in s..u, (trkS2_refField T ν E p s r (y r)).2 =
        ∫ r in s..u, E r ((fun u : ℝ => ((y u).1,
          (y u).2 + trkS2_noise ν p s u)) r).1 := by
      refine intervalIntegral.integral_congr ?_
      intro r hr
      rw [uIcc_of_le hu.1] at hr
      have hrT : r ∈ Icc (0 : ℝ) T := ⟨hs.trans hr.1, (hr.2.trans hu.2).trans ht.2⟩
      have hcl : trkS2_clamp 0 T r = r := trkS2_clamp_eq hT hrT
      simp [trkS2_refField, hcl]
    calc ((fun u : ℝ => ((y u).1, (y u).2 + trkS2_noise ν p s u)) u).2
        = (y u).2 + trkS2_noise ν p s u := rfl
      _ = ((y s).2 + (∫ r in s..u, trkS2_refField T ν E p s r (y r)).2) +
            trkS2_noise ν p s u := by rw [hEq]; rfl
      _ = (y s).2 + (∫ r in s..u, (trkS2_refField T ν E p s r (y r)).2) +
            trkS2_noise ν p s u := by rw [trkS2_integral_snd hint_u]
      _ = (y s).2 + (∫ r in s..u, E r ((fun u : ℝ => ((y u).1,
            (y u).2 + trkS2_noise ν p s u)) r).1) + trkS2_noise ν p s u := by
          rw [hcongE]
      _ = (y s).2 + (∫ r in s..u, E r ((fun u : ℝ => ((y u).1,
            (y u).2 + trkS2_noise ν p s u)) r).1) +
            Real.sqrt (2 * ν) • (noiseAt p u - noiseAt p s) := rfl

/-- A chosen uniform field bound for the transformed reference field. -/
noncomputable def trkS2_refFieldBound {T C₀ ν : ℝ} {E : ℝ → Pos → Pos}
    (hE : trkS2_FieldData T C₀ E) (hT : 0 ≤ T) (hν : 0 ≤ ν)
    (p : C(ℝ≥0, Pos)) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) :
    { F : ℝ × ℝ // trkS2_FieldBound (trkS2_refField T ν E p s) T F.1 F.2 } :=
  let h := trkS2_refField_fieldBound hT hν hE p hs.1 hs.2
  let L := Classical.choose h
  let h' := Classical.choose_spec h
  let M := Classical.choose h'
  ⟨(L, M), Classical.choose_spec h'⟩

/-- Chosen global solution of the transformed reference field on `[s,T]`. -/
noncomputable def trkS2_refFlow {T C₀ ν : ℝ} {E : ℝ → Pos → Pos}
    (hE : trkS2_FieldData T C₀ E) (hT : 0 ≤ T) (hν : 0 ≤ ν)
    (p : C(ℝ≥0, Pos)) (s : ℝ) (z : Phase) : ℝ → Phase :=
  if hs : s ∈ Icc (0 : ℝ) T then
    Classical.choose
      (trkS2_exists_globalSol (trkS2_refFieldBound hE hT hν p s hs).2 hs.1 hs.2 z)
  else fun _ => z

lemma trkS2_refFlow_spec {T C₀ ν : ℝ} {E : ℝ → Pos → Pos}
    (hE : trkS2_FieldData T C₀ E) (hT : 0 ≤ T) (hν : 0 ≤ ν)
    (p : C(ℝ≥0, Pos)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) T) (z : Phase) :
    trkS2_IsSolOn (trkS2_refField T ν E p s) s T (trkS2_refFlow hE hT hν p s z) ∧
      trkS2_refFlow hE hT hν p s z s = z ∧
      Measurable (trkS2_refFlow hE hT hν p s z) := by
  unfold trkS2_refFlow
  rw [dif_pos hs]
  exact Classical.choose_spec
    (trkS2_exists_globalSol (trkS2_refFieldBound hE hT hν p s hs).2 hs.1 hs.2 z)

/-- The fixed-noise reference flow map obtained from the chosen global solutions. -/
noncomputable def trkS2_flowMap {T C₀ ν : ℝ} {E : ℝ → Pos → Pos}
    (hE : trkS2_FieldData T C₀ E) (hT : 0 ≤ T) (hν : 0 ≤ ν) :
    C(ℝ≥0, Pos) → ℝ → ℝ → Phase → Phase :=
  fun p s t z =>
    if h : s ∈ Icc (0 : ℝ) T ∧ t ∈ Icc s T then
      let y := trkS2_refFlow hE hT hν p s z
      ((y t).1, (y t).2 + trkS2_noise ν p s t)
    else z

/-- The chosen flow map satisfies the reference flow equation `trkS2FlowEq`. -/
theorem trkS2_flowMap_flowEq {T C₀ ν : ℝ} {E : ℝ → Pos → Pos}
    (hE : trkS2_FieldData T C₀ E) (hT : 0 ≤ T) (hν : 0 ≤ ν) :
    trkS2FlowEq ν E T (trkS2_flowMap hE hT hν) := by
  intro p s t hs hst htT z
  have hsT : s ≤ T := hst.trans htT
  have hs_mem : s ∈ Icc (0 : ℝ) T := ⟨hs, hsT⟩
  have ht_mem : t ∈ Icc s T := ⟨hst, htT⟩
  set y := trkS2_refFlow hE hT hν p s z
  have hspec := trkS2_refFlow_spec hE hT hν p hs_mem z
  refine ⟨fun u : ℝ => ((y u).1, (y u).2 + trkS2_noise ν p s u), ?_, ?_⟩
  · have hγ := trkS2_isRefFrom_of_fieldSol hspec.1 hs ht_mem
    rwa [hspec.2.1] at hγ
  · simp only [trkS2_flowMap]
    rw [dif_pos ⟨hs_mem, ht_mem⟩]

end VPFPChaos.Tracking.S2
