module

public import CoulombCutoff.Long.S4Pair.Defs
public import CoulombCutoff.Short.S4Average.Pairs
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! # Measurable acceleration tests for the short average -/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Set Filter Topology

private theorem shortAvg_continuous_clamp {N : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {tl : ℝ → Config N → Config N} (htl : ContinuousOn (fun q : ℝ × Config N => tl q.1 q.2)
      (Icc 0 T ×ˢ univ)) :
    Continuous (fun q : ℝ × Config N => tl (clampT T q.1) q.2) :=
  htl.comp_continuous (((continuous_clampT T).comp continuous_fst).prodMk continuous_snd)
    (fun q => ⟨clampT_mem hT q.1, mem_univ _⟩)

private theorem shortAvg_continuous_pathFamily {N : ℕ} {tl Ψ : ℝ → Config N → Config N}
    (htlc : Continuous (fun q : ℝ × Config N => tl q.1 q.2))
    (hΨc : Continuous (Function.uncurry Ψ)) :
    Continuous (Function.uncurry fun (p : ℝ × Config N) (s : ℝ) =>
      tl s (Ψ (s - p.1) p.2)) := by
  have h1 : Continuous fun q : (ℝ × Config N) × ℝ => Ψ (q.2 - q.1.1) q.1.2 :=
    hΨc.comp ((continuous_snd.sub (continuous_fst.comp continuous_fst)).prodMk
      (continuous_snd.comp continuous_fst))
  exact htlc.comp (continuous_snd.prodMk h1)

/-- A clamped globally measurable version of the shifted acceleration defect. -/
noncomputable def shortAvgClampedEv {N : ℕ} (e : PairEnv) (T : ℝ)
    (tl Ψ : ℝ → Config N → Config N) (q : ℝ × Config N) (i : Fin N) : Pos :=
  e.eVelPath (fun s => tl (clampT T s) (Ψ (s-q.1) q.2)) q.1 i

theorem shortAvgClampedEv_measurable {N : ℕ} (e : PairEnv) {T : ℝ}
    (hT : 0 ≤ T) {tl Ψ : ℝ → Config N → Config N}
    (htl : ContinuousOn (fun q : ℝ × Config N => tl q.1 q.2) (Icc 0 T ×ˢ univ))
    (hΨ0 : Ψ 0 = id) (hΨc : Continuous (Function.uncurry Ψ))
    (hE : Continuous fun q : ℝ × Pos => selfField e.ω e.f q.1 q.2) (i : Fin N) :
    Measurable (fun q => shortAvgClampedEv e T tl Ψ q i) := by
  let tlc : ℝ → Config N → Config N := fun s Z => tl (clampT T s) Z
  have hc : Continuous (fun q : ℝ × Config N => tlc q.1 q.2) := shortAvg_continuous_clamp hT htl
  have hvc : Continuous (Function.uncurry fun (p : ℝ × Config N) (s : ℝ) =>
      (tlc s (Ψ (s-p.1) p.2) i).2) :=
    continuous_snd.comp ((continuous_apply i).comp (shortAvg_continuous_pathFamily hc hΨc))
  have hd := (measurable_deriv_with_param hvc).comp (measurable_id.prodMk measurable_fst)
  have he : Measurable (fun q : ℝ × Config N =>
      selfField e.ω e.f q.1 (tlc q.1 q.2 i).1) :=
    hE.measurable.comp (measurable_fst.prodMk
      (measurable_fst.comp ((continuous_apply i).comp hc).measurable))
  have heq : ∀ q : ℝ × Config N, shortAvgClampedEv e T tl Ψ q i =
      deriv (fun s => (tlc s (Ψ (s-q.1) q.2) i).2) q.1 -
      selfField e.ω e.f q.1 (tlc q.1 q.2 i).1 := by
    intro q
    simp only [shortAvgClampedEv, PairEnv.eVelPath, sub_self, hΨ0, id_eq, tlc]
  simp_rw [heq]
  exact hd.sub he

theorem shortAvgClampedEv_eq {N : ℕ} (e : PairEnv) {T : ℝ}
    (tl Ψ : ℝ → Config N → Config N) (q : ℝ × Config N) (i : Fin N)
    (hq : q.1 ∈ Ioo (0 : ℝ) T) :
    shortAvgClampedEv e T tl Ψ q i = e.eVelPath (fun s => tl s (Ψ (s-q.1) q.2)) q.1 i := by
  have hd : (fun s => (tl (clampT T s) (Ψ (s-q.1) q.2) i).2) =ᶠ[𝓝 q.1]
      (fun s => (tl s (Ψ (s-q.1) q.2) i).2) := by
    filter_upwards [Icc_mem_nhds hq.1 hq.2] with s hs
    simp only [ clampT_of_mem hs]
  unfold shortAvgClampedEv PairEnv.eVelPath
  rw [hd.deriv_eq]
  simp only [
    clampT_of_mem (Ioo_subset_Icc_self hq)]

/-- Violating a uniform acceleration bound at some label is a jointly measurable
test on the open time interval. -/
theorem shortAvg_accel_bad_measurableSet {N : ℕ} (e : PairEnv) {T : ℝ}
    (hT : 0 ≤ T) {tl Ψ : ℝ → Config N → Config N}
    (htl : ContinuousOn (fun q : ℝ × Config N => tl q.1 q.2) (Icc 0 T ×ˢ univ))
    (hΨ0 : Ψ 0 = id) (hΨc : Continuous (Function.uncurry Ψ))
    (hE : Continuous fun q : ℝ × Pos => selfField e.ω e.f q.1 q.2) (A : ℝ) :
    MeasurableSet {q : ℝ × Config N | q.1 ∈ Ioo (0 : ℝ) T ∧
      ∃ i : Fin N, A < ‖e.eVelPath (fun s => tl s (Ψ (s-q.1) q.2)) q.1 i‖} := by
  have heq : {q : ℝ × Config N | q.1 ∈ Ioo (0 : ℝ) T ∧
      ∃ i : Fin N, A < ‖e.eVelPath (fun s => tl s (Ψ (s-q.1) q.2)) q.1 i‖} =
      (Ioo 0 T ×ˢ univ) ∩ ⋃ i : Fin N, {q | A < ‖shortAvgClampedEv e T tl Ψ q i‖} := by
    ext q
    simp only [mem_ofPred_eq, mem_inter_iff, mem_prod, mem_univ, and_true, mem_iUnion]
    refine and_congr_right fun hq => ?_
    simp only [shortAvgClampedEv_eq e tl Ψ q _ hq]
  rw [heq]
  exact (measurableSet_Ioo.prod MeasurableSet.univ).inter (MeasurableSet.iUnion fun i =>
    measurableSet_lt measurable_const (shortAvgClampedEv_measurable e hT htl hΨ0 hΨc hE i).norm)

/-- Finite omitted-set cardinality is measurable as soon as label membership is.
No jointly measurable choice in the ambient space of finite sets is needed. -/
theorem shortAvg_omitted_card_measurable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [DecidableEq ι] {G : Ω → Finset ι}
    (hG : ∀ i, MeasurableSet {q : Ω | i ∈ G q}) :
    Measurable (fun q => (↑((G q)ᶜ.card) : ℝ)) := by
  classical
  have heq : (fun q => (↑((G q)ᶜ.card) : ℝ)) =
      fun q => ∑ i : ι, if i ∉ G q then (1 : ℝ) else 0 := by
    funext q
    rw [← Finset.sum_filter]
    have hset : Finset.univ.filter (fun i : ι => i ∉ G q) = (G q)ᶜ := by
      ext i
      simp
    rw [hset]
    simp
  rw [heq]
  exact Finset.measurable_sum _ fun i _ =>
    Measurable.ite (hG i).compl measurable_const measurable_const

/-- All short-average acceleration and omitted-count tests can be turned into
one open-time measurable event, with arbitrary user-specified thresholds. -/
theorem shortAvg_accel_or_omitted_bad_measurableSet {N : ℕ} (e : PairEnv) {T : ℝ}
    (hT : 0 ≤ T) {tl Ψ : ℝ → Config N → Config N}
    (htl : ContinuousOn (fun q : ℝ × Config N => tl q.1 q.2) (Icc 0 T ×ˢ univ))
    (hΨ0 : Ψ 0 = id) (hΨc : Continuous (Function.uncurry Ψ))
    (hE : Continuous fun q : ℝ × Pos => selfField e.ω e.f q.1 q.2)
    (G : ℝ → Config N → Finset (Fin N))
    (hG : ∀ i, MeasurableSet {q : ℝ × Config N | i ∈ G q.1 q.2}) (A B : ℝ) :
    MeasurableSet {q : ℝ × Config N | q.1 ∈ Ioo (0 : ℝ) T ∧
      ((∃ i : Fin N, A < ‖e.eVelPath (fun s => tl s (Ψ (s-q.1) q.2)) q.1 i‖) ∨
        B < (↑((G q.1 (tl q.1 q.2))ᶜ.card) : ℝ))} := by
  let tlc : ℝ → Config N → Config N := fun s Z => tl (clampT T s) Z
  have hc : Continuous (fun q : ℝ × Config N => tlc q.1 q.2) := shortAvg_continuous_clamp hT htl
  have hcard := (shortAvg_omitted_card_measurable hG).comp (measurable_fst.prodMk hc.measurable)
  have heq : {q : ℝ × Config N | q.1 ∈ Ioo (0 : ℝ) T ∧
      ((∃ i : Fin N, A < ‖e.eVelPath (fun s => tl s (Ψ (s-q.1) q.2)) q.1 i‖) ∨
        B < (↑((G q.1 (tl q.1 q.2))ᶜ.card) : ℝ))} =
    {q : ℝ × Config N | q.1 ∈ Ioo (0 : ℝ) T ∧
      ∃ i : Fin N, A < ‖e.eVelPath (fun s => tl s (Ψ (s-q.1) q.2)) q.1 i‖} ∪
    ((Ioo 0 T ×ˢ univ) ∩ {q | B < (↑((G q.1 (tlc q.1 q.2))ᶜ.card) : ℝ)}) := by
    ext q
    simp only [mem_ofPred_eq, mem_union, mem_inter_iff, mem_prod, mem_univ, and_true]
    by_cases hq : q.1 ∈ Ioo (0 : ℝ) T
    · simp [hq, tlc, clampT_of_mem (Ioo_subset_Icc_self hq)]
    · simp [hq]
  rw [heq]
  exact (shortAvg_accel_bad_measurableSet e hT htl hΨ0 hΨc hE A).union
    ((measurableSet_Ioo.prod MeasurableSet.univ).inter (measurableSet_lt measurable_const hcard))

end CoulombCutoff
