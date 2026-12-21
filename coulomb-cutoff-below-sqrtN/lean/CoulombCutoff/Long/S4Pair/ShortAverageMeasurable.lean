module

public import CoulombCutoff.Long.S4Pair.Res
public import CoulombCutoff.Long.S3Shift.ExpLinear
public import CoulombCutoff.Short.S4Average.Pairs
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! # Measurable acceleration tests for the short average -/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Set Filter Topology
open scoped ENNReal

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

/-- Reducing the proof's subpower loss does not require changing the maximal
set in the statement: a row-good set for the smaller loss is admissible for
the larger one, hence the larger-loss maximal set omits no more labels. -/
theorem shortAvg_omitted_card_of_smaller_loss {N : ℕ} (e : PairEnv) (t : ℝ)
    (Z : Config N) {σ σ' : ℝ} (hN : 1 ≤ N) (hs : σ ≤ σ')
    {G G' : Finset (Fin N)} (hG : IsRowGoodLong e N t Z σ G)
    (hG' : IsMaximalRowGood e N t Z σ' G') :
    (G'ᶜ.card : ℝ) ≤ (Gᶜ.card : ℝ) := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hL : 1 ≤ lScale N := Real.one_le_rpow hn (by norm_num)
  have he : lScale N^σ ≤ lScale N^σ' := Real.rpow_le_rpow_of_exponent_le hL hs
  have hτ : 0 ≤ tauLong e.β e.κ N := by unfold tauLong lScale; positivity
  have hD : 0 ≤ D0Long e.κ N := by unfold D0Long lScale; positivity
  have hM : 0 ≤ MLong e.β N := by unfold MLong cutoffScale; positivity
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hG
  have hmono : IsRowGoodLong e N t Z σ' G :=
    ⟨h₁,h₂,h₃,fun i hi => (h₄ i hi).trans (ENNReal.ofReal_le_ofReal (by gcongr))⟩
  have hcard := hG'.2 G hmono
  have hie : G'ᶜ.card ≤ Gᶜ.card := by
    simpa [Finset.card_compl] using Nat.sub_le_sub_left hcard N
  exact_mod_cast hie

/-- Evaluate the actual shifted path near an interior time where the cutoff
is identically one. Its velocity defect is the input in the fixed-time
residual estimates; no derivative of the long correction is needed here. -/
theorem shortAvg_residual_along_actual {N : ℕ} (e : PairEnv) (hN : 2 ≤ N)
    (hf : IsClassicalVPSolution e.ω e.f) (hφ : IsVlasovCharacteristic e.ω e.f e.φ)
    (hχ : IsCutoffProfile e.χ) {C₀ : ℝ} (hK : IsCutoffKernel e.ω (cutoffScale e.β N) C₀ e.Kε)
    {Φ tl : ℝ → Config N → Config N} (hΦ : IsParticleFlow e.Kε Φ)
    {Cb cc c₁ T t : ℝ} (htl : e.IsShiftMap Cb cc c₁ T N tl)
    (Z₀ : Config N) (ht : t ∈ Ioo (0 : ℝ) T)
    (hnear : ∀ᶠ s in 𝓝 t,
      shiftCutoff e.sctx Cb (cutoffScale e.β N) cc (mLong e.β e.κ N) s (Φ s Z₀) = 1)
    (hY : DifferentiableAt ℝ (fun s => tl s (Φ s Z₀)) t)
    (hpair : ∀ i j : Fin N, i ≠ j →
      DifferentiableAt ℝ (fun p : ℝ × Phase × Phase => e.dik N p.1 p.2.1 p.2.2)
        (t, tl t (Φ t Z₀) i, tl t (Φ t Z₀) j)) :
    e.ResidualEq N t (tl t (Φ t Z₀))
      (fun i => e.eVelPath (fun s => tl s (Φ s Z₀)) t i) := by
  refine ei_decomposition e N hN hf hφ hχ C₀ hK Φ hΦ Z₀ (fun s => tl s (Φ s Z₀)) t ?_ hY hpair
  filter_upwards [hnear, Ioo_mem_nhds ht.1 ht.2] with s hcut hs i
  have hh := ((htl s (Ioo_subset_Icc_self hs) (Φ s Z₀)).2 i)
  rw [hcut, one_smul] at hh
  exact hh

/-- Good original marks bound every shifted (B_i) through the enlarged
(B_i^+) row. Only the relative reference-path comparison is needed to move
that estimate between the two configurations. -/
theorem shortAvg_shifted_Bi_le {N : ℕ} (e : PairEnv) {Cb σ Cσ c₀ C₁ C₂ CΛ t : ℝ}
    {Z Zn : Config N} (hZ : e.orig N t Zn = Z)
    (hi : Zn ∈ ShiftImage e.sctx e.Kε (vlasovMeasure e.g t) e.β e.κ Cb σ Cσ c₀ C₁ C₂ CΛ t N)
    (hχ : IsCutoffProfile e.χ) (hCb : 0 ≤ Cb) (hN : 1 ≤ N)
    (hχ' : ∀ x, x ≤ 1 + cutoffScale e.β N / (16*mLong e.β e.κ N) → 1/2 ≤ e.χ x)
    (hcont : ∀ i j, Continuous fun s : ℝ => e.sctx.relPos t (-s) (Zn i) (Zn j))
    (hcont' : ∀ i j, Continuous fun s : ℝ => e.sctx.relPos t (-s) (Z i) (Z j))
    (hclose : ∀ i j s, s ∈ Icc 0 (mLong e.β e.κ N) →
      ‖e.sctx.relPos t (-s) (Zn i) (Zn j) - e.sctx.relPos t (-s) (Z i) (Z j)‖ ≤
        cutoffScale e.β N/4) (i : Fin N) :
    e.Bi Cb N t Zn i ≤ 4*Cσ*lScale N^σ*(mLong e.β e.κ N*M1Long e.β N) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hε : 0 < cutoffScale e.β N := Real.rpow_pos_of_pos hn _
  have hm : 0 < mLong e.β e.κ N := Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hn _) _
  have hg := hi.1
  change ShiftGood e.sctx e.β e.κ Cb σ Cσ c₀ C₁ C₂ t (e.orig N t Zn) at hg
  rw [hZ] at hg
  have hb := hg.2.2.1 i
  calc
    _ ≤ 4 * e.sctx.bPlusRow Cb (cutoffScale e.β N) (mLong e.β e.κ N) t Z i := by
      unfold PairEnv.Bi AvgCtx.bRow AvgCtx.bPlusRow
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => e.sctx.bPair_le_four_bPlusPair hχ hCb hε N hm hχ' t
        (Zn i) (Zn j) (Z i) (Z j) (hcont i j) (hcont' i j) (hclose i j)
    _ ≤ _ := (mul_le_mul_of_nonneg_left hb (by norm_num)).trans_eq (by ring)

/-- Add a bounded good-time row cost and a polynomial bad-time cost to a separate
pathwise retained-pair bound. The actual cost need not be measurable. -/
theorem shortAvg_lintegral_split_good_bad {μ : Measure ℝ} {S E : Set ℝ}
    (hS : MeasurableSet S) (hE : MeasurableSet E)
    {A B : ℝ≥0∞} (cost tail : ℝ → ℝ≥0∞)
    (hgood : ∀ t ∈ S, t ∉ E → cost t ≤ A + tail t)
    (hbad : ∀ t ∈ S, t ∈ E → cost t ≤ B) :
    (∫⁻ t in S, cost t ∂μ) ≤ A*μ S + B*μ E + (∫⁻ t in S, tail t ∂μ) := by
  let U := E.indicator (fun _ : ℝ => B)
  have hU : Measurable U := measurable_const.indicator hE
  have hd : ∀ t ∈ S, cost t ≤ A + U t + tail t := by
    intro t ht
    by_cases he : t ∈ E
    · simp only [U, Set.indicator_of_mem he]
      exact (hbad t ht he).trans ((le_add_of_nonneg_left  (show (0 : ℝ≥0∞) ≤ A from bot_le)).trans (le_add_of_nonneg_right  (show (0 : ℝ≥0∞) ≤ tail t from bot_le)))
    · simpa only [U, Set.indicator_of_notMem he, add_zero] using hgood t ht he
  refine (setLIntegral_mono' hS hd).trans ?_
  have hm : Measurable (fun t => A+U t) := measurable_const.add hU
  have hadd : (∫⁻ t in S, A+U t+tail t ∂μ) =
      (∫⁻ t in S, A+U t ∂μ) + (∫⁻ t in S, tail t ∂μ) := lintegral_add_left hm tail
  have hadd' : (∫⁻ t in S, A+U t ∂μ) =
      (∫⁻ _ in S, A ∂μ) + (∫⁻ t in S, U t ∂μ) := lintegral_add_left measurable_const U
  rw [hadd, hadd', setLIntegral_const]
  dsimp only [U]
  rw [setLIntegral_indicator hE, setLIntegral_const]
  exact add_le_add (add_le_add le_rfl (mul_le_mul' le_rfl (measure_mono inter_subset_left))) le_rfl

end CoulombCutoff
