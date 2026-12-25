module

public import ChaosF.Setting.Law
public import ChaosF.Final.Proofs.FinDens
public import RepulsiveChaos.Infra.Flow

/-! # TAG: the tagged core bound `main_tagged_core`, from `main_trajectories` (Coulomb-739.tex L186-189)

`tag_core_of` takes the open statement `main_trajectories` as an explicit hypothesis `hTr` (copied verbatim) and proves the bound
`P{∃ j ≠ i, ∃ t ∈ [0,T], |X_i(t) - X_j(t)| ≤ ε} ≤ C N ε²`, `ε = coreRadius β N`.

Argument: on the good event of `TrajectoryGood` (for some reference flow `φ`), `#C(ε) ≤ C N² ε²`, hence the number of particles
`i` with an encounter is `≤ 2 #C(ε)`. The laws are invariant under permutations of the labels and the flow is equivariant, so the
`N` events have the same probability `p_E`; integrating the count gives `N p_E ≤ 2 C N² ε² + N μ(bad)`.
Finally `μ(bad) ≤ C e^{-c p}` and `e^{-c p} ≤ K N^{-1/2} ≤ K N ε²` (`ε² = N^{-2β}`, `β ≤ 3/4`).

Auxiliary facts (`tag_*`) are proved here from `bf_flow_general`, `fin_flow_perm` (`FinDens`), the product law and
`RepulsiveChaos.referenceFlow_exists`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal
open scoped Classical Topology

/-- `E_i`: the particle `i` comes within distance `ε` of another particle at some time of `[0,T]`. -/
def tagEnc (ζ : ℝ → ℝ) (β T ε : ℝ) {N : ℕ} (i : Fin N) : Set (Config N) :=
  {Z | ∃ j, j ≠ i ∧ ∃ t ∈ Icc 0 T, ‖(particleFlow ζ β t Z i).1 - (particleFlow ζ β t Z j).1‖ ≤ ε}

/-- Each particle with an encounter is an endpoint of an encounter pair: `#{i | Z ∈ E_i} ≤ 2 #C(r)`. Deterministic. -/
theorem tag_card_le (ζ : ℝ → ℝ) (β T r : ℝ) {N : ℕ} (Z : Config N) :
    (Finset.univ.filter fun i : Fin N => Z ∈ tagEnc ζ β T r i).card ≤ 2 * (encounterPairs ζ β T r Z).card := by
  classical
  set P := encounterPairs ζ β T r Z with hP
  have hsub : Finset.univ.filter (fun i : Fin N => Z ∈ tagEnc ζ β T r i) ⊆ P.image Prod.fst ∪ P.image Prod.snd := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, tagEnc, mem_setOf_eq] at hi
    obtain ⟨j, hji, t, ht, hd⟩ := hi
    rcases lt_or_gt_of_ne hji with h | h
    · refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨(j, i), ?_, rfl⟩)
      rw [hP]
      unfold encounterPairs
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h, t, ht, by rw [norm_sub_rev]; exact hd⟩
    · refine Finset.mem_union_left _ (Finset.mem_image.2 ⟨(i, j), ?_, rfl⟩)
      rw [hP]
      unfold encounterPairs
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h, t, ht, hd⟩
  calc _ ≤ (P.image Prod.fst ∪ P.image Prod.snd).card := Finset.card_le_card hsub
    _ ≤ (P.image Prod.fst).card + (P.image Prod.snd).card := Finset.card_union_le _ _
    _ ≤ P.card + P.card := add_le_add Finset.card_image_le Finset.card_image_le
    _ = 2 * P.card := by ring

/-- The core force is a flow kernel for every positive radius (`bf_barrierForce_of_formula`, as in `LikSpeedCap`). -/
theorem tag_flowKernel (ζ : ℝ → ℝ) (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) : General.FlowKernel (coreForce ζ ε) :=
  ChaosF.BarrierProofs.bf_barrierForce_of_formula (coreForce ζ ε) sigmaStar
    (by unfold sigmaStar eta; norm_num) (by unfold sigmaStar eta; norm_num) ζ hζ ε hε.le
    (fun x => by unfold coreForce coreProfile; rw [if_neg hε.ne'])

/-- The Newton flow is jointly measurable in `(t, Z)` (`bf_flow_general`; `particleFlow` is `General.flow` of the core force). -/
theorem tag_flow_meas (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    Measurable (fun p : ℝ × Config N => particleFlow ζ β p.1 p.2) := by
  have hr : 0 < coreRadius β N := by
    unfold coreRadius
    exact Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
  exact (ChaosF.BarrierProofs.bf_flow_general _ (tag_flowKernel ζ hζ hr) N hN).2.2.2.1

/-- For each configuration the Newton flow is continuous in time (a solution of the ODE, or the identity off the good set). -/
theorem tag_flow_cont {N : ℕ} (ζ : ℝ → ℝ) (β : ℝ) (Z : Config N) :
    Continuous (fun t => particleFlow ζ β t Z) := by
  by_cases h : Z ∈ goodInitial ζ β
  · have hc : (fun t => particleFlow ζ β t Z) = fun t => Classical.choose h t := by
      funext t; unfold particleFlow; rw [dif_pos h]
    rw [hc]
    have hd : ∀ t, HasDerivAt (Classical.choose h) (newtonField ζ β (Classical.choose h t)) t :=
      (Classical.choose_spec h).2.2
    exact continuous_iff_continuousAt.2 fun t => (hd t).continuousAt
  · have hc : (fun t => particleFlow ζ β t Z) = fun _ => Z := by
      funext t; unfold particleFlow; rw [dif_neg h]
    rw [hc]; exact continuous_const

/-- A measurable event `∃ t ∈ [a,b], g t ω ≤ 0` for `g` continuous in `t`: the infimum is over a countable dense family. -/
theorem tag_exists_meas {Ω : Type*} [MeasurableSpace Ω] {a b : ℝ} (hab : a ≤ b) (g : ℝ → Ω → ℝ)
    (hg : ∀ t, Measurable (g t)) (hc : ∀ ω, ContinuousOn (fun t => g t ω) (Icc a b)) :
    MeasurableSet {ω | ∃ t ∈ Icc a b, g t ω ≤ 0} := by
  have hcl_mem : ∀ q : ℚ, max a (min b (q : ℝ)) ∈ Icc a b := fun q =>
    ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have hcl_near : ∀ t ∈ Icc a b, ∀ q : ℚ, |max a (min b (q : ℝ)) - t| ≤ |(q : ℝ) - t| := by
    intro t ht q
    have h1 : t - |(q : ℝ) - t| ≤ min b (q : ℝ) :=
      le_min (by linarith [ht.2, abs_nonneg ((q : ℝ) - t)]) (by linarith [neg_abs_le ((q : ℝ) - t)])
    have h2 : min b (q : ℝ) ≤ (q : ℝ) := min_le_right _ _
    have h3 : max a (min b (q : ℝ)) ≤ t + |(q : ℝ) - t| :=
      max_le (by linarith [ht.1, abs_nonneg ((q : ℝ) - t)]) (by linarith [le_abs_self ((q : ℝ) - t)])
    have h4 : min b (q : ℝ) ≤ max a (min b (q : ℝ)) := le_max_right _ _
    rw [abs_le]; constructor <;> linarith
  have hdense : ∀ t ∈ Icc a b, ∀ δ > 0, ∃ q : ℚ, |max a (min b (q : ℝ)) - t| < δ := by
    intro t ht δ hδ
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show t - δ < t + δ by linarith)
    refine ⟨q, lt_of_le_of_lt (hcl_near t ht q) ?_⟩
    rw [abs_lt]; constructor <;> linarith
  have hset : {ω | ∃ t ∈ Icc a b, g t ω ≤ 0} =
      ⋂ n : ℕ, ⋃ q : ℚ, {ω | g (max a (min b (q : ℝ))) ω < 1 / ((n : ℝ) + 1)} := by
    ext ω
    simp only [mem_setOf_eq, mem_iInter, mem_iUnion]
    constructor
    · rintro ⟨t, ht, hgt⟩ n
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.1 (hc ω t ht) (1 / ((n : ℝ) + 1)) hpos
      obtain ⟨q, hq⟩ := hdense t ht δ hδ
      refine ⟨q, ?_⟩
      have hd := hball (hcl_mem q) (by rw [Real.dist_eq]; exact hq)
      rw [Real.dist_eq] at hd
      have := (abs_lt.1 hd).2
      linarith
    · intro h
      have h' : ∀ n : ℕ, ∃ q : ℚ, g (max a (min b (q : ℝ))) ω < 1 / ((n : ℝ) + 1) := fun n => h n
      choose q hq using h'
      have hsI : ∀ n, max a (min b ((q n : ℚ) : ℝ)) ∈ Icc a b := fun n => hcl_mem (q n)
      obtain ⟨x, hx, φ, hφ, hlim⟩ := (isCompact_Icc (a := a) (b := b)).tendsto_subseq hsI
      refine ⟨x, hx, ?_⟩
      have hcont : Tendsto (fun k => g (max a (min b ((q (φ k) : ℚ) : ℝ))) ω) atTop (𝓝 (g x ω)) :=
        ((hc ω x hx).tendsto).comp (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun k => hsI (φ k)⟩)
      have hbd : Tendsto (fun k : ℕ => 1 / (((φ k : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
      exact le_of_tendsto_of_tendsto' hcont hbd (fun k => (hq (φ k)).le)
  rw [hset]
  exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun q => measurableSet_lt (hg _) measurable_const

/-- Measurability of the encounter events (from the joint measurability of the flow and the continuity in time). -/
theorem tag_tagEnc_measurable (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β T ε : ℝ) (hT : 0 < T) {N : ℕ} (i : Fin N) :
    MeasurableSet (tagEnc ζ β T ε i) := by
  have hN : 1 ≤ N := by have := i.isLt; omega
  have hF := tag_flow_meas ζ hζ β hN
  have hFt : ∀ t : ℝ, Measurable (fun Z : Config N => particleFlow ζ β t Z) := fun t =>
    hF.comp (measurable_const.prodMk measurable_id)
  have hset : tagEnc ζ β T ε i = ⋃ j : Fin N, ({Z : Config N | j ≠ i} ∩
      {Z : Config N | ∃ t ∈ Icc 0 T, ‖(particleFlow ζ β t Z i).1 - (particleFlow ζ β t Z j).1‖ - ε ≤ 0}) := by
    ext Z
    simp only [tagEnc, mem_setOf_eq, mem_iUnion, mem_inter_iff, sub_nonpos]
  rw [hset]
  refine MeasurableSet.iUnion fun j => MeasurableSet.inter (MeasurableSet.const _) ?_
  have hg : ∀ t : ℝ, Measurable (fun Z : Config N =>
      ‖(particleFlow ζ β t Z i).1 - (particleFlow ζ β t Z j).1‖ - ε) := fun t =>
    (((measurable_fst.comp ((measurable_pi_apply i).comp (hFt t))).sub
      (measurable_fst.comp ((measurable_pi_apply j).comp (hFt t)))).norm).sub_const ε
  have hc : ∀ Z : Config N, ContinuousOn (fun t =>
      ‖(particleFlow ζ β t Z i).1 - (particleFlow ζ β t Z j).1‖ - ε) (Icc 0 T) := fun Z =>
    ((((continuous_fst.comp ((continuous_apply i).comp (tag_flow_cont ζ β Z))).sub
      (continuous_fst.comp ((continuous_apply j).comp (tag_flow_cont ζ β Z)))).norm).sub
      continuous_const).continuousOn
  exact tag_exists_meas hT.le (fun t Z => ‖(particleFlow ζ β t Z i).1 - (particleFlow ζ β t Z j).1‖ - ε) hg hc

/-- Equivariance of the Newton flow under relabelling (`fin_flow_perm`: uniqueness of the trajectories on the good set). -/
theorem tag_flow_perm (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β t : ℝ) {N : ℕ} (σ : Equiv.Perm (Fin N)) (Z : Config N) :
    particleFlow ζ β t (fun i => Z (σ i)) = fun i => particleFlow ζ β t Z (σ i) := by
  rcases Nat.eq_zero_or_pos N with h | h
  · subst h; funext i; exact i.elim0
  · have hr : 0 < coreRadius β N := by
      unfold coreRadius; exact Real.rpow_pos_of_pos (by exact_mod_cast h) _
    exact ChaosF.fin_flow_perm (tag_flowKernel ζ hζ hr) (by omega) σ t Z

/-- Relabelling: `Z ↦ (Z_{σ k})_k` sends the encounter event of `k` to that of `σ k`. Deterministic. -/
theorem tag_perm_mem (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β T ε : ℝ) {N : ℕ} (σ : Equiv.Perm (Fin N)) (k : Fin N) (Z : Config N) :
    (fun m => Z (σ m)) ∈ tagEnc ζ β T ε k ↔ Z ∈ tagEnc ζ β T ε (σ k) := by
  unfold tagEnc
  simp only [mem_setOf_eq, tag_flow_perm ζ hζ]
  constructor
  · rintro ⟨l, hl, t, ht, hd⟩
    exact ⟨σ l, fun h => hl (σ.injective h), t, ht, hd⟩
  · rintro ⟨m, hm, t, ht, hd⟩
    refine ⟨σ.symm m, fun h => hm (by rw [← h, Equiv.apply_symm_apply]), t, ht, ?_⟩
    rw [Equiv.apply_symm_apply]
    exact hd

/-- The product law is a probability measure (the density `f 0` has mass one). -/
theorem tag_productLaw_probB {T pad C₀ c₀ : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseData T pad C₀ c₀ f) (N : ℕ) :
    IsProbabilityMeasure (productLaw f 0 N) := by
  have h0 : fin_Dens f 0 := fin_dens_chaos hf (show (0 : ℝ) ∈ paddedWindow T pad from
    ⟨by linarith [hf.pad_pos, hf.T_pos], by linarith [hf.pad_pos, hf.T_pos]⟩)
  haveI : IsProbabilityMeasure (CoulombCutoff.initialMeasure (f 0)) := by
    refine ⟨?_⟩
    unfold CoulombCutoff.initialMeasure
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal h0.int (ae_of_all _ fun z => (h0.pos z).le), h0.one,
      ENNReal.ofReal_one]
  change IsProbabilityMeasure (CoulombCutoff.initialLaw (f 0) N)
  unfold CoulombCutoff.initialLaw
  infer_instance

/-- The product law is a probability measure, for `ChaosData` (corollary of `tag_productLaw_probB`). -/
theorem tag_productLaw_prob {T pad C₀ c₀ : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad C₀ c₀ f) (N : ℕ) :
    IsProbabilityMeasure (productLaw f 0 N) :=
  tag_productLaw_probB hf.toBaseData N

/-- The product law is invariant under permutations of the labels (`CoulombCutoff.pi_map_perm`, as in `fin_exch`). -/
theorem tag_productLaw_perm (f : ℝ → Phase → ℝ) (N : ℕ) (σ : Equiv.Perm (Fin N)) :
    MeasurePreserving (fun Z : Config N => fun i => Z (σ i)) (productLaw f 0 N) (productLaw f 0 N) := by
  refine ⟨Measurable.of_eval fun i => measurable_pi_apply (σ i), ?_⟩
  haveI : SigmaFinite (CoulombCutoff.initialMeasure (f 0)) := by
    unfold CoulombCutoff.initialMeasure; infer_instance
  exact CoulombCutoff.pi_map_perm (CoulombCutoff.initialMeasure (f 0)) σ

/-- Some reference flow exists for every datum of the class (`RepulsiveChaos.referenceFlow_exists` with `ChaosData.toRepulsive`). -/
theorem tag_refFlow_exists {T pad C₀ c₀ : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad C₀ c₀ f) :
    ∃ φ : ℝ → ℝ → Phase → Phase, ReferenceFlow T pad f φ :=
  let ⟨φ, hφ, _⟩ := RepulsiveChaos.referenceFlow_exists hf.toRepulsive
  ⟨φ, hφ⟩

/-- Equality of the probabilities of the encounter events of two labels (permutation invariance of the law). -/
theorem tag_measure_eq (f : ℝ → Phase → ℝ) (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β T ε : ℝ) (hT : 0 < T) (N : ℕ) (i j : Fin N) :
    productLaw f 0 N (tagEnc ζ β T ε i) = productLaw f 0 N (tagEnc ζ β T ε j) := by
  have hset : tagEnc ζ β T ε i = (fun Z : Config N => fun m => Z (Equiv.swap i j m)) ⁻¹' tagEnc ζ β T ε j := by
    ext Z
    rw [mem_preimage, tag_perm_mem ζ hζ β T ε, Equiv.swap_apply_right]
  rw [hset]
  exact (tag_productLaw_perm f N (Equiv.swap i j)).measure_preimage
    (tag_tagEnc_measurable ζ hζ β T ε hT j).nullMeasurableSet

/-- The exponential tail: `e^{-c p} ≤ K N^{-1/2}` with `p = N^{0.100315}`. -/
theorem tag_exp_le (c : ℝ) (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, 1 ≤ N → Real.exp (-(c * (N : ℝ) ^ (100315 * eta))) ≤ K * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
  refine ⟨120 / c ^ 5, by positivity, fun N hN => ?_⟩
  have hx1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have ha : (1 / 2 : ℝ) ≤ 5 * (100315 * eta) := by unfold eta; norm_num
  have ha0 : (0 : ℝ) ≤ 100315 * eta := by unfold eta; norm_num
  have hNa : (1 : ℝ) ≤ (N : ℝ) ^ (100315 * eta) := Real.one_le_rpow hx1 ha0
  have hx0 : 0 < c * (N : ℝ) ^ (100315 * eta) := by positivity
  have h1 := Real.pow_div_factorial_le_exp (c * (N : ℝ) ^ (100315 * eta)) hx0.le 5
  have hfac : ((5 : ℕ).factorial : ℝ) = 120 := by norm_num [Nat.factorial]
  rw [hfac] at h1
  have hpow : (c * (N : ℝ) ^ (100315 * eta)) ^ 5 = c ^ 5 * (N : ℝ) ^ (5 * (100315 * eta)) := by
    rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (100315 * eta)) 5, ← Real.rpow_mul (by positivity)]
    push_cast; ring_nf
  have hpow' : (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) ^ (5 * (100315 * eta)) := Real.rpow_le_rpow_of_exponent_le hx1 ha
  have hsq : 0 < (N : ℝ) ^ (1 / 2 : ℝ) := by positivity
  have hexp : Real.exp (-(c * (N : ℝ) ^ (100315 * eta))) ≤ 120 / (c * (N : ℝ) ^ (100315 * eta)) ^ 5 := by
    calc Real.exp (-(c * (N : ℝ) ^ (100315 * eta))) = (Real.exp (c * (N : ℝ) ^ (100315 * eta)))⁻¹ := Real.exp_neg _
      _ ≤ ((c * (N : ℝ) ^ (100315 * eta)) ^ 5 / 120)⁻¹ := inv_anti₀ (by positivity) h1
      _ = 120 / (c * (N : ℝ) ^ (100315 * eta)) ^ 5 := by rw [inv_div]
  have hle : c ^ 5 * (N : ℝ) ^ (1 / 2 : ℝ) ≤ (c * (N : ℝ) ^ (100315 * eta)) ^ 5 := by
    rw [hpow]; exact mul_le_mul_of_nonneg_left hpow' (by positivity)
  have hN12 : (N : ℝ) ^ (-(1 / 2 : ℝ)) = ((N : ℝ) ^ (1 / 2 : ℝ))⁻¹ := Real.rpow_neg (by positivity) _
  calc Real.exp (-(c * (N : ℝ) ^ (100315 * eta))) ≤ 120 / (c * (N : ℝ) ^ (100315 * eta)) ^ 5 := hexp
    _ ≤ 120 / (c ^ 5 * (N : ℝ) ^ (1 / 2 : ℝ)) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hle
    _ = 120 / c ^ 5 * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by rw [hN12]; field_simp


/-- `N^{-1/2} ≤ N ε²` for `ε = N^{-β}` and `β ≤ 3/4`. -/
theorem tag_radius_le (β : ℝ) (hβ : β ≤ 3 / 4) {N : ℕ} (hN : 1 ≤ N) :
    (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (N : ℝ) * coreRadius β N ^ 2 := by
  have hx : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hx0 : (0 : ℝ) < N := by linarith
  have e : (N : ℝ) * coreRadius β N ^ 2 = (N : ℝ) ^ (1 + -β * 2) := by
    unfold coreRadius
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le, Real.rpow_add hx0, Real.rpow_one]
    norm_num
  rw [e]
  exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)


/-- Summation of the events: if on the complement of `A` at most `s` events occur, then `∑_i μ(E_i) ≤ ofReal s + N μ(A)`. -/
theorem tag_sum_le {N : ℕ} (μ : Measure (Config N)) [IsProbabilityMeasure μ] (E : Fin N → Set (Config N))
    (hE : ∀ i, MeasurableSet (E i)) (A : Set (Config N)) (s : ℝ)
    (hgood : ∀ Z, Z ∉ A → ((Finset.univ.filter fun i => Z ∈ E i).card : ℝ) ≤ s) :
    ∑ i, μ (E i) ≤ ENNReal.ofReal s + N * μ A := by
  classical
  set A' := toMeasurable μ A with hA'def
  have hA' : μ A' = μ A := measure_toMeasurable A
  have hmA' : MeasurableSet A' := measurableSet_toMeasurable μ A
  have hpt : ∀ Z : Config N, ∑ i, (E i).indicator (1 : Config N → ℝ≥0∞) Z ≤
      ENNReal.ofReal s + (N : ℝ≥0∞) * A'.indicator 1 Z := by
    intro Z
    by_cases hZ : Z ∈ A'
    · have h1 : ∑ i, (E i).indicator (1 : Config N → ℝ≥0∞) Z ≤ ∑ _i : Fin N, (1 : ℝ≥0∞) :=
        Finset.sum_le_sum fun i _ => by
          unfold Set.indicator; split_ifs <;> simp
      have h2 : ∑ _i : Fin N, (1 : ℝ≥0∞) = (N : ℝ≥0∞) := by simp
      rw [Set.indicator_of_mem hZ, Pi.one_apply, mul_one]
      exact h1.trans (h2.le.trans (le_add_left le_rfl))
    · have hZA : Z ∉ A := fun h => hZ (subset_toMeasurable μ A h)
      have hc := hgood Z hZA
      rw [Set.indicator_of_notMem hZ, mul_zero, add_zero]
      simp only [Set.indicator_apply, Pi.one_apply]
      rw [Finset.sum_boole, ← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal hc
  have hlhs : ∑ i, μ (E i) = ∫⁻ Z, ∑ i, (E i).indicator (1 : Config N → ℝ≥0∞) Z ∂μ := by
    rw [lintegral_finsetSum _ (fun i _ => measurable_one.indicator (hE i))]
    exact Finset.sum_congr rfl fun i _ => (lintegral_indicator_one (hE i)).symm
  calc ∑ i, μ (E i) = ∫⁻ Z, ∑ i, (E i).indicator (1 : Config N → ℝ≥0∞) Z ∂μ := hlhs
    _ ≤ ∫⁻ Z, (ENNReal.ofReal s + (N : ℝ≥0∞) * A'.indicator 1 Z) ∂μ := lintegral_mono hpt
    _ = ENNReal.ofReal s + (N : ℝ≥0∞) * μ A' := by
        rw [lintegral_add_left measurable_const, lintegral_const, lintegral_const_mul _ (measurable_one.indicator hmA'),
          lintegral_indicator_one hmA', measure_univ, mul_one]
    _ = ENNReal.ofReal s + (N : ℝ≥0∞) * μ A := by rw [hA']


/-- **Tagged core (`main_tagged_core`)**, from `main_trajectories` as the hypothesis `hTr`. -/
theorem tag_core_of (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (T pad C₀ c₀ : ℝ)
    (hT : 0 < T) (hpad : 0 < pad) (hC : 0 < C₀) (hc : 0 < c₀)
    (hTr : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ f : ℝ → Phase → ℝ, ChaosData T pad C₀ c₀ f → ∀ N : ℕ, 2 ≤ N → TrajectoryConclusion ζ β T pad C c f N) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : ℝ → Phase → ℝ, ChaosData T pad C₀ c₀ f → ∀ N : ℕ, 2 ≤ N → ∀ i : Fin N,
      (productLaw f 0 N) {Z : Config N | ∃ j, j ≠ i ∧ ∃ t ∈ Icc 0 T,
        ‖(particleFlow ζ β t Z i).1 - (particleFlow ζ β t Z j).1‖ ≤ coreRadius β N} ≤
      ENNReal.ofReal (C * N * coreRadius β N ^ 2) := by
  obtain ⟨C₁, c, hC₁, hc', hTr'⟩ := hTr
  obtain ⟨K, hK, hexp⟩ := tag_exp_le c hc'
  refine ⟨2 * C₁ + C₁ * K, by positivity, ?_⟩
  intro f hf N hN i
  haveI : NeZero N := ⟨by omega⟩
  set ε := coreRadius β N with hε
  have hε0 : 0 < ε := by
    rw [hε, coreRadius]; exact Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < N)) _
  -- the encounter events are the sets of the statement, indexed by `i`
  change productLaw f 0 N (tagEnc ζ β T ε i) ≤ _
  -- the bad event of `TrajectoryGood` for some reference flow
  obtain ⟨φ, hφ⟩ := tag_refFlow_exists hf
  have hbad := hTr' f hf N hN φ hφ
  have : IsProbabilityMeasure (productLaw f 0 N) := tag_productLaw_prob hf N
  -- on the good event, at most `2 C₁ N² ε²` particles have an encounter
  have hgood : ∀ Z : Config N, Z ∉ {Z : Config N | ¬ TrajectoryGood ζ β T C₁ φ Z} →
      ((Finset.univ.filter fun k : Fin N => Z ∈ tagEnc ζ β T ε k).card : ℝ) ≤ 2 * C₁ * (N : ℝ) ^ 2 * ε ^ 2 := by
    intro Z hZ
    have hG : TrajectoryGood ζ β T C₁ φ Z := by
      by_contra h; exact hZ h
    have hcount := hG.2 ε hε0.le
    have hc2 : ((encounterPairs ζ β T ε Z).card : ℝ) ≤ C₁ * (N : ℝ) ^ 2 * ε ^ 2 := by
      have : max ε (coreRadius β N) = ε := max_self ε
      rw [this] at hcount
      exact hcount
    have h1 := tag_card_le ζ β T ε Z
    have h1' : ((Finset.univ.filter fun k : Fin N => Z ∈ tagEnc ζ β T ε k).card : ℝ) ≤
        2 * ((encounterPairs ζ β T ε Z).card : ℝ) := by
      exact_mod_cast h1
    linarith
  have hsum := tag_sum_le (productLaw f 0 N) (tagEnc ζ β T ε) (fun k => tag_tagEnc_measurable ζ hζ β T ε hT k)
    {Z | ¬ TrajectoryGood ζ β T C₁ φ Z} (2 * C₁ * (N : ℝ) ^ 2 * ε ^ 2) hgood
  have hsum' : ∑ k, productLaw f 0 N (tagEnc ζ β T ε k) = N * productLaw f 0 N (tagEnc ζ β T ε i) := by
    rw [Finset.sum_congr rfl (fun k _ => tag_measure_eq f ζ hζ β T ε hT N k i), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  rw [hsum'] at hsum
  have hβ' : β ≤ 3 / 4 := by linarith [hβ.2]
  have hN1 : (1 : ℕ) ≤ N := by omega
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hexp' : Real.exp (-c * likelihoodScale N) ≤ K * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
    unfold likelihoodScale; rw [neg_mul]; exact hexp N hN1
  have hA : productLaw f 0 N {Z | ¬ TrajectoryGood ζ β T C₁ φ Z} ≤ ENNReal.ofReal (C₁ * K * ((N : ℝ) * ε ^ 2)) := by
    calc productLaw f 0 N {Z | ¬ TrajectoryGood ζ β T C₁ φ Z}
        ≤ ENNReal.ofReal (C₁ * Real.exp (-c * likelihoodScale N)) := hbad
      _ ≤ ENNReal.ofReal (C₁ * (K * (N : ℝ) ^ (-(1 / 2 : ℝ)))) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hexp' hC₁.le)
      _ ≤ ENNReal.ofReal (C₁ * K * ((N : ℝ) * ε ^ 2)) := by
          apply ENNReal.ofReal_le_ofReal
          have := tag_radius_le β hβ' hN1
          rw [hε]
          nlinarith [mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ C₁ * K)]
  have hNle : (N : ℝ≥0∞) * productLaw f 0 N (tagEnc ζ β T ε i) ≤
      (N : ℝ≥0∞) * ENNReal.ofReal ((2 * C₁ + C₁ * K) * N * ε ^ 2) := by
    calc (N : ℝ≥0∞) * productLaw f 0 N (tagEnc ζ β T ε i)
        ≤ ENNReal.ofReal (2 * C₁ * (N : ℝ) ^ 2 * ε ^ 2) + N * ENNReal.ofReal (C₁ * K * ((N : ℝ) * ε ^ 2)) := by
          refine hsum.trans ?_
          exact add_le_add le_rfl (by gcongr)
      _ = ENNReal.ofReal (N * ((2 * C₁ + C₁ * K) * N * ε ^ 2)) := by
          have e1 : (N : ℝ≥0∞) * ENNReal.ofReal (C₁ * K * ((N : ℝ) * ε ^ 2)) =
              ENNReal.ofReal (N * (C₁ * K * ((N : ℝ) * ε ^ 2))) := by
            rw [ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast]
          rw [e1, ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          ring
      _ = (N : ℝ≥0∞) * ENNReal.ofReal ((2 * C₁ + C₁ * K) * N * ε ^ 2) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast]
  have hN0 : (N : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (show N ≠ 0 by omega)
  have hNtop : (N : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top N
  calc productLaw f 0 N (tagEnc ζ β T ε i)
      = (N : ℝ≥0∞)⁻¹ * ((N : ℝ≥0∞) * productLaw f 0 N (tagEnc ζ β T ε i)) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hN0 hNtop, one_mul]
    _ ≤ (N : ℝ≥0∞)⁻¹ * ((N : ℝ≥0∞) * ENNReal.ofReal ((2 * C₁ + C₁ * K) * N * ε ^ 2)) := by gcongr
    _ = ENNReal.ofReal ((2 * C₁ + C₁ * K) * N * ε ^ 2) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hN0 hNtop, one_mul]
  

end ChaosF.Proofs
