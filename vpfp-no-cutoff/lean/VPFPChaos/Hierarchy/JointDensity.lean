module

public import VPFPChaos.Hierarchy.Density
public import VPFPChaos.Hierarchy.Flux
public import VPFPChaos.Hierarchy.WeakHier
public import VPFPChaos.Hierarchy.EnergyStatic
public import VPFPChaos.Infra.ODE.RegKernel
public import Mathlib.Probability.Kernel.RadonNikodym

/-!
# Joint density of the first `k` particles (blueprint `Hierarchy/JointDensity.lean`)

* `muK_ae_good`: the surviving law of the first `k` particles is carried by the good configurations.
* `exists_joint_density`: a jointly measurable, bounded, compactly supported version of the density of `muK`.
* `Jreg`: the flux of a density, with `Jreg_ae_eq`, `Jreg_measurable`, `Jreg_bdd`, `Jreg_pairing`.
-/

open VPFPChaos VPFPChaos.Hierarchy VPFPChaos.Dynkin CoulombCutoff MeasureTheory ProbabilityTheory Metric Set Filter Topology Function
open scoped NNReal ENNReal
open VPFPChaos

namespace VPFPChaos.Hierarchy

@[expose] public section

/-- The good-configuration condition of the first `k` labels, from that of all `N` labels. -/
theorem goodConf_prefix (I : Interaction) (A M : ℝ) {N k : ℕ} (hk : k ≤ N) (B0 : Pos) (z : Config N)
    (h : Good I.ε I.geom N M A B0 z) :
    GoodConf I A N (fun i : Fin k => z (Fin.castLE hk i)) := by
  obtain ⟨h1, -, h3, h4⟩ := h
  have hinj : ∀ i j : Fin k, i ≠ j → Fin.castLE hk i ≠ Fin.castLE hk j :=
    fun i j hij e => hij (Fin.castLE_injective hk e)
  refine ⟨fun i j hij => h1 _ _ (hinj i j hij), fun i j j' hj hj' hjj' => ?_, fun i => ?_⟩
  · exact h4 _ _ _ (hinj j i hj) (hinj j' i hj') (hinj j j' hjj')
  · have hQ : ∀ r : ℝ, 0 ≤ Qf N r := fun r =>
      Real.rpow_nonneg (le_max_of_le_right (Real.rpow_nonneg (Nat.cast_nonneg N) _)) _
    have hsub : ∑ j : Fin k, Qf N (rd I.geom (z (Fin.castLE hk i)).1 (z (Fin.castLE hk j)).1)
        ≤ ∑ j : Fin N, Qf N (rd I.geom (z (Fin.castLE hk i)).1 (z j).1) := by
      have e : ∑ j : Fin k, Qf N (rd I.geom (z (Fin.castLE hk i)).1 (z (Fin.castLE hk j)).1)
          = ∑ j ∈ (Finset.univ.map (Fin.castLEEmb hk)), Qf N (rd I.geom (z (Fin.castLE hk i)).1 (z j).1) := by
        rw [Finset.sum_map]; rfl
      rw [e]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => hQ _
    have h3i := h3 (Fin.castLE hk i)
    unfold Qi at h3i
    calc (N : ℝ)⁻¹ * ∑ j : Fin k, Qf N (rd I.geom (z (Fin.castLE hk i)).1 (z (Fin.castLE hk j)).1)
        ≤ (N : ℝ)⁻¹ * ∑ j : Fin N, Qf N (rd I.geom (z (Fin.castLE hk i)).1 (z j).1) :=
          mul_le_mul_of_nonneg_left hsub (inv_nonneg.2 (Nat.cast_nonneg N))
      _ < A := h3i

/-- The pairwise separation clause of `GoodConf` is measurable. -/
theorem goodConf_part1 (I : Interaction) (N k : ℕ)
    (hrdw : ∀ i j : Fin k, Measurable fun w : Fin k → Phase => rd I.geom (w i).1 (w j).1) :
    MeasurableSet {w : Fin k → Phase | ∀ i j : Fin k, i ≠ j → rStarE N I.ε < rd I.geom (w i).1 (w j).1} := by
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    measurableSet_lt measurable_const (hrdw i j)

/-- The second clause of `GoodConf` (the range condition) is measurable. -/
theorem goodConf_part2 (I : Interaction) (N k : ℕ)
    (hrdw : ∀ i j : Fin k, Measurable fun w : Fin k → Phase => rd I.geom (w i).1 (w j).1) :
    MeasurableSet {w : Fin k → Phase | ∀ i j j' : Fin k, j ≠ i → j' ≠ i → j ≠ j' →
      ¬ (rd I.geom (w i).1 (w j).1 ≤ Rr N ∧ rd I.geom (w i).1 (w j').1 ≤ Rr N)} := by
  simp only [Set.ofPred_forall]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun j' =>
    MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => ?_
  exact MeasurableSet.imp ((measurableSet_le (hrdw i j) measurable_const).inter
    (measurableSet_le (hrdw i j') measurable_const)) (MeasurableSet.const False)

/-- The third clause of `GoodConf` (the local density bound) is measurable. -/
theorem goodConf_part3 (I : Interaction) (A : ℝ) (N k : ℕ)
    (hQ : Measurable fun r : ℝ => Qf N r)
    (hrdw : ∀ i j : Fin k, Measurable fun w : Fin k → Phase => rd I.geom (w i).1 (w j).1) :
    MeasurableSet {w : Fin k → Phase | ∀ i : Fin k,
      (N : ℝ)⁻¹ * ∑ j : Fin k, Qf N (rd I.geom (w i).1 (w j).1) < A} := by
  simp only [Set.ofPred_forall]
  refine MeasurableSet.iInter fun i => ?_
  exact measurableSet_lt (measurable_const.mul (Finset.measurable_sum _ fun j _ =>
    hQ.comp (hrdw i j))) measurable_const

/-- The conjunction of two measurable predicates is measurable. -/
theorem measurableSet_setOf_and {α : Type*} [MeasurableSpace α] {p q : α → Prop}
    (hp : MeasurableSet {a | p a}) (hq : MeasurableSet {a | q a}) : MeasurableSet {a | p a ∧ q a} :=
  hp.inter hq

/-- The map `(x, y) ↦ rd G x y` is measurable. -/
theorem measurable_rd_pair (G : Geometry) : Measurable fun p : Pos × Pos => rd G p.1 p.2 := by
  have h : Continuous fun p : Pos × Pos => Metric.infDist (p.1 - p.2) G.periods :=
    (Metric.continuous_infDist_pt _).comp (continuous_fst.sub continuous_snd)
  exact h.measurable

/-- The coordinate distance `rd G (w i).1 (w j).1` is measurable in the configuration. -/
theorem measurable_rd_coord (G : Geometry) {k : ℕ} (i j : Fin k) :
    Measurable fun w : Fin k → Phase => rd G (w i).1 (w j).1 := by
  unfold rd
  have hc : Continuous fun w : Fin k → Phase => (w i).1 - (w j).1 := by
    fun_prop
  exact ((Metric.continuous_infDist_pt G.periods).comp hc).measurable

/-- The good-configuration set is measurable. -/
theorem measurableSet_goodConf (I : Interaction) (A : ℝ) (N k : ℕ) :
    MeasurableSet {w : Fin k → Phase | GoodConf I A N w} := by
  have hQ : Measurable fun r : ℝ => Qf N r := by
    unfold Qf
    exact (measurable_id.max measurable_const).pow_const _
  unfold GoodConf
  exact measurableSet_setOf_and (goodConf_part1 I N k (measurable_rd_coord I.geom))
    (measurableSet_setOf_and (goodConf_part2 I N k (measurable_rd_coord I.geom))
      (goodConf_part3 I A N k hQ (measurable_rd_coord I.geom)))

/-- The surviving law is carried by the good configurations of the first `k` particles. -/
theorem muK_ae_good (I : Interaction) (N : ℕ) (A0 A M Cs : ℝ) {k : ℕ} (hk : k ≤ N) (ν : Measure (UH N)) [SFinite ν]
    {W : Measure C(ℝ≥0, Pos)} (_ : IsWienerMeasure W) {Zr : ℝ≥0 → Samp (UH N) N → Config N}
    (hZc : ∀ p, Continuous fun t => Zr t p) (hZa : ∀ t, Measurable[filt t] (Zr t)) (t : ℝ≥0) :
    ∀ᵐ z ∂(muK N I.ε A0 A M Cs I.geom ν W Zr hk t), GoodConf I A N z := by
  have hstop : IsStopTime (zeta1 N I.ε A0 A M I.geom Zr) := isStopTime_zeta1 N I.ε A0 A M I.geom Zr hZc hZa
  have hζm : Measurable (zeta1 N I.ε A0 A M I.geom Zr) := measurable_stopTime' hstop
  have hZj : Measurable fun q : ℝ≥0 × Samp (UH N) N => Zr q.1 q.2 := measurable_zr_joint N Zr hZc hZa
  have hstopT : Measurable fun p : Samp (UH N) N => stopT (zeta1 N I.ε A0 A M I.geom Zr p) t :=
    ENNReal.measurable_toNNReal.comp (measurable_const.min hζm)
  have hZkm : Measurable (Zk N I.ε A0 A M I.geom Zr hk t) := by
    refine measurable_pi_iff.2 fun i => ?_
    have h1 : Measurable fun p : Samp (UH N) N => Zr (stopT (zeta1 N I.ε A0 A M I.geom Zr p) t) p :=
      hZj.comp (hstopT.prodMk measurable_id)
    exact (measurable_pi_apply (Fin.castLE hk i)).comp h1
  have hAt : Measurable (Aint N I.ε A0 A M Cs I.geom Zr t) :=
    ((Aint_adapted N I.ε A0 A M Cs I.geom Zr hZc hZa hstop t).mono (filt_le t) le_rfl)
  have hden : Measurable fun p : Samp (UH N) N =>
      ENNReal.ofReal (if (t : ℝ≥0∞) < zeta1 N I.ε A0 A M I.geom Zr p
        then Real.exp (-Aint N I.ε A0 A M Cs I.geom Zr t p) else 0) :=
    ENNReal.measurable_ofReal.comp (Measurable.ite (measurableSet_lt measurable_const hζm)
      (Real.continuous_exp.measurable.comp hAt.neg) measurable_const)
  unfold muK survMeasure
  rw [ae_map_iff hZkm.aemeasurable (measurableSet_goodConf I A N k), ae_withDensity_iff hden]
  refine ae_of_all _ fun p hp => ?_
  have hlt : (t : ℝ≥0∞) < zeta1 N I.ε A0 A M I.geom Zr p := by
    by_contra hle
    apply hp
    rw [if_neg hle, ENNReal.ofReal_zero]
  have hgood := good_of_lt_zeta1 N I.ε A0 A M I.geom Zr p t hlt
  have hst : stopT (zeta1 N I.ε A0 A M I.geom Zr p) t = t := by
    unfold stopT
    rw [min_eq_left hlt.le, ENNReal.toNNReal_coe]
  have hZk : Zk N I.ε A0 A M I.geom Zr hk t p = fun i : Fin k => (Zr t p) (Fin.castLE hk i) := by
    unfold Zk
    rw [hst]
  show GoodConf I A N (Zk N I.ε A0 A M I.geom Zr hk t p)
  rw [hZk]
  exact goodConf_prefix I A M hk p.1.2 (Zr t p) hgood

/-- Almost everywhere on the `(k+1)`-st coordinate: a property holding a.e. on `(Fin (k+1) → Phase)`
holds for a.e. first `k` labels and a.e. last label. -/
theorem ae_snoc_ae (k : ℕ) {P : (Fin (k + 1) → Phase) → Prop}
    (h : ∀ᵐ w ∂(volume : Measure (Fin (k + 1) → Phase)), P w) :
    ∀ᵐ zz ∂(volume : Measure (Fin k → Phase)), ∀ᵐ yu ∂(volume : Measure Phase),
      P (Fin.snoc (α := fun _ => Phase) zz yu) := by
  have hE := volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => Phase) (Fin.last k)
  have hfun : (fun p : (Fin k → Phase) × Phase => (Fin.snoc (α := fun _ => Phase) p.1 p.2 : Fin (k + 1) → Phase))
      = ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => Phase) (Fin.last k)).symm ∘ Prod.swap) :=
    funext fun p => (piFinSuccAbove_last_symm k p.2 p.1).symm
  have hF : MeasurePreserving (fun p : (Fin k → Phase) × Phase =>
      (Fin.snoc (α := fun _ => Phase) p.1 p.2 : Fin (k + 1) → Phase))
      ((volume : Measure (Fin k → Phase)).prod (volume : Measure Phase)) volume := by
    rw [hfun]
    exact hE.symm.comp Measure.measurePreserving_swap
  have hA := hF.quasiMeasurePreserving.ae h
  exact Measure.ae_ae_of_ae_prod (μ := (volume : Measure (Fin k → Phase)))
    (ν := (volume : Measure Phase)) (p := fun p => P (Fin.snoc (α := fun _ => Phase) p.1 p.2)) hA

/-- The flux with a given density `g` of `k + 1` particles. -/
noncomputable def Jreg (I : Interaction) (N k : ℕ) (i : Fin k) (g : (Fin (k + 1) → Phase) → ℝ)
    (z : Fin k → Phase) : Pos :=
  (((N : ℝ) - k) / N) • ∫ yu : Phase, g (Fin.snoc (α := fun _ => Phase) z yu) • I.K ((z i).1 - yu.1)

/-- The flux of the density of `volume.withDensity g` agrees a.e. with `Jreg` of `g`. -/
theorem Jreg_ae_eq (I : Interaction) (N k : ℕ) (i : Fin k) {g : (Fin (k + 1) → Phase) → ℝ} (hg : Measurable g)
    (hg0 : ∀ z, 0 ≤ g z)
    (_hfin : IsFiniteMeasure (volume.withDensity fun z => ENNReal.ofReal (g z))) :
    Jflux I N k i (volume.withDensity fun z => ENNReal.ofReal (g z)) =ᵐ[volume] Jreg I N k i g := by
  have hgm : Measurable fun z => ENNReal.ofReal (g z) := ENNReal.measurable_ofReal.comp hg
  have hrn : ∀ᵐ w ∂(volume : Measure (Fin (k + 1) → Phase)),
      (volume.withDensity fun z => ENNReal.ofReal (g z)).rnDeriv volume w = ENNReal.ofReal (g w) :=
    Measure.rnDeriv_withDensity volume hgm
  filter_upwards [ae_snoc_ae k hrn] with z hz
  unfold Jflux Jreg
  congr 1
  apply integral_congr_ae
  filter_upwards [hz] with yu hyu
  simp only [hyu, ENNReal.toReal_ofReal (hg0 _)]

/-- The flux with a measurable density is measurable in the parameters. -/
theorem Jreg_measurable (I : Interaction) (N k : ℕ) (i : Fin k) {g : ℝ → (Fin (k + 1) → Phase) → ℝ}
    (hg : Measurable fun q : ℝ × (Fin (k + 1) → Phase) => g q.1 q.2) :
    Measurable fun q : ℝ × (Fin k → Phase) => Jreg I N k i (g q.1) q.2 := by
  have hsnoc : Measurable fun x : (ℝ × (Fin k → Phase)) × Phase =>
      ((x.1.1, Fin.snoc (α := fun _ => Phase) x.1.2 x.2) : ℝ × (Fin (k + 1) → Phase)) :=
    (measurable_fst.comp measurable_fst).prodMk
      ((measurable_snoc_pair k).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hgpart : Measurable fun x : (ℝ × (Fin k → Phase)) × Phase =>
      g x.1.1 (Fin.snoc (α := fun _ => Phase) x.1.2 x.2) := hg.comp hsnoc
  have hxi : Measurable fun x : (ℝ × (Fin k → Phase)) × Phase => (x.1.2 i).1 := by
    fun_prop
  have hyu : Measurable fun x : (ℝ × (Fin k → Phase)) × Phase => x.2.1 :=
    measurable_fst.comp measurable_snd
  have hKpart : Measurable fun x : (ℝ × (Fin k → Phase)) × Phase =>
      I.K ((x.1.2 i).1 - x.2.1) :=
    (measurable_interaction_K I).comp (hxi.sub hyu)
  have hF : Measurable fun x : (ℝ × (Fin k → Phase)) × Phase =>
      g x.1.1 (Fin.snoc (α := fun _ => Phase) x.1.2 x.2) • I.K ((x.1.2 i).1 - x.2.1) :=
    hgpart.smul hKpart
  have hint : StronglyMeasurable fun q : ℝ × (Fin k → Phase) =>
      ∫ yu : Phase, g q.1 (Fin.snoc (α := fun _ => Phase) q.2 yu) • I.K ((q.2 i).1 - yu.1) :=
    StronglyMeasurable.integral_prod_right' (f := fun x : (ℝ × (Fin k → Phase)) × Phase =>
      g x.1.1 (Fin.snoc (α := fun _ => Phase) x.1.2 x.2) • I.K ((x.1.2 i).1 - x.2.1)) hF.stronglyMeasurable
  unfold Jreg
  exact hint.measurable.const_smul (((N : ℝ) - k) / N)

/-- The flux of a bounded compactly supported density which vanishes off the good configurations is bounded
with compact support. -/
theorem Jreg_bdd (I : Interaction) (A : ℝ) {N : ℕ} (hN : 2 ≤ N) (k : ℕ) {Cg : ℝ} {𝒦 : Set (Fin (k + 1) → Phase)}
    (h𝒦 : IsCompact 𝒦) :
    ∃ (B : ℝ) (𝒦' : Set (Fin k → Phase)), IsCompact 𝒦' ∧ ∀ g : (Fin (k + 1) → Phase) → ℝ, Measurable g →
      (∀ z, 0 ≤ g z) → (∀ z, g z ≤ Cg ∧ (z ∉ 𝒦 → g z = 0)) → (∀ z, ¬ GoodConf I A N z → g z = 0) →
      ∀ (i : Fin k) (z : Fin k → Phase), ‖Jreg I N k i g z‖ ≤ B ∧ (z ∉ 𝒦' → Jreg I N k i g z = 0) := by
  obtain ⟨BK, hBK⟩ := K_region_bound I (rStarE_pos N hN I.ε)
  obtain ⟨R, hR⟩ := h𝒦.isBounded.subset_closedBall (0 : Fin (k + 1) → Phase)
  have hK' : IsCompact ((fun w : Fin (k + 1) → Phase => fun i : Fin k => w (Fin.castSucc i)) '' 𝒦) :=
    h𝒦.image (by fun_prop)
  refine ⟨|((N : ℝ) - k) / N| * (max Cg 0 * max BK 0 * (volume (closedBall (0 : Phase) R)).toReal),
    _, hK', ?_⟩
  intro g hgm hg0 hgb hgood i z
  have hCg : 0 ≤ max Cg 0 := le_max_right _ _
  have hBK0 : 0 ≤ max BK 0 := le_max_right _ _
  have hpt : ∀ yu : Phase,
      ‖g (Fin.snoc (α := fun _ => Phase) z yu) • I.K ((z i).1 - yu.1)‖ ≤ max Cg 0 * max BK 0 := by
    intro yu
    by_cases hg' : g (Fin.snoc (α := fun _ => Phase) z yu) = 0
    · rw [hg', zero_smul, norm_zero]
      exact mul_nonneg hCg hBK0
    · have hgc : GoodConf I A N (Fin.snoc (α := fun _ => Phase) z yu) := by
        by_contra h
        exact hg' (hgood _ h)
      have hr := hgc.1 (Fin.castSucc i) (Fin.last k) (Fin.castSucc_lt_last i).ne
      simp only [Fin.snoc_castSucc, Fin.snoc_last] at hr
      have hKbd : ‖I.K ((z i).1 - yu.1)‖ ≤ max BK 0 :=
        (hBK _ (hr.le : rStarE N I.ε ≤ perDist I ((z i).1 - yu.1))).trans (le_max_left _ _)
      rw [norm_smul, Real.norm_of_nonneg (hg0 _)]
      exact mul_le_mul ((hgb _).1.trans (le_max_left _ _)) hKbd (norm_nonneg _) hCg
  have hsupp : ∀ yu ∉ closedBall (0 : Phase) R,
      g (Fin.snoc (α := fun _ => Phase) z yu) • I.K ((z i).1 - yu.1) = 0 := by
    intro yu hyu
    have hmem : Fin.snoc (α := fun _ => Phase) z yu ∉ 𝒦 := fun hm => hyu (by
      have h1 := hR hm
      rw [mem_closedBall_zero_iff] at h1 ⊢
      have h2 := norm_le_pi_norm (Fin.snoc (α := fun _ => Phase) z yu) (Fin.last k)
      rw [Fin.snoc_last] at h2
      exact h2.trans h1)
    rw [(hgb _).2 hmem, zero_smul]
  constructor
  · unfold Jreg
    rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp]
    exact norm_setIntegral_le_of_norm_le_const measure_closedBall_lt_top fun yu _ => hpt yu
  · intro hz
    have hz0 : ∀ yu : Phase, g (Fin.snoc (α := fun _ => Phase) z yu) = 0 := fun yu =>
      (hgb _).2 fun hm => hz ⟨_, hm, castSucc_proj_snoc k z yu⟩
    unfold Jreg
    simp [hz0]

/-- The kernel is bounded on good configurations, for the pair `(i, last)`. -/
theorem K_pair_bdd (I : Interaction) (A : ℝ) {N : ℕ} (hN : 2 ≤ N) (k : ℕ) :
    ∃ BK : ℝ, 0 ≤ BK ∧ ∀ w : Fin (k + 1) → Phase, GoodConf I A N w → ∀ i : Fin k,
      ‖I.K ((w (Fin.castSucc i)).1 - (w (Fin.last k)).1)‖ ≤ BK := by
  obtain ⟨BK, hBK⟩ := K_region_bound I (rStarE_pos N hN I.ε)
  refine ⟨max BK 0, le_max_right _ _, fun w hgc i => ?_⟩
  have hr := hgc.1 (Fin.castSucc i) (Fin.last k) (Fin.castSucc_lt_last i).ne
  exact (hBK _ (hr.le : rStarE N I.ε ≤ perDist I ((w (Fin.castSucc i)).1 - (w (Fin.last k)).1))).trans
    (le_max_left _ _)

/-- A measurable function with bounded values and compact-type support is integrable. -/
theorem integrable_of_bdd_supp {α E : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E]
    {f : α → E} {s : Set α} (hsm : MeasurableSet s) (hs : μ s ≠ ⊤) (hf : AEStronglyMeasurable f μ) {C : ℝ}
    (hb : ∀ x, ‖f x‖ ≤ C) (hsupp : ∀ x ∉ s, f x = 0) : Integrable f μ := by
  refine Integrable.mono' ((integrable_indicator_iff hsm).2 (integrableOn_const hs)) hf
    (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ s
  · rw [indicator_of_mem hx]
    exact hb x
  · simp [hsupp x hx, indicator_of_notMem hx]

/-- The `yu`-integrand `g (zz, yu) K (zz_i - yu)` is integrable for a good density. -/
theorem integrable_yu_pair (I : Interaction) (A : ℝ) {N : ℕ} (hN : 2 ≤ N) {k : ℕ} {Cg : ℝ}
    {𝒦 : Set (Fin (k + 1) → Phase)} (h𝒦 : IsCompact 𝒦) {g : (Fin (k + 1) → Phase) → ℝ} (hg : Measurable g)
    (hg0 : ∀ z, 0 ≤ g z) (hgb : ∀ z, g z ≤ Cg ∧ (z ∉ 𝒦 → g z = 0))
    (hgood : ∀ z, ¬ GoodConf I A N z → g z = 0) (zz : Fin k → Phase) (i : Fin k) :
    Integrable (fun yu : Phase => g (Fin.snoc (α := fun _ => Phase) zz yu) • I.K ((zz i).1 - yu.1)) := by
  obtain ⟨BK, hBK0, hBK⟩ := K_pair_bdd I A hN k
  obtain ⟨R, hR⟩ := h𝒦.isBounded.subset_closedBall (0 : Fin (k + 1) → Phase)
  have hsn : Measurable fun yu : Phase => (Fin.snoc (α := fun _ => Phase) zz yu : Fin (k + 1) → Phase) :=
    (measurable_snoc_pair k).comp (measurable_const.prodMk measurable_id)
  have hK : Measurable fun yu : Phase => I.K ((zz i).1 - yu.1) :=
    (measurable_interaction_K I).comp (measurable_const.sub measurable_fst)
  refine integrable_of_bdd_supp (μ := volume) (s := closedBall (0 : Phase) R) measurableSet_closedBall
    measure_closedBall_lt_top.ne ((hg.comp hsn).smul hK).aestronglyMeasurable (C := max Cg 0 * BK)
    (fun yu => ?_) (fun yu hyu => ?_)
  · by_cases hg' : g (Fin.snoc (α := fun _ => Phase) zz yu) = 0
    · simp only [hg', zero_smul, norm_zero]
      exact mul_nonneg (le_max_right _ _) hBK0
    · have hgc : GoodConf I A N (Fin.snoc (α := fun _ => Phase) zz yu) := by
        by_contra h
        exact hg' (hgood _ h)
      have hK' := hBK _ hgc i
      simp only [Fin.snoc_castSucc, Fin.snoc_last] at hK'
      simp only [norm_smul, Real.norm_of_nonneg (hg0 _)]
      exact mul_le_mul ((hgb _).1.trans (le_max_left _ _)) hK' (norm_nonneg _) (le_max_right _ _)
  · have hmem : Fin.snoc (α := fun _ => Phase) zz yu ∉ 𝒦 := fun hm => hyu (by
      have h1 := hR hm
      rw [mem_closedBall_zero_iff] at h1 ⊢
      have h2 := norm_le_pi_norm (Fin.snoc (α := fun _ => Phase) zz yu) (Fin.last k)
      rw [Fin.snoc_last] at h2
      exact h2.trans h1)
    simp only [(hgb _).2 hmem, zero_smul]

/-- The integrand of the flux pairing: the density times the kernel paired with the `v_i`-gradient. -/
noncomputable def pairInt {k : ℕ} (I : Interaction) (ψ : (Fin k → Phase) → ℝ) (g : (Fin (k + 1) → Phase) → ℝ)
    (i : Fin k) (w : Fin (k + 1) → Phase) : ℝ :=
  g w * inner ℝ (I.K ((w (Fin.castSucc i)).1 - (w (Fin.last k)).1))
    (gradient (fun v => ψ (Function.update (fun j : Fin k => w (Fin.castSucc j)) i ((w (Fin.castSucc i)).1, v)))
      (w (Fin.castSucc i)).2)

/-- On `(zz, yu)` the pairing integrand is the density times the `fderiv` of `ψ` along `K`. -/
theorem pairInt_snoc {k : ℕ} (I : Interaction) {ψ : (Fin k → Phase) → ℝ} (hdiff : Differentiable ℝ ψ)
    (g : (Fin (k + 1) → Phase) → ℝ) (i : Fin k) (zz : Fin k → Phase) (yu : Phase) :
    pairInt I ψ g i (Fin.snoc (α := fun _ => Phase) zz yu)
      = g (Fin.snoc (α := fun _ => Phase) zz yu) * fderiv ℝ ψ zz (linV i (I.K ((zz i).1 - yu.1))) := by
  unfold pairInt
  simp only [castSucc_proj_snoc, Fin.snoc_castSucc, Fin.snoc_last]
  congr 1
  exact inner_gradient_slice_v ψ zz i _ (hdiff zz)

/-- A `fderiv` of a linear image of an integral is the integral of the `fderiv`. -/
theorem fderiv_smul_integral {k : ℕ} (ψ : (Fin k → Phase) → ℝ) (z : Fin k → Phase) (i : Fin k) (c : ℝ)
    (G : Phase → Pos) (hG : Integrable G) :
    fderiv ℝ ψ z (linV i (c • ∫ yu, G yu)) = c * ∫ yu, fderiv ℝ ψ z (linV i (G yu)) := by
  rw [map_smul, map_smul, smul_eq_mul]
  congr 1
  exact (ContinuousLinearMap.integral_comp_comm ((fderiv ℝ ψ z).comp (linV i)) hG).symm

/-- Fubini on `(Fin (k+1) → Phase)` through `Fin.snoc`, for an integrable function. -/
theorem integral_snoc_eq (k : ℕ) {F : (Fin (k + 1) → Phase) → ℝ} (hF : Integrable F) :
    ∫ w, F w = ∫ zz : Fin k → Phase, ∫ yu : Phase, F (Fin.snoc (α := fun _ => Phase) zz yu) := by
  have hE := volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => Phase) (Fin.last k)
  have hfun : (fun p : (Fin k → Phase) × Phase => (Fin.snoc (α := fun _ => Phase) p.1 p.2 : Fin (k + 1) → Phase))
      = ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => Phase) (Fin.last k)).symm ∘ Prod.swap) :=
    funext fun p => (piFinSuccAbove_last_symm k p.2 p.1).symm
  have hF' : MeasurePreserving (fun p : (Fin k → Phase) × Phase =>
      (Fin.snoc (α := fun _ => Phase) p.1 p.2 : Fin (k + 1) → Phase))
      ((volume : Measure (Fin k → Phase)).prod (volume : Measure Phase)) volume := by
    rw [hfun]
    exact hE.symm.comp Measure.measurePreserving_swap
  have hemb : MeasurableEmbedding (fun p : (Fin k → Phase) × Phase =>
      (Fin.snoc (α := fun _ => Phase) p.1 p.2 : Fin (k + 1) → Phase)) := by
    rw [hfun]
    exact (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => Phase) (Fin.last k)).symm.measurableEmbedding.comp
      MeasurableEquiv.prodComm.measurableEmbedding
  have hint : Integrable (fun p : (Fin k → Phase) × Phase => F (Fin.snoc (α := fun _ => Phase) p.1 p.2))
      ((volume : Measure (Fin k → Phase)).prod (volume : Measure Phase)) :=
    (hF'.integrable_comp_emb hemb).2 hF
  rw [← hF'.integral_comp hemb F]
  exact integral_prod _ hint

/-- The flux pairing, for a bounded compactly supported density vanishing off the good configurations. -/
theorem Jreg_pairing (I : Interaction) (A : ℝ) {N : ℕ} (hN : 2 ≤ N) (k : ℕ) {Cg : ℝ} {𝒦 : Set (Fin (k + 1) → Phase)} (h𝒦 : IsCompact 𝒦)
    {g : (Fin (k + 1) → Phase) → ℝ} (hg : Measurable g) (hg0 : ∀ z, 0 ≤ g z) (hgb : ∀ z, g z ≤ Cg ∧ (z ∉ 𝒦 → g z = 0))
    (hgood : ∀ z, ¬ GoodConf I A N z → g z = 0) {ψ : (Fin k → Phase) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψc : HasCompactSupport ψ) :
    ((N - k : ℝ) / N) * ∫ zyu : Fin (k + 1) → Phase, ∑ i : Fin k,
        inner ℝ (I.K ((zyu (Fin.castSucc i)).1 - (zyu (Fin.last k)).1))
          (gradient (fun v => ψ (Function.update (fun j : Fin k => zyu (Fin.castSucc j)) i
            ((zyu (Fin.castSucc i)).1, v))) (zyu (Fin.castSucc i)).2)
        ∂(volume.withDensity fun z => ENNReal.ofReal (g z))
      = ∑ i : Fin k, ∫ z, inner ℝ (Jreg I N k i g z) (gradient (fun v => ψ (Function.update z i ((z i).1, v))) (z i).2) := by
  obtain ⟨Kψ, hKψ⟩ := isC3b_of_contDiff_compact hψ hψc
  have hdiff : Differentiable ℝ ψ := hψ.differentiable (by simp)
  have hcontfd : Continuous (fderiv ℝ ψ) := hψ.continuous_fderiv (by simp)
  obtain ⟨BK, hBK0, hBK⟩ := K_pair_bdd I A hN k
  have hCg : 0 ≤ max Cg 0 := le_max_right _ _
  have hpi : ∀ i : Fin k, Measurable (pairInt I ψ g i) := by
    intro i
    have hΦ : Continuous fun p : (Fin k → Phase) × Pos => fderiv ℝ ψ p.1 (linV i p.2) :=
      (hcontfd.comp continuous_fst).clm_apply ((linV i).continuous.comp continuous_snd)
    have hz0 : Measurable fun w : Fin (k + 1) → Phase => fun j : Fin k => w (Fin.castSucc j) := by
      fun_prop
    have hsub : Measurable fun w : Fin (k + 1) → Phase => (w (Fin.castSucc i)).1 - (w (Fin.last k)).1 := by
      fun_prop
    have hKw : Measurable fun w : Fin (k + 1) → Phase => I.K ((w (Fin.castSucc i)).1 - (w (Fin.last k)).1) :=
      (measurable_interaction_K I).comp hsub
    have hfd : Measurable fun w : Fin (k + 1) → Phase =>
        fderiv ℝ ψ (fun j : Fin k => w (Fin.castSucc j)) (linV i (I.K ((w (Fin.castSucc i)).1 - (w (Fin.last k)).1))) :=
      hΦ.measurable.comp (hz0.prodMk hKw)
    have heq : pairInt I ψ g i = fun w => g w * fderiv ℝ ψ (fun j : Fin k => w (Fin.castSucc j))
        (linV i (I.K ((w (Fin.castSucc i)).1 - (w (Fin.last k)).1))) := by
      funext w
      unfold pairInt
      congr 1
      exact inner_gradient_slice_v ψ (fun j : Fin k => w (Fin.castSucc j)) i _ (hdiff _)
    rw [heq]
    exact hg.mul hfd
  have hpb : ∀ (i : Fin k) (w : Fin (k + 1) → Phase), ‖pairInt I ψ g i w‖ ≤ max Cg 0 * (BK * Kψ) := by
    intro i w
    unfold pairInt
    by_cases hg' : g w = 0
    · rw [hg', zero_mul, norm_zero]
      exact mul_nonneg hCg (mul_nonneg hBK0 ((norm_nonneg _).trans (hKψ.bound1 0)))
    · have hgc : GoodConf I A N w := by
        by_contra h
        exact hg' (hgood w h)
      rw [norm_mul, Real.norm_of_nonneg (hg0 w)]
      refine mul_le_mul ((hgb w).1.trans (le_max_left _ _)) ?_ (norm_nonneg _) hCg
      exact (norm_inner_le_norm _ _).trans (mul_le_mul (hBK w hgc i) (gradVel_norm_le hKψ _ i _ _)
        (norm_nonneg _) hBK0)
  have hint : ∀ i : Fin k, Integrable (pairInt I ψ g i) := fun i =>
    integrable_of_bdd_supp h𝒦.isClosed.measurableSet h𝒦.measure_lt_top.ne (hpi i).aestronglyMeasurable
      (fun w => hpb i w) (fun w hw => by
        unfold pairInt
        rw [(hgb w).2 hw, zero_mul])
  have hstep : ∀ i : Fin k, (((N : ℝ) - k) / N) * ∫ w, pairInt I ψ g i w
      = ∫ z, inner ℝ (Jreg I N k i g z) (gradient (fun v => ψ (Function.update z i ((z i).1, v))) (z i).2) := by
    intro i
    rw [integral_snoc_eq k (hint i), ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun zz => ?_)
    dsimp only
    rw [inner_gradient_slice_v ψ zz i _ (hdiff zz)]
    simp only [pairInt_snoc I hdiff g i zz]
    unfold Jreg
    rw [fderiv_smul_integral ψ zz i _ _ (integrable_yu_pair I A hN h𝒦 hg hg0 hgb hgood zz i)]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun yu => ?_)
    simp only [map_smul, smul_eq_mul]
  rw [integral_withDensity_eq_integral_toReal_smul (f := fun z => ENNReal.ofReal (g z))
    (ENNReal.measurable_ofReal.comp hg) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hfin : ∀ w, (ENNReal.ofReal (g w)).toReal • ∑ i : Fin k,
      inner ℝ (I.K ((w (Fin.castSucc i)).1 - (w (Fin.last k)).1))
        (gradient (fun v => ψ (Function.update (fun j : Fin k => w (Fin.castSucc j)) i
          ((w (Fin.castSucc i)).1, v))) (w (Fin.castSucc i)).2)
      = ∑ i : Fin k, pairInt I ψ g i w := by
    intro w
    rw [ENNReal.toReal_ofReal (hg0 w), smul_eq_mul, Finset.mul_sum]
    rfl
  simp only [hfin]
  rw [integral_finsetSum _ fun i _ => hint i, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => hstep i

/-- The measure `muK` is `SFinite`: it is the pushforward of a withDensity of the sigma-finite product `Pr`. -/
theorem muK_sfinite (I : Interaction) (N : ℕ) [NeZero N] (A0 A M Cs : ℝ) {k : ℕ} (hk : k ≤ N)
    (ν : Measure (UH N)) [SFinite ν] {W : Measure C(ℝ≥0, Pos)} [IsProbabilityMeasure W]
    {Zr : ℝ≥0 → Samp (UH N) N → Config N} (t : ℝ≥0) :
    SFinite (muK N I.ε A0 A M Cs I.geom ν W Zr hk t) := by
  unfold muK survMeasure
  infer_instance

/-- The mass of a density `μ ≪ volume` which is bounded by `Cg` and supported in `𝒦` is at most `Cg · vol 𝒦`. -/
theorem mass_le_of_density {k : ℕ} (μ : Measure (Fin k → Phase)) (hac : μ ≪ volume) [SFinite μ] (Cg : ℝ)
    {𝒦 : Set (Fin k → Phase)} (h𝒦 : IsCompact 𝒦)
    (hae : ∀ᵐ z ∂(volume : Measure (Fin k → Phase)),
      μ.rnDeriv volume z ≤ ENNReal.ofReal Cg ∧ (z ∉ 𝒦 → μ.rnDeriv volume z = 0)) :
    μ univ ≤ ENNReal.ofReal Cg * volume 𝒦 := by
  rw [← Measure.withDensity_rnDeriv_eq μ volume hac, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  calc ∫⁻ z, μ.rnDeriv volume z ∂volume
      ≤ ∫⁻ z, 𝒦.indicator (fun _ => ENNReal.ofReal Cg) z ∂volume := by
        refine lintegral_mono_ae (hae.mono fun z hz => ?_)
        by_cases hzK : z ∈ 𝒦
        · rw [indicator_of_mem hzK]
          exact hz.1
        · rw [indicator_of_notMem hzK, hz.2 hzK]
    _ = ENNReal.ofReal Cg * volume 𝒦 := lintegral_indicator_const h𝒦.measurableSet _

/-- A density `μ ≪ volume` with the bound of `mass_le_of_density` gives `μ 𝒦ᶜ = 0`. -/
theorem compl_null_of_density {k : ℕ} (μ : Measure (Fin k → Phase)) (hac : μ ≪ volume) [SFinite μ] (Cg : ℝ)
    {𝒦 : Set (Fin k → Phase)} (h𝒦 : IsCompact 𝒦)
    (hae : ∀ᵐ z ∂(volume : Measure (Fin k → Phase)),
      μ.rnDeriv volume z ≤ ENNReal.ofReal Cg ∧ (z ∉ 𝒦 → μ.rnDeriv volume z = 0)) :
    μ 𝒦ᶜ = 0 := by
  rw [← Measure.withDensity_rnDeriv_eq μ volume hac,
    withDensity_apply _ h𝒦.isClosed.measurableSet.compl]
  have h0 : ∀ᵐ z ∂(volume.restrict 𝒦ᶜ), μ.rnDeriv volume z = 0 := by
    filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem h𝒦.isClosed.measurableSet.compl] with z hz1 hz2
    exact hz1.2 hz2
  rw [lintegral_congr_ae h0, lintegral_zero]

/-- A measure `μ ≪ volume` with `μ 𝒦ᶜ = 0` is absolutely continuous with respect to `volume.restrict 𝒦`. -/
theorem ac_restrict_of_null {k : ℕ} (μ : Measure (Fin k → Phase)) (hac : μ ≪ volume) {𝒦 : Set (Fin k → Phase)}
    (h𝒦 : MeasurableSet 𝒦) (h0 : μ 𝒦ᶜ = 0) : μ ≪ volume.restrict 𝒦 := by
  intro s hs
  rw [Measure.restrict_apply' h𝒦] at hs
  have h1 : μ (s ∩ 𝒦) = 0 := hac hs
  refine le_antisymm ?_ zero_le
  calc μ s ≤ μ ((s ∩ 𝒦) ∪ 𝒦ᶜ) := measure_mono fun x hx => by
          by_cases hxK : x ∈ 𝒦
          · exact Or.inl ⟨hx, hxK⟩
          · exact Or.inr hxK
    _ ≤ μ (s ∩ 𝒦) + μ 𝒦ᶜ := measure_union_le _ _
    _ = 0 := by rw [h1, h0, add_zero]

/-- **Joint density of the first `k` particles** (blueprint `exists_joint_density`): a version of the density of
`muK` which is jointly measurable, bounded, with compact support, and vanishes off the good configurations. -/
theorem exists_joint_density {ρ : ℝ} (I : Interaction) (N : ℕ) [NeZero N] (A0 A M Cs : ℝ) (hCs : 0 ≤ Cs)
    {Kt : Pos → Pos} (hK : RegKernel I ρ Kt) {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W)
    {Zr : ℝ≥0 → Samp (UH N) N → Config N} {ν : Measure (UH N)}
    (hZ : IsRegProcess Kt (fun u : UH N => u.1) I.σ ν W Zr)
    {Λ : ℝ} {μN : Measure (Config N)} {ρ0 : ℝ} (hμ : μN ≤ ENNReal.ofReal Λ • (volume : Measure (Config N)))
    (hν : ν = nuH I N μN ρ0) {k : ℕ} (hk : k ≤ N) (T : ℝ≥0) :
    ∃ g : ℝ → (Fin k → Phase) → ℝ, (Measurable fun q : ℝ × (Fin k → Phase) => g q.1 q.2) ∧ (∀ t z, 0 ≤ g t z) ∧
      (∃ (Cg : ℝ) (𝒦 : Set (Fin k → Phase)), IsCompact 𝒦 ∧ ∀ t z, g t z ≤ Cg ∧ (z ∉ 𝒦 → g t z = 0)) ∧
      (∀ t z, ¬ GoodConf I A N z → g t z = 0) ∧
      ∀ t : ℝ≥0, t ≤ T → muK N I.ε A0 A M Cs I.geom ν W Zr hk t = volume.withDensity fun z => ENNReal.ofReal (g t z) := by
  classical
  have hνS : SigmaFinite ν := by
    rw [hν]
    obtain ⟨C, hC, hfst⟩ := nuH_fst_le N I μN hμ ρ0
    exact nuH_sigmaFinite N I μN ρ0 hC hfst
  haveI : SFinite ν := by infer_instance
  haveI : IsProbabilityMeasure W := hW.isProbabilityMeasure
  obtain ⟨Cg, 𝒦, h𝒦, hden⟩ := muK_density N I A0 A M Cs hCs hK hW hZ hμ hν hk T
  have h𝒦m : MeasurableSet 𝒦 := h𝒦.isClosed.measurableSet
  -- the clamped kernel `t ↦ muK (t ∧ T)`
  have hmeasK : Measurable fun t : ℝ≥0 => muK N I.ε A0 A M Cs I.geom ν W Zr hk (min t T) := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    exact (muK_measurable_coe N I.ε A0 A M Cs hCs I.geom hW hZ.cont hZ.adapted hk hs).comp
      (measurable_id.min measurable_const)
  obtain ⟨κ, hκ⟩ : ∃ κ : ProbabilityTheory.Kernel ℝ≥0 (Fin k → Phase),
      ∀ t, κ t = muK N I.ε A0 A M Cs I.geom ν W Zr hk (min t T) :=
    ⟨⟨fun t => muK N I.ε A0 A M Cs I.geom ν W Zr hk (min t T), hmeasK⟩, fun t => rfl⟩
  have hsf : ∀ t, SFinite (κ t) := fun t => by
    rw [hκ t]
    exact muK_sfinite I N A0 A M Cs hk ν _
  have hac' : ∀ t, κ t ≪ volume := fun t => by
    rw [hκ t]
    exact (hden (min t T) (min_le_right t T)).1
  have hae' : ∀ t, ∀ᵐ z ∂(volume : Measure (Fin k → Phase)),
      (κ t).rnDeriv volume z ≤ ENNReal.ofReal Cg ∧ (z ∉ 𝒦 → (κ t).rnDeriv volume z = 0) := fun t => by
    rw [hκ t]
    exact (hden (min t T) (min_le_right t T)).2
  haveI : IsFiniteKernel κ := ⟨⟨ENNReal.ofReal Cg * volume 𝒦,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top h𝒦.measure_lt_top, fun t => by
      haveI := hsf t
      exact mass_le_of_density (κ t) (hac' t) Cg h𝒦 (hae' t)⟩⟩
  -- the reference kernel `volume.restrict 𝒦`
  obtain ⟨η, hη⟩ : ∃ η : ProbabilityTheory.Kernel ℝ≥0 (Fin k → Phase), ∀ t, η t = volume.restrict 𝒦 :=
    ⟨⟨fun _ => volume.restrict 𝒦, measurable_const⟩, fun t => rfl⟩
  haveI : IsFiniteKernel η := ⟨⟨volume 𝒦, h𝒦.measure_lt_top, fun t => by simp [hη t]⟩⟩
  obtain ⟨R, hR⟩ : ∃ R : ℝ≥0 → (Fin k → Phase) → ℝ≥0∞,
      R = fun t z => ProbabilityTheory.Kernel.rnDeriv κ η t z := ⟨_, rfl⟩
  have hRm : Measurable fun p : ℝ≥0 × (Fin k → Phase) => R p.1 p.2 := by
    rw [hR]
    exact ProbabilityTheory.Kernel.measurable_rnDeriv κ η
  have hRa : ∀ t, R t =ᵐ[volume.restrict 𝒦] fun z => (κ t).rnDeriv (volume.restrict 𝒦) z := by
    intro t
    rw [hR]
    have h := ProbabilityTheory.Kernel.rnDeriv_eq_rnDeriv_measure (κ := κ) (η := η) (a := t)
    rw [hη t] at h
    exact h
  have hkey : ∀ t, (volume.restrict 𝒦).withDensity (R t) = κ t := fun t => by
    haveI := hsf t
    rw [withDensity_congr_ae (hRa t)]
    exact Measure.withDensity_rnDeriv_eq (κ t) _ (ac_restrict_of_null (κ t) (hac' t) h𝒦m
      (compl_null_of_density (κ t) (hac' t) Cg h𝒦 (hae' t)))
  have hvol : ∀ t, volume.withDensity (𝒦.indicator (R t)) = κ t := fun t => by
    rw [withDensity_indicator h𝒦m, hkey t]
  have hRind : ∀ t, (κ t).rnDeriv volume =ᵐ[volume] 𝒦.indicator (R t) := fun t => by
    have hm : Measurable (𝒦.indicator (R t)) :=
      (hRm.comp (measurable_const.prodMk measurable_id)).indicator h𝒦m
    have h1 := Measure.rnDeriv_withDensity (volume : Measure (Fin k → Phase)) hm
    rw [hvol t] at h1
    exact h1
  -- the density
  obtain ⟨g, hg⟩ : ∃ g : ℝ → (Fin k → Phase) → ℝ, ∀ t z, g t z =
      if t ≤ (T : ℝ) then (if z ∈ 𝒦 ∧ GoodConf I A N z then min (max Cg 0) (R t.toNNReal z).toReal else 0)
      else 0 := ⟨_, fun t z => rfl⟩
  have hgm : Measurable fun q : ℝ × (Fin k → Phase) => g q.1 q.2 := by
    have hset1 : MeasurableSet {q : ℝ × (Fin k → Phase) | q.1 ≤ (T : ℝ)} :=
      measurableSet_le measurable_fst measurable_const
    have hset2 : MeasurableSet {q : ℝ × (Fin k → Phase) | q.2 ∈ 𝒦 ∧ GoodConf I A N q.2} :=
      (measurable_snd h𝒦m).inter (measurable_snd (measurableSet_goodConf I A N k))
    have hR2 : Measurable fun q : ℝ × (Fin k → Phase) => (R q.1.toNNReal q.2).toReal :=
      ENNReal.measurable_toReal.comp (hRm.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd))
    have hR3 : Measurable fun q : ℝ × (Fin k → Phase) => min (max Cg 0) (R q.1.toNNReal q.2).toReal :=
      measurable_const.min hR2
    have hfun : (fun q : ℝ × (Fin k → Phase) => g q.1 q.2) = fun q =>
        if q.1 ≤ (T : ℝ) then (if q.2 ∈ 𝒦 ∧ GoodConf I A N q.2 then min (max Cg 0) (R q.1.toNNReal q.2).toReal
          else 0) else 0 := funext fun q => hg q.1 q.2
    rw [hfun]
    exact Measurable.ite hset1 (Measurable.ite hset2 hR3 measurable_const) measurable_const
  have hnonneg : ∀ t z, 0 ≤ g t z := by
    intro t z
    rw [hg]
    split_ifs <;> first | exact le_min (le_max_right _ _) ENNReal.toReal_nonneg | exact le_rfl
  refine ⟨g, hgm, hnonneg, ⟨max Cg 0, 𝒦, h𝒦, fun t z => ?_⟩, fun t z hz => ?_, fun t ht => ?_⟩
  · refine ⟨?_, fun hzK => ?_⟩
    · rw [hg]
      split_ifs <;> first | exact min_le_left _ _ | exact le_max_right _ _
    · rw [hg]
      split_ifs with h1 h2
      · exact absurd h2.1 hzK
      · rfl
      · rfl
  · rw [hg]
    split_ifs with h1 h2
    · exact absurd h2.2 hz
    · rfl
    · rfl
  · have htT : (t : ℝ) ≤ (T : ℝ) := by exact_mod_cast ht
    have hmin : min t T = t := min_eq_left ht
    have hκt : κ t = muK N I.ε A0 A M Cs I.geom ν W Zr hk t := by
      rw [hκ t, hmin]
    have hfa : (muK N I.ε A0 A M Cs I.geom ν W Zr hk t).rnDeriv volume =ᵐ[volume] 𝒦.indicator (R t) := by
      rw [← hκt]
      exact hRind t
    have hae_t : ∀ᵐ z ∂(volume : Measure (Fin k → Phase)),
        (muK N I.ε A0 A M Cs I.geom ν W Zr hk t).rnDeriv volume z ≤ ENNReal.ofReal Cg ∧
          (z ∉ 𝒦 → (muK N I.ε A0 A M Cs I.geom ν W Zr hk t).rnDeriv volume z = 0) :=
      (hden t ht).2
    haveI : SFinite (muK N I.ε A0 A M Cs I.geom ν W Zr hk t) := muK_sfinite I N A0 A M Cs hk ν t
    have hgood' : ∀ᵐ z ∂(volume : Measure (Fin k → Phase)),
        (muK N I.ε A0 A M Cs I.geom ν W Zr hk t).rnDeriv volume z ≠ 0 → GoodConf I A N z := by
      have hmuK := muK_ae_good I N A0 A M Cs hk ν hW hZ.cont hZ.adapted t
      rw [← Measure.withDensity_rnDeriv_eq _ volume (hden t ht).1] at hmuK
      exact (ae_withDensity_iff (Measure.measurable_rnDeriv _ _)).1 hmuK
    have hpt : (muK N I.ε A0 A M Cs I.geom ν W Zr hk t).rnDeriv volume =ᵐ[volume]
        fun z => ENNReal.ofReal (g t z) := by
      filter_upwards [hfa, hae_t, hgood'] with z hfz hae_z hgz
      show _ = ENNReal.ofReal (g t z)
      rw [hg, if_pos htT, Real.toNNReal_coe]
      by_cases hzK : z ∈ 𝒦
      · by_cases hGC : GoodConf I A N z
        · have hRz : R t z = (muK N I.ε A0 A M Cs I.geom ν W Zr hk t).rnDeriv volume z := by
            rw [hfz, indicator_of_mem hzK]
          have hne : (muK N I.ε A0 A M Cs I.geom ν W Zr hk t).rnDeriv volume z ≠ ⊤ :=
            ne_top_of_le_ne_top ENNReal.ofReal_ne_top hae_z.1
          have hx : ((muK N I.ε A0 A M Cs I.geom ν W Zr hk t).rnDeriv volume z).toReal ≤ max Cg 0 :=
            ENNReal.toReal_le_of_le_ofReal (le_max_right _ _)
              (hae_z.1.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
          rw [if_pos ⟨hzK, hGC⟩, hRz, min_eq_right hx, ENNReal.ofReal_toReal hne]
        · have h0 : (muK N I.ε A0 A M Cs I.geom ν W Zr hk t).rnDeriv volume z = 0 := by
            by_contra h
            exact hGC (hgz h)
          rw [if_neg (show ¬(z ∈ 𝒦 ∧ GoodConf I A N z) from fun h => hGC h.2), ENNReal.ofReal_zero, h0]
      · have h0 : (muK N I.ε A0 A M Cs I.geom ν W Zr hk t).rnDeriv volume z = 0 := hae_z.2 hzK
        rw [if_neg (show ¬(z ∈ 𝒦 ∧ GoodConf I A N z) from fun h => hzK h.1), ENNReal.ofReal_zero, h0]
    rw [← Measure.withDensity_rnDeriv_eq _ volume (hden t ht).1]
    exact withDensity_congr_ae hpt

end

end VPFPChaos.Hierarchy
