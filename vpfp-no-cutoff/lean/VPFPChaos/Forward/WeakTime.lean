module

public import VPFPChaos.Forward.Defs
public import VPFPChaos.Infra.Dynkin.GenK
public import VPFPChaos.Infra.ODE.Uniqueness
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# The weak formulation with time-dependent tests

The uniform support condition keeps the test functions and their derivatives away from
collisions and infinity, also when the measure is supported on the torus cell.
-/

@[expose] public section

open CoulombCutoff MeasureTheory Filter Set Metric
open scoped NNReal ENNReal Topology

namespace VPFPChaos

/-- The uniform support region in the time-dependent test is closed. -/
private theorem weakTime_closed_Kcl (I : Interaction) (N : ℕ) (δ R : ℝ) :
    IsClosed (Kcl I N δ R) := by
  have hsep : IsClosed {z : Config N | ∀ i j : Fin N, i ≠ j → ∀ y ∈ I.geom.periods,
      δ ≤ ‖(z i).1 - (z j).1 - y‖} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_iInter fun y => isClosed_iInter fun _ =>
        isClosed_le continuous_const (by fun_prop)
  have hv : IsClosed {z : Config N | ∀ i, ‖(z i).2‖ ≤ R} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const
  have hx : IsClosed {z : Config N | I.geom = Geometry.whole → ∀ i, ‖(z i).1‖ ≤ R} := by
    by_cases h : I.geom = Geometry.whole
    · simp only [h, true_implies, Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const
    · simp [h]
  exact hsep.inter (hv.inter hx)

/-- A test with closed support is locally zero outside the supporting set. -/
private theorem weakTime_eventually_zero {N : ℕ} {S : Set (Config N)} (hS : IsClosed S)
    {ψ : Config N → ℝ} (hψ : ∀ z, ψ z ≠ 0 → z ∈ S) {z : Config N} (hz : z ∉ S) :
    ψ =ᶠ[𝓝 z] (fun _ => 0) := by
  filter_upwards [hS.isOpen_compl.mem_nhds hz] with q hq
  by_contra hn
  exact hq (hψ q hn)

/-- All generator terms vanish when the test is locally zero. -/
private theorem weakTime_gen_zero {I : Interaction} {N : ℕ} {ψ : Config N → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) {z : Config N} (hz : ψ =ᶠ[𝓝 z] (fun _ => 0)) :
    configGen I N ψ z = 0 := by
  have hd : fderiv ℝ ψ z = 0 := by
    rw [hz.fderiv_eq]
    simp
  have hdd : iteratedFDeriv ℝ 2 ψ z = 0 := by
    rw [(hz.iteratedFDeriv ℝ 2).eq_of_nhds]
    simp
  rw [← Dynkin.genK_eq_configGen, Dynkin.genK_eq_closed (hψ.of_le (by norm_num)), hd, hdd]
  simp

/-- Translating a position by a period preserves the force off collisions. -/
private theorem weakTime_force_shift {I : Interaction} {N : ℕ} (z : Config N)
    (hz : z ∈ collisionFree I.geom N) (i : Fin N) (y : Pos) (hy : y ∈ I.geom.periods) :
    force I N (z + Pi.single i (y, 0)) = force I N z := by
  classical
  funext k
  unfold force
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
  have hkj := Ne.symm hjk
  have hper : (z k).1 - (z j).1 ∉ I.geom.periods := hz k j hkj
  by_cases hk : k = i
  · subst k
    rw [Pi.add_apply, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hjk]
    simp only [Prod.fst_add, add_zero]
    rw [show (z i).1 + y - (z j).1 = (z i).1 - (z j).1 + y by abel]
    exact K_add_period I hy hper
  · by_cases hji : j = i
    · subst j
      rw [Pi.add_apply, Pi.add_apply, Pi.single_eq_of_ne hk, Pi.single_eq_same]
      simp only [Prod.fst_add, add_zero]
      rw [show (z k).1 - ((z i).1 + y) = (z k).1 - (z i).1 + -y by abel]
      have hneg : -y ∈ I.geom.periods := by
        simpa using (Geometry.sub_mem_periods I.geom (Geometry.zero_mem_periods I.geom) hy)
      exact K_add_period I hneg hper
    · rw [Pi.add_apply, Pi.add_apply, Pi.single_eq_of_ne hk, Pi.single_eq_of_ne hji]
      simp

/-- Periodicity of the collision-free generator, including its zero values where the test vanishes
locally at collisions. -/
private theorem weakTime_gen_periodic {I : Interaction} {N : ℕ} {ψ : Config N → ℝ}
    (hψ : IsForwardTest I.geom N ψ) {δ R : ℝ} (hδ : 0 < δ)
    (hsupp : ∀ z, ψ z ≠ 0 → z ∈ Kcl I N δ R) :
    IsPeriodicConfig I.geom N (configGen I N ψ) := by
  classical
  intro z i y hy
  let a : Config N := Pi.single i (y, 0)
  have ha (q : Config N) : q + a = Function.update q i ((q i).1 + y, (q i).2) := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [a]
      apply Prod.ext <;> simp [Prod.fst_add, Prod.snd_add]
    · simp [a, hj]
  have hp : (fun q => ψ (q + a)) = ψ := funext fun q => by
    rw [ha]
    exact hψ.2.2.1 q i y hy
  have hd : fderiv ℝ ψ (z + a) = fderiv ℝ ψ z := by
    rw [← fderiv_comp_add_right a, hp]
  have hdd : iteratedFDeriv ℝ 2 ψ (z + a) = iteratedFDeriv ℝ 2 ψ z := by
    rw [← iteratedFDeriv_comp_add_right 2 a z, hp]
  rw [← ha z]
  simp only [← Dynkin.genK_eq_configGen, Dynkin.genK_eq_closed (hψ.1.of_le (by norm_num)), hd, hdd]
  have hv (j : Fin N) : ((z + a) j).2 = (z j).2 := by
    by_cases hj : j = i
    · subst j; simp [a]
    · simp [a, hj]
  simp only [hv]
  by_cases hz : z ∈ collisionFree I.geom N
  · rw [show force I N (z+a) = force I N z from weakTime_force_shift z hz i y hy]
  · have hz' : z ∉ Kcl I N δ R := by
      intro hzK
      apply hz
      intro k j hkj hmem
      have := hzK.1 k j hkj _ hmem
      simp at this
      linarith
    have hz0 := weakTime_eventually_zero (weakTime_closed_Kcl I N δ R) hsupp hz'
    have hd0 : fderiv ℝ ψ z = 0 := by rw [hz0.fderiv_eq]; simp
    simp [hd0]

/-- A time slice of a jointly continuous function is continuous. -/
private theorem weakTime_slice_cont {N : ℕ} {T : ℝ} {f : ℝ → Config N → ℝ}
    (hf : ContinuousOn (fun q : ℝ × Config N => f q.1 q.2) (Icc 0 T ×ˢ univ))
    {s : ℝ} (hs : s ∈ Icc 0 T) : Continuous (f s) := by
  rw [← continuousOn_univ]
  have hpair : Continuous (fun z : Config N => (s,z)) := by fun_prop
  exact hf.comp hpair.continuousOn (fun z _ => ⟨hs, mem_univ z⟩)

/-- A closed support bound on the carried domain makes time continuity uniform there. -/
private theorem weakTime_uniform {N : ℕ} {T B : ℝ} {D : Set (Config N)}
    {f : ℝ → Config N → ℝ}
    (hf : ContinuousOn (fun q : ℝ × Config N => f q.1 q.2) (Icc 0 T ×ˢ univ))
    (hz : ∀ s ∈ Icc 0 T, ∀ z ∈ D, z ∉ closedBall 0 B → f s z = 0) :
    ∀ ε > 0, ∃ d > 0, ∀ s ∈ Icc 0 T, ∀ r ∈ Icc 0 T, dist s r < d →
      ∀ z ∈ D, |f s z - f r z| ≤ ε := by
  have hc : IsCompact (Icc 0 T ×ˢ closedBall (0 : Config N) B) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  have huc := hc.uniformContinuousOn_of_continuous (hf.mono
    (Set.prod_mono_right (Set.subset_univ _)))
  intro ε hε
  obtain ⟨d, hd, hclose⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
  refine ⟨d, hd, fun s hs r hr hsr z hzD => ?_⟩
  by_cases hzb : z ∈ closedBall (0 : Config N) B
  · have hab : dist (s,z) (r,z) < d := by
      rw [Prod.dist_eq, dist_self, max_lt_iff]
      exact ⟨hsr, hd⟩
    exact (by simpa [Real.dist_eq] using
      (hclose (s,z) ⟨hs,hzb⟩ (r,z) ⟨hr,hzb⟩ hab).le)
  · simp [hz s hs z hzD hzb, hz r hr z hzD hzb, hε.le]

/-- Jointly continuous supported observables are uniformly bounded on the carried domain. -/
private theorem weakTime_bound {N : ℕ} {T B : ℝ} {D : Set (Config N)}
    {f : ℝ → Config N → ℝ}
    (hf : ContinuousOn (fun q : ℝ × Config N => f q.1 q.2) (Icc 0 T ×ˢ univ))
    (hz : ∀ s ∈ Icc 0 T, ∀ z ∈ D, z ∉ closedBall 0 B → f s z = 0) :
    ∃ C ≥ 0, ∀ s ∈ Icc 0 T, ∀ z ∈ D, |f s z| ≤ C := by
  have hc : IsCompact (Icc 0 T ×ˢ closedBall (0 : Config N) B) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  have hcont : ContinuousOn (fun q : ℝ × Config N => |f q.1 q.2|)
      (Icc 0 T ×ˢ closedBall 0 B) := continuous_abs.comp_continuousOn
    (hf.mono (Set.prod_mono_right (Set.subset_univ _)))
  obtain ⟨C, hC⟩ := hc.bddAbove_image hcont
  refine ⟨max C 0, le_max_right _ _, fun s hs z hzD => ?_⟩
  by_cases hzb : z ∈ closedBall (0 : Config N) B
  · exact le_trans (hC ⟨(s,z),⟨hs,hzb⟩,rfl⟩) (le_max_left _ _)
  · simp [hz s hs z hzD hzb]

/-- Narrow continuity suffices for a continuous periodic test bounded only on the carried domain:
clip it to a bounded continuous periodic test. -/
private theorem weakTime_narrow_on_domain {I : Interaction} {N : ℕ} {T : ℝ≥0}
    {μ : Measure (Config N)} {ν : ℝ → Measure (Config N)} (hν : IsForwardSol I T μ ν)
    {φ : Config N → ℝ} (hφ : Continuous φ) (hp : IsPeriodicConfig I.geom N φ)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ z ∈ domainConfig I.geom N, |φ z| ≤ C) :
    ContinuousOn (fun s => ∫ z, φ z ∂(ν s)) (Icc (0 : ℝ) T) := by
  let g : Config N → ℝ := fun z => min C (max (-C) (φ z))
  have hg : IsConfigBCF I.geom N g := by
    refine ⟨by unfold g; fun_prop, ⟨C, fun z => ?_⟩, ?_⟩
    · rw [abs_le]
      unfold g
      exact ⟨le_min (by linarith) (le_max_left _ _), min_le_left _ _⟩
    · intro z i y hy
      simp only [g, hp z i y hy]
  apply (hν.narrowContinuous g hg).congr
  intro s hs
  apply integral_congr_ae
  have hae : ∀ᵐ z ∂(ν s), z ∈ domainConfig I.geom N := ae_iff.mpr (hν.carried s hs)
  filter_upwards [hae] with z hz
  have h := abs_le.mp (hb z hz)
  simp [g, max_eq_right h.1, min_eq_right h.2]

/-- A slice is integrable for each narrowly continuous probability on the carried domain. -/
private theorem weakTime_slice_integrable {I : Interaction} {N : ℕ} {T : ℝ≥0}
    {μ : Measure (Config N)} {ν : ℝ → Measure (Config N)} (hν : IsForwardSol I T μ ν)
    {f : ℝ → Config N → ℝ} (hf : ContinuousOn (fun q : ℝ × Config N => f q.1 q.2)
      (Icc (0 : ℝ) T ×ˢ univ)) {C : ℝ}
    (hb : ∀ s ∈ Icc (0 : ℝ) T, ∀ z ∈ domainConfig I.geom N, |f s z| ≤ C)
    {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) T) (hb' : b ∈ Icc (0 : ℝ) T) :
    Integrable (f b) (ν a) := by
  let := hν.isProbabilityMeasure a ha
  apply Integrable.of_bound (weakTime_slice_cont hf hb').aestronglyMeasurable C
  have hae : ∀ᵐ z ∂(ν a), z ∈ domainConfig I.geom N := ae_iff.mpr (hν.carried a ha)
  filter_upwards [hae] with z hz
  simpa only [Real.norm_eq_abs] using hb b hb' z hz

/-- Integrating a jointly continuous, uniformly supported periodic observable against a
narrowly continuous probability is jointly continuous in the two time arguments. -/
private theorem weakTime_joint_integral {I : Interaction} {N : ℕ} {T : ℝ≥0}
    {μ : Measure (Config N)} {ν : ℝ → Measure (Config N)} (hν : IsForwardSol I T μ ν)
    {f : ℝ → Config N → ℝ} {B : ℝ}
    (hf : ContinuousOn (fun q : ℝ × Config N => f q.1 q.2) (Icc (0 : ℝ) T ×ˢ univ))
    (hp : ∀ s ∈ Icc (0 : ℝ) T, IsPeriodicConfig I.geom N (f s))
    (hz : ∀ s ∈ Icc (0 : ℝ) T, ∀ z ∈ domainConfig I.geom N, z ∉ closedBall 0 B → f s z = 0) :
    ContinuousOn (fun q : ℝ × ℝ => ∫ z, f q.2 z ∂(ν q.1))
      (Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) T) := by
  obtain ⟨C,hC,hb⟩ := weakTime_bound hf hz
  rw [Metric.continuousOn_iff]
  intro p hp' ε hε
  obtain ⟨d,hd,huct⟩ := weakTime_uniform hf hz (ε/3) (by positivity)
  have hfix := weakTime_narrow_on_domain hν (weakTime_slice_cont hf hp'.2)
    (hp p.2 hp'.2) hC (hb p.2 hp'.2)
  obtain ⟨e,he,hucx⟩ := Metric.continuousOn_iff.mp hfix p.1 hp'.1 (ε/3) (by positivity)
  refine ⟨min d e, lt_min hd he, fun q hq hqp => ?_⟩
  have hq1 : dist q.1 p.1 < e := by
    apply lt_of_lt_of_le _ (min_le_right d e)
    exact lt_of_le_of_lt (le_max_left _ _) (by simpa only [Prod.dist_eq] using hqp)
  have hq2 : dist q.2 p.2 < d := by
    apply lt_of_lt_of_le _ (min_le_left d e)
    exact lt_of_le_of_lt (le_max_right _ _) (by simpa only [Prod.dist_eq] using hqp)
  have hiq := weakTime_slice_integrable hν hf hb hq.1 hq.2
  have hip := weakTime_slice_integrable hν hf hb hq.1 hp'.2
  have hbound : |(∫ z, f q.2 z ∂(ν q.1)) - ∫ z, f p.2 z ∂(ν q.1)| ≤ ε/3 := by
    rw [← integral_sub hiq hip, ← Real.norm_eq_abs]
    let := hν.isProbabilityMeasure q.1 hq.1
    have hae : ∀ᵐ z ∂(ν q.1), z ∈ domainConfig I.geom N := ae_iff.mpr (hν.carried q.1 hq.1)
    have hnorm : ∀ᵐ z ∂(ν q.1), ‖f q.2 z - f p.2 z‖ ≤ ε/3 := by
      filter_upwards [hae] with z hzD
      simpa only [Real.norm_eq_abs] using huct q.2 hq.2 p.2 hp'.2 hq2 z hzD
    simpa using norm_integral_le_of_norm_le_const hnorm
  rw [Real.dist_eq]
  have hfix' := hucx q.1 hq.1 hq1
  rw [Real.dist_eq] at hfix'
  calc
    _ ≤ |(∫ z, f q.2 z ∂(ν q.1)) - ∫ z, f p.2 z ∂(ν q.1)| +
          |(∫ z, f p.2 z ∂(ν q.1)) - ∫ z, f p.2 z ∂(ν p.1)| :=
      abs_sub_le _ _ _
    _ < ε := by linarith

/-- The position norm on the unit torus cell is at most two. -/
private theorem weakTime_cell_bound (x : Pos) (hx : x ∈ Geometry.cell .torus) : ‖x‖ ≤ 2 := by
  change ∀ i, 0 ≤ x i ∧ x i < 1 at hx
  have h3 : ∀ i, x i ^ 2 ≤ 1 := fun i => by
    nlinarith [(hx i).1, (hx i).2]
  rw [EuclideanSpace.norm_eq]
  apply Real.sqrt_le_iff.2
  refine ⟨by norm_num, ?_⟩
  simp only [Real.norm_eq_abs, sq_abs]
  have hsum : ∑ i : Fin 3, x i ^ 2 ≤ ∑ _i : Fin 3, (1 : ℝ) :=
    Finset.sum_le_sum fun i _ => h3 i
  simp at hsum
  linarith

/-- The support is in one compact ball on the domain of the forward measures. -/
private theorem weakTime_Kcl_bound {I : Interaction} {N : ℕ} {δ R : ℝ} {z : Config N}
    (hz : z ∈ Kcl I N δ R) (hzD : z ∈ domainConfig I.geom N) :
    z ∈ closedBall 0 (max R 2) := by
  have hB : 0 ≤ max R 2 := le_trans (by norm_num) (le_max_right _ _)
  rw [mem_closedBall_zero_iff]
  apply (pi_norm_le_iff_of_nonneg hB).2
  intro i
  rw [Prod.norm_def]
  apply max_le
  · cases hg : I.geom
    · exact le_trans (hz.2.2 hg i) (le_max_left _ _)
    · have hcell : (z i).1 ∈ Geometry.cell .torus := by
        have hi := hzD i (mem_univ i)
        simpa [Geometry.domain, hg] using hi.1
      exact le_trans (weakTime_cell_bound _ hcell) (le_max_right _ _)
  · exact le_trans (hz.2.1 i) (le_max_left _ _)

/-- The derivative of the moving test satisfies the frozen spatial support and periodicity. -/
private theorem weakTime_dw_support_periodic {I : Interaction} {N : ℕ} {T : ℝ≥0}
    (hT : 0 < (T : ℝ)) {w dw : ℝ → Config N → ℝ} {δ R : ℝ}
    (hw : ∀ s ∈ Icc (0 : ℝ) T, IsForwardTest I.geom N (w s))
    (hsupp : ∀ s ∈ Icc (0 : ℝ) T, ∀ z, w s z ≠ 0 → z ∈ Kcl I N δ R)
    (hd : ∀ z : Config N, ∀ s ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt (fun u => w u z) (dw s z) (Icc (0 : ℝ) T) s) :
    (∀ s ∈ Icc (0 : ℝ) T, ∀ z, z ∉ Kcl I N δ R → dw s z = 0) ∧
    ∀ s ∈ Icc (0 : ℝ) T, IsPeriodicConfig I.geom N (dw s) := by
  have hu := uniqueDiffOn_Icc hT
  constructor
  · intro s hs z hz
    have hzero : ∀ u ∈ Icc (0 : ℝ) T, w u z = 0 := fun u hu => by
      by_contra hne
      exact hz (hsupp u hu z hne)
    have hd0 : HasDerivWithinAt (fun _ : ℝ => (0 : ℝ)) (dw s z) (Icc 0 T) s :=
      (hd z s hs).congr (fun u hu => (hzero u hu).symm) (hzero s hs).symm
    rw [← hd0.derivWithin (hu s hs)]
    change derivWithin (Function.const ℝ (0 : ℝ)) (Icc 0 (T : ℝ)) s = 0
    simp only [derivWithin_const, Pi.zero_apply]
  · intro s hs z i y hy
    have hper (u : ℝ) (hu' : u ∈ Icc (0 : ℝ) T) :
        w u (Function.update z i ((z i).1 + y, (z i).2)) = w u z :=
      (hw u hu').2.2.1 z i y hy
    have hd' := (hd (Function.update z i ((z i).1 + y, (z i).2)) s hs).congr
      (fun u hu' => (hper u hu').symm) (hper s hs).symm
    rw [← hd'.derivWithin (hu s hs), (hd z s hs).derivWithin (hu s hs)]

/-- The moving test part has the expected derivative: bound its pointwise Taylor remainder by
uniform continuity of its time derivative, then integrate against a probability measure. -/
private theorem weakTime_moving_deriv {I : Interaction} {N : ℕ} {T : ℝ≥0}
    {μ : Measure (Config N)} {ν : ℝ → Measure (Config N)} (hν : IsForwardSol I T μ ν)
    {w dw : ℝ → Config N → ℝ} {B C : ℝ}
    (hder : ∀ z : Config N, ∀ s ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt (fun u => w u z) (dw s z) (Icc (0 : ℝ) T) s)
    (hdw : ContinuousOn (fun q : ℝ × Config N => dw q.1 q.2) (Icc (0 : ℝ) T ×ˢ univ))
    (hzero : ∀ s ∈ Icc (0 : ℝ) T, ∀ z ∈ domainConfig I.geom N,
      z ∉ closedBall 0 B → dw s z = 0)
    (hbd : ∀ s ∈ Icc (0 : ℝ) T, ∀ z ∈ domainConfig I.geom N, |dw s z| ≤ C)
    (hint : ∀ a ∈ Icc (0 : ℝ) T, ∀ b ∈ Icc (0 : ℝ) T, Integrable (w b) (ν a))
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) T)
    (hcont : ContinuousWithinAt (fun a => ∫ z, dw s z ∂(ν a)) (Icc (0 : ℝ) T) s) :
    HasDerivWithinAt (fun a => (∫ z, w a z ∂(ν a)) - ∫ z, w s z ∂(ν a))
      (∫ z, dw s z ∂(ν s)) (Icc (0 : ℝ) T) s := by
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨d,hd,huc⟩ := weakTime_uniform hdw hzero (ε/3) (by positivity)
  obtain ⟨e,he,hclose⟩ := Metric.continuousWithinAt_iff.mp hcont (ε/3) (by positivity)
  have hev : ∀ᶠ a in 𝓝[Icc (0 : ℝ) T] s, dist a s < min d e :=
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds s (lt_min hd he))
  filter_upwards [self_mem_nhdsWithin, hev] with a ha has
  have hd' : dist a s < d := lt_of_lt_of_le has (min_le_left _ _)
  have he' : dist a s < e := lt_of_lt_of_le has (min_le_right _ _)
  have hsub : uIcc s a ⊆ Icc 0 T := by
    rw [uIcc]
    exact Icc_subset_Icc (le_min hs.1 ha.1) (max_le hs.2 ha.2)
  have hW : ∀ z ∈ domainConfig I.geom N,
      ‖w a z - w s z - (a-s) * dw s z‖ ≤ (ε/3) * ‖a-s‖ := by
    intro z hz
    have hdiff : ∀ u ∈ uIcc s a,
        HasDerivWithinAt (fun x => w x z - (x-s) * dw s z) (dw u z - dw s z)
          (uIcc s a) u := by
      intro u hu
      have hh := ((hasDerivWithinAt_id (s := uIcc s a) (x := u)).sub_const s).mul_const (dw s z)
      convert ((hder z u (hsub hu)).mono hsub).sub hh using 1
      · ext x; simp
      · simp
    have hn : ∀ u ∈ uIcc s a, ‖dw u z - dw s z‖ ≤ ε/3 := by
      intro u hu
      have hdist : dist u s ≤ dist a s := by
        rw [Real.dist_eq, Real.dist_eq]
        rcases le_total s a with hsa | has'
        · rw [uIcc_of_le hsa] at hu
          rw [abs_of_nonneg (sub_nonneg.mpr hu.1), abs_of_nonneg (sub_nonneg.mpr hsa)]
          linarith [hu.2]
        · rw [uIcc_of_ge has'] at hu
          rw [abs_of_nonpos (sub_nonpos.mpr hu.2), abs_of_nonpos (sub_nonpos.mpr has')]
          linarith [hu.1]
      simpa only [Real.norm_eq_abs] using huc u (hsub hu) s hs (hdist.trans_lt hd') z hz
    have hh := (convex_uIcc s a).norm_image_sub_le_of_norm_hasDerivWithin_le
      hdiff hn (left_mem_uIcc : s ∈ uIcc s a) (right_mem_uIcc : a ∈ uIcc s a)
    simpa [sub_sub, add_comm, add_left_comm, add_assoc] using hh
  let := hν.isProbabilityMeasure a ha
  have hi1 := hint a ha a ha
  have hi2 := hint a ha s hs
  have hi3 := weakTime_slice_integrable hν hdw hbd ha hs
  have hre : ‖((∫ z, w a z ∂(ν a)) - ∫ z, w s z ∂(ν a)) -
      (a-s) * ∫ z, dw s z ∂(ν a)‖ ≤ (ε/3) * ‖a-s‖ := by
    rw [← integral_sub hi1 hi2, ← integral_const_mul]
    have h12 : Integrable (fun z => w a z - w s z) (ν a) := hi1.sub hi2
    have h3 : Integrable (fun z => (a-s) * dw s z) (ν a) := hi3.const_mul _
    rw [← integral_sub h12 h3]
    have hae : ∀ᵐ z ∂(ν a), z ∈ domainConfig I.geom N := ae_iff.mpr (hν.carried a ha)
    have hpoint : ∀ᵐ z ∂(ν a), ‖w a z - w s z - (a-s) * dw s z‖ ≤ (ε/3) * ‖a-s‖ :=
      hae.mono hW
    simpa using norm_integral_le_of_norm_le_const hpoint
  have hclose' := hclose ha he'
  rw [Real.dist_eq, ← Real.norm_eq_abs] at hclose'
  simp only [sub_self, sub_zero, smul_eq_mul]
  calc
    _ = ‖(((∫ z, w a z ∂(ν a)) - ∫ z, w s z ∂(ν a)) -
      (a-s) * ∫ z, dw s z ∂(ν a)) + (a-s) *
      ((∫ z, dw s z ∂(ν a)) - ∫ z, dw s z ∂(ν s))‖ := by
      congr 1
      ring
    _ ≤ _ + _ := norm_add_le _ _
    _ ≤ (ε/3) * ‖a-s‖ + ‖a-s‖ * (ε/3) := by
      rw [norm_mul]
      exact add_le_add hre (mul_le_mul_of_nonneg_left hclose'.le (norm_nonneg _))
    _ ≤ ε * ‖a-s‖ := by nlinarith [norm_nonneg (a-s)]

/-- The weak forward equation with a time-dependent test whose supports stay uniformly separated
from collisions and bounded in velocity (and position in whole space). -/
theorem weak_timedep (I : Interaction) (T : ℝ≥0) {N : ℕ} (μ : Measure (Config N))
    (ν : ℝ → Measure (Config N)) (hν : IsForwardSol I T μ ν)
    (w dw : ℝ → Config N → ℝ) (hw : ∀ s ∈ Icc (0 : ℝ) T, IsForwardTest I.geom N (w s))
    (hunif : ∃ δ R : ℝ, 0 < δ ∧ ∀ s ∈ Icc (0 : ℝ) T, ∀ z : Config N, w s z ≠ 0 →
      (∀ i j : Fin N, i ≠ j → ∀ y ∈ I.geom.periods, δ ≤ ‖(z i).1 - (z j).1 - y‖) ∧
      (∀ i, ‖(z i).2‖ ≤ R) ∧ (I.geom = Geometry.whole → ∀ i, ‖(z i).1‖ ≤ R))
    (hder : ∀ z : Config N, ∀ s ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt (fun s' => w s' z) (dw s z) (Icc (0 : ℝ) T) s)
    (hdw : ContinuousOn (fun q : ℝ × Config N => dw q.1 q.2) (Icc (0 : ℝ) T ×ˢ univ))
    (hL : ContinuousOn (fun q : ℝ × Config N => configGen I N (w q.1) q.2) (Icc (0 : ℝ) T ×ˢ univ))
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
    ∫ z, w t z ∂(ν t) = ∫ z, w 0 z ∂μ + ∫ s in (0 : ℝ)..t, ∫ z,
      (dw s z + configGen I N (w s) z) ∂(ν s) := by
  by_cases hT : 0 < (T : ℝ)
  · obtain ⟨δ,R,hδ,hsupp⟩ := hunif
    obtain ⟨hdzero,hdper⟩ := weakTime_dw_support_periodic hT hw hsupp hder
    let L := fun s => configGen I N (w s)
    let B := max R 2
    have hwzero : ∀ s ∈ Icc (0 : ℝ) T, ∀ z ∈ domainConfig I.geom N,
        z ∉ closedBall 0 B → w s z = 0 := by
      intro s hs z hz hb
      by_contra hne
      exact hb (weakTime_Kcl_bound (hsupp s hs z hne) hz)
    have hdzero' : ∀ s ∈ Icc (0 : ℝ) T, ∀ z ∈ domainConfig I.geom N,
        z ∉ closedBall 0 B → dw s z = 0 := by
      intro s hs z hz hb
      exact hdzero s hs z (fun h => hb (weakTime_Kcl_bound h hz))
    have hLzero : ∀ s ∈ Icc (0 : ℝ) T, ∀ z ∈ domainConfig I.geom N,
        z ∉ closedBall 0 B → L s z = 0 := by
      intro s hs z hz hb
      exact weakTime_gen_zero (hw s hs).1 (weakTime_eventually_zero
        (weakTime_closed_Kcl I N δ R) (hsupp s hs) (fun h => hb (weakTime_Kcl_bound h hz)))
    have hLp : ∀ s ∈ Icc (0 : ℝ) T, IsPeriodicConfig I.geom N (L s) :=
      fun s hs => weakTime_gen_periodic (hw s hs) hδ (hsupp s hs)
    have hdjoint := weakTime_joint_integral hν hdw hdper hdzero'
    have hLjoint := weakTime_joint_integral hν hL hLp hLzero
    obtain ⟨Cd,hCd,hdb⟩ := weakTime_bound hdw hdzero'
    obtain ⟨CL,hCL,hLb⟩ := weakTime_bound hL hLzero
    have hwint : ∀ a ∈ Icc (0 : ℝ) T, ∀ b ∈ Icc (0 : ℝ) T,
        Integrable (w b) (ν a) := by
      intro a ha b hb
      have hc : ContinuousOn (fun q : ℝ × Config N => w b q.2)
          (Icc (0 : ℝ) T ×ˢ univ) :=
        (((hw b hb).1.continuous).comp continuous_snd).continuousOn
      have hz : ∀ s ∈ Icc (0 : ℝ) T, ∀ z ∈ domainConfig I.geom N,
          z ∉ closedBall 0 B → w b z = 0 := fun _ _ z hz => hwzero b hb z hz
      obtain ⟨C,hC,hbound⟩ := weakTime_bound hc hz
      exact weakTime_slice_integrable hν hc hbound ha hb
    let F := fun s => ∫ z, w s z ∂(ν s)
    let G := fun s => (∫ z, dw s z ∂(ν s)) + ∫ z, L s z ∂(ν s)
    have hdiag : Continuous (fun s : ℝ => (s,s)) := by fun_prop
    have hG : ContinuousOn G (Icc (0 : ℝ) T) := by
      apply ContinuousOn.add
      · exact hdjoint.comp hdiag.continuousOn (fun s hs => ⟨hs,hs⟩)
      · exact hLjoint.comp hdiag.continuousOn (fun s hs => ⟨hs,hs⟩)
    have hFder : ∀ s ∈ Icc (0 : ℝ) T, HasDerivWithinAt F (G s) (Icc (0 : ℝ) T) s := by
      intro s hs
      have hpair : Continuous (fun a : ℝ => (a,s)) := by fun_prop
      have hLfix : ContinuousOn (fun a => ∫ z, L s z ∂(ν a)) (Icc (0 : ℝ) T) :=
        hLjoint.comp hpair.continuousOn (fun a ha => ⟨ha,hs⟩)
      have hfix := ((hasDerivWithinAt_integral_Icc hLfix hs).const_add
        (∫ z, w s z ∂μ)).congr
          (fun a ha => (hν.weakForm (w s) (hw s hs) a ha).2)
          (hν.weakForm (w s) (hw s hs) s hs).2
      have hdfix : ContinuousWithinAt (fun a => ∫ z, dw s z ∂(ν a)) (Icc (0 : ℝ) T) s :=
        (hdjoint.comp hpair.continuousOn (fun a ha => ⟨ha,hs⟩)) s hs
      have hmove := weakTime_moving_deriv hν hder hdw hdzero' hdb hwint hs hdfix
      convert hmove.add hfix using 1
      ext a
      simp [F]
    have ht0 : 0 ≤ t := ht.1
    have hsub : Icc 0 t ⊆ Icc (0 : ℝ) T := Icc_subset_Icc le_rfl ht.2
    have hcont : ContinuousOn F (Icc (0 : ℝ) t) :=
      (fun s hs => (hFder s (hsub hs)).continuousWithinAt.mono hsub)
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht0 hcont
      (fun s hs => (hFder s (hsub (Ioo_subset_Icc_self hs))).hasDerivAt
        (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2)))
      (ContinuousOn.intervalIntegrable_of_Icc ht0 (hG.mono hsub))
    have hEq : (∫ s in (0 : ℝ)..t, G s) =
        ∫ s in (0 : ℝ)..t, ∫ z, (dw s z + L s z) ∂(ν s) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le ht0] at hs
      have hs' := hsub hs
      exact (integral_add (weakTime_slice_integrable hν hdw hdb hs' hs')
        (weakTime_slice_integrable hν hL hLb hs' hs')).symm
    rw [hEq] at hFTC
    dsimp only [F] at hFTC
    rw [hν.initial] at hFTC
    linarith
  · have hT' : (T : ℝ) = 0 := le_antisymm (le_of_not_gt hT) T.coe_nonneg
    have ht' : t = 0 := le_antisymm (by simpa [hT'] using ht.2) ht.1
    subst t
    simp [hν.initial]

end VPFPChaos
