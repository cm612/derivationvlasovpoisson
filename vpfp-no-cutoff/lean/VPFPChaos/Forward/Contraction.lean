module

public import VPFPChaos.Forward.Dominate
public import VPFPChaos.Setting.MainStatement
public import VPFPChaos.Endgame.IidBound

/-! E7: the forward contraction. The `k`-particle marginal of the time-`t` law is compared
with the `k`-fold product of the one-particle limit. The dead paths of the particle system
form an atom that the limit never charges, which accounts for the missing mass. -/

@[expose] public section

namespace VPFPChaos

open CoulombCutoff MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal

variable (I : Interaction)

/-- The geometry's wrap applied to the position of a phase point. -/
noncomputable def wrapZ (z : Phase) : Phase := (I.geom.wrap z.1, z.2)

/-- The time-`t` phase of a one-particle path (wrapped); a dead path gets a dummy value. -/
noncomputable def cemPhase (T t : ℝ≥0) (x : CemPath T) : Phase :=
  Sum.elim (fun γ => wrapZ I (γ (Set.projIcc (0 : ℝ) (T : ℝ) T.2 (t : ℝ)))) (fun _ => (0, 0)) x

/-- The wrap of a phase point is measurable. -/
theorem measurable_wrapZ : Measurable (wrapZ I) :=
  ((measurable_wrap I.geom).comp measurable_fst).prodMk measurable_snd

/-- The time-`t` phase of a one-particle path is measurable. -/
theorem measurable_cemPhase (T t : ℝ≥0) : Measurable (cemPhase I T t) := by
  have hev : Measurable fun γ : C(Set.Icc (0 : ℝ) (T : ℝ), Phase) =>
      γ (Set.projIcc (0 : ℝ) (T : ℝ) T.2 (t : ℝ)) :=
    (continuous_eval_const _).measurable
  unfold cemPhase
  exact Measurable.sumElim ((measurable_wrapZ I).comp hev) measurable_const

/-- The event that all `k` one-particle paths are alive (are not the dead point). -/
def allLeftSet (k : ℕ) (T : ℝ≥0) : Set (Fin k → CemPath T) := {x | ∀ i, (x i).isLeft}

/-- A path is alive exactly when it lies in the range of `Sum.inl`. -/
theorem isLeft_iff_mem_range {T : ℝ≥0} (y : CemPath T) :
    y.isLeft ↔ y ∈ Set.range (Sum.inl : C(Set.Icc (0 : ℝ) (T : ℝ), Phase) → CemPath T) := by
  cases y <;> simp

/-- The all-alive event is measurable. -/
theorem measurableSet_allLeftSet (k : ℕ) (T : ℝ≥0) : MeasurableSet (allLeftSet k T) := by
  have h : allLeftSet k T = ⋂ i : Fin k, (fun x : Fin k → CemPath T => x i) ⁻¹'
      Set.range (Sum.inl : C(Set.Icc (0 : ℝ) (T : ℝ), Phase) → CemPath T) := by
    ext x
    simp [allLeftSet, isLeft_iff_mem_range]
  rw [h]
  exact MeasurableSet.iInter fun i => (measurable_pi_apply i) measurableSet_range_inl

/-- The all-alive event is a product set. -/
theorem allLeftSet_eq_pi (k : ℕ) (T : ℝ≥0) :
    allLeftSet k T = Set.pi Set.univ fun _ : Fin k =>
      Set.range (Sum.inl : C(Set.Icc (0 : ℝ) (T : ℝ), Phase) → CemPath T) := by
  ext x
  simp [allLeftSet, isLeft_iff_mem_range]

/-- For `k ≥ 1`, the first `k` particles are all alive exactly when the whole system is alive
on `[0, T]`: the particle paths are either all alive or all dead. -/
theorem allLeft_iff (I : Interaction) {N k : ℕ} {T : ℝ≥0} (hk1 : 0 < k) (hk : k ≤ N)
    (z : Config N) (w : Fin N → C(ℝ≥0, Pos)) :
    (∀ i : Fin k, (pathMap I T z w (Fin.castLE hk i)).isLeft) ↔
      (T : ℝ≥0∞) < lifetime I w z := by
  by_cases h : (T : ℝ≥0∞) < lifetime I w z
  · refine iff_of_true (fun i => ?_) h
    obtain ⟨p, hp⟩ := pathMap_inl_of_lt I h (Fin.castLE hk i)
    rw [hp]
    simp
  · have hall := (pathMap_allCem_iff I (by omega : 0 < N) T z w).2 (not_lt.mp h)
    refine iff_of_false (fun hl => ?_) h
    have h0 := hl ⟨0, hk1⟩
    rw [hall (Fin.castLE hk ⟨0, hk1⟩)] at h0
    simp at h0

/-- On the alive event, the time-`t` phase of each path is the wrapped solution at time `t`. -/
theorem cemPhase_pathMap (I : Interaction) {N : ℕ} {T t : ℝ≥0} (ht : t ≤ T) (z : Config N)
    (w : Fin N → C(ℝ≥0, Pos)) (h : (T : ℝ≥0∞) < lifetime I w z) (j : Fin N) :
    cemPhase I T t (pathMap I T z w j) = wrapZ I (solAt I w z t j) := by
  have hpt : Set.projIcc (0 : ℝ) (T : ℝ) T.2 (t : ℝ) = ⟨(t : ℝ), ⟨t.2, by exact_mod_cast ht⟩⟩ :=
    Set.projIcc_of_mem _ ⟨t.2, by exact_mod_cast ht⟩
  rw [solAt_eq_solOf I h ht]
  unfold pathMap
  rw [dif_pos h]
  simp only [cemPhase, Sum.elim_inl]
  rw [hpt]
  rfl

/-- The joint law of the initial configuration and the Wiener noises. -/
noncomputable abbrev fullLaw {N : ℕ} (μ : Measure (Config N)) (W : Measure C(ℝ≥0, Pos)) :
    Measure (Config N × (Fin N → C(ℝ≥0, Pos))) :=
  μ.prod (Measure.pi fun _ : Fin N => W)

/-- The paths that survive up to time `s`. -/
abbrev survSet (I : Interaction) {N : ℕ} (s : ℝ≥0) :
    Set (Config N × (Fin N → C(ℝ≥0, Pos))) :=
  {p | (s : ℝ≥0∞) < lifetime I p.2 p.1}

/-- The time-`t` configuration of a path (wrapped), as in `survLaw`. -/
noncomputable abbrev gMap (I : Interaction) {N : ℕ} (t : ℝ≥0) (p : Config N × (Fin N → C(ℝ≥0, Pos))) :
    Config N :=
  wrapConfig I.geom (solAt I p.2 p.1 t)

/-- Upper bound on the mass of an event for the surviving law, using the dominance `survLaw ≤ ν`.
The dead mass `1 - P(T < lifetime)` is the only error. -/
theorem nu_real_bound (I : Interaction) {N : ℕ} (T t : ℝ≥0) (ht : t ≤ T)
    (μ : Measure (Config N)) [IsProbabilityMeasure μ] (W : Measure C(ℝ≥0, Pos))
    (hW : IsWienerMeasure W) (ν0 : Measure (Config N)) [IsProbabilityMeasure ν0]
    (hdom : survLaw I μ W t ≤ ν0) {Ω : Set (Config N)} (hΩ : MeasurableSet Ω) :
    ν0.real Ω ≤ (fullLaw μ W).real (gMap I t ⁻¹' Ω ∩ survSet I T)
      + (1 - (fullLaw μ W).real (survSet I T)) := by
  haveI : IsProbabilityMeasure W := hW.isProbabilityMeasure
  have hTt : survSet I (N := N) T ⊆ survSet I (N := N) t := fun p hp => lt_of_le_of_lt (ENNReal.coe_le_coe.mpr ht) hp
  have hLTn : NullMeasurableSet (survSet I T) (fullLaw μ W) :=
    survival_nullMeasurable I μ W hW T
  have hLtn : NullMeasurableSet (survSet I t) (fullLaw μ W) :=
    survival_nullMeasurable I μ W hW t
  have hgt : AEMeasurable (gMap I t) ((fullLaw μ W).restrict (survSet I t)) :=
    (wrapConfig_measurable I.geom).comp_aemeasurable (solAt_aemeasurable_surviving I μ W hW t)
  have hgT : AEMeasurable (gMap I t) ((fullLaw μ W).restrict (survSet I T)) :=
    hgt.mono_measure (Measure.restrict_mono hTt le_rfl)
  -- the alive part of the one-time law, as a measure on configurations
  set α : Measure (Config N) := ((fullLaw μ W).restrict (survSet I T)).map (gMap I t) with hα
  haveI : IsFiniteMeasure α := by rw [hα]; infer_instance
  have hαc : ∀ X : Set (Config N), MeasurableSet X →
      α X = (fullLaw μ W) (gMap I t ⁻¹' X ∩ survSet I T) := by
    intro X hX
    rw [hα, Measure.map_apply_of_aemeasurable hgT hX, Measure.restrict_apply₀' hLTn]
  have hsurv : ∀ X : Set (Config N), MeasurableSet X →
      survLaw I μ W t X = (fullLaw μ W) (gMap I t ⁻¹' X ∩ survSet I t) := by
    intro X hX
    unfold survLaw
    rw [Measure.map_apply_of_aemeasurable hgt hX, Measure.restrict_apply₀' hLtn]
  have hle : α Ωᶜ ≤ ν0 Ωᶜ := by
    calc α Ωᶜ = (fullLaw μ W) (gMap I t ⁻¹' Ωᶜ ∩ survSet I T) := hαc _ hΩ.compl
      _ ≤ (fullLaw μ W) (gMap I t ⁻¹' Ωᶜ ∩ survSet I t) :=
          measure_mono (Set.inter_subset_inter_right _ hTt)
      _ = survLaw I μ W t Ωᶜ := (hsurv _ hΩ.compl).symm
      _ ≤ ν0 Ωᶜ := Measure.le_iff'.1 hdom Ωᶜ
  have hαu : α univ = (fullLaw μ W) (survSet I T) := by
    rw [hαc univ MeasurableSet.univ, Set.preimage_univ, Set.univ_inter]
  have hsum : α Ω + α Ωᶜ = α univ := measure_add_measure_compl hΩ
  have hνsum : ν0 Ω + ν0 Ωᶜ = 1 := by
    rw [measure_add_measure_compl hΩ, measure_univ]
  have r1 : (α Ω).toReal + (α Ωᶜ).toReal = (α univ).toReal := by
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), hsum]
  have r2 : (ν0 Ω).toReal + (ν0 Ωᶜ).toReal = 1 := by
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), hνsum]
    simp
  have r3 : (α Ωᶜ).toReal ≤ (ν0 Ωᶜ).toReal := ENNReal.toReal_mono (measure_ne_top _ _) hle
  have r4 : (α Ω).toReal = (fullLaw μ W).real (gMap I t ⁻¹' Ω ∩ survSet I T) := by
    rw [hαc Ω hΩ, measureReal_def]
  have r5 : (α univ).toReal = (fullLaw μ W).real (survSet I T) := by
    rw [hαu, measureReal_def]
  simp only [measureReal_def] at r4 r5 ⊢
  linarith

/-- The core comparison: for any probability `Bm` on the one-particle path space whose
alive part is everything, the time-`t` marginal is controlled by the path marginal. -/
theorem contraction_core (I : Interaction) {N k : ℕ} (T t : ℝ≥0) (ht : t ≤ T)
    (hk1 : 0 < k) (hk : k ≤ N)
    (μ : Measure (Config N)) [IsProbabilityMeasure μ] (W : Measure C(ℝ≥0, Pos))
    (hW : IsWienerMeasure W) (ν0 : Measure (Config N)) [IsProbabilityMeasure ν0]
    (hdom : survLaw I μ W t ≤ ν0)
    (Bm : Measure (CemPath T)) [IsProbabilityMeasure Bm] (hBm : Bm (Set.range Sum.inl) = 1)
    (F : Measure Phase) [IsProbabilityMeasure F] (hF : Bm.map (cemPhase I T t) = F) :
    tvDist (firstMarginal hk ν0) (Measure.pi fun _ : Fin k => F)
      ≤ tvDist (firstMarginal hk (particleLaw I T μ W)) (Measure.pi fun _ : Fin k => Bm) := by
  haveI : IsProbabilityMeasure W := hW.isProbabilityMeasure
  haveI : IsProbabilityMeasure (particleLaw I T μ W) := particleLaw_isProbabilityMeasure I T μ W
  haveI : IsProbabilityMeasure (firstMarginal hk ν0) := firstMarginal_isProbabilityMeasure hk ν0
  haveI : IsProbabilityMeasure (firstMarginal hk (particleLaw I T μ W)) :=
    firstMarginal_isProbabilityMeasure hk _
  have hcfg : Measurable fun c : Config N => fun i : Fin k => c (Fin.castLE hk i) :=
    Measurable.of_eval fun i => measurable_pi_apply _
  have hpi : Measurable fun x : Fin N → CemPath T => fun i : Fin k => x (Fin.castLE hk i) :=
    Measurable.of_eval fun i => measurable_pi_apply _
  have hPhi : Measurable fun x : Fin k → CemPath T => fun i : Fin k => cemPhase I T t (x i) :=
    Measurable.of_eval fun i => (measurable_cemPhase I T t).comp (measurable_pi_apply i)
  -- Hahn decomposition of the pair (product limit, k-marginal of the time-t law)
  obtain ⟨S, hS⟩ := exists_isHahnDecomposition (Measure.pi fun _ : Fin k => F)
    (firstMarginal hk ν0)
  have hSm : MeasurableSet S := hS.measurableSet
  have htv : tvDist (Measure.pi fun _ : Fin k => F) (firstMarginal hk ν0)
      = 2 * ((firstMarginal hk ν0).real S - (Measure.pi fun _ : Fin k => F).real S) := by
    rw [hS.tvDist_eq, probReal_compl_eq_one_sub hSm, probReal_compl_eq_one_sub hSm]
    ring
  -- the event `A`: all alive, and the time-`t` phases lie in `S`
  set A : Set (Fin k → CemPath T) :=
    allLeftSet k T ∩ (fun x : Fin k → CemPath T => fun i : Fin k => cemPhase I T t (x i)) ⁻¹' S
    with hA
  have hAm : MeasurableSet A := (measurableSet_allLeftSet k T).inter (hPhi hSm)
  have hGm : MeasurableSet (A ∪ (allLeftSet k T)ᶜ) :=
    hAm.union (measurableSet_allLeftSet k T).compl
  have hlow := Endgame.two_mul_sub_le_tvDist (Measure.pi fun _ : Fin k => Bm)
    (firstMarginal hk (particleLaw I T μ W)) hGm
  rw [tvDist_comm (firstMarginal hk ν0), tvDist_comm (firstMarginal hk (particleLaw I T μ W))]
  rw [htv]
  refine le_trans ?_ hlow
  -- (a) the time-t side
  have hν' : (firstMarginal hk ν0).real S = ν0.real ((fun c : Config N => fun i : Fin k =>
      c (Fin.castLE hk i)) ⁻¹' S) := by
    unfold firstMarginal
    rw [measureReal_def, measureReal_def, Measure.map_apply hcfg hSm]
  have hA1 : (firstMarginal hk ν0).real S ≤
      (firstMarginal hk (particleLaw I T μ W)).real A
        + (1 - (fullLaw μ W).real (survSet I T)) := by
    rw [hν']
    have hPA : (firstMarginal hk (particleLaw I T μ W)).real A =
        (fullLaw μ W).real (gMap I t ⁻¹' ((fun c : Config N => fun i : Fin k =>
          c (Fin.castLE hk i)) ⁻¹' S) ∩ survSet I T) := by
      have hset : (fun p : Config N × (Fin N → C(ℝ≥0, Pos)) => pathMap I T p.1 p.2) ⁻¹'
          ((fun x : Fin N → CemPath T => fun i : Fin k => x (Fin.castLE hk i)) ⁻¹' A)
          = gMap I t ⁻¹' ((fun c : Config N => fun i : Fin k => c (Fin.castLE hk i)) ⁻¹' S)
            ∩ survSet I T := by
        ext p
        by_cases hp : (T : ℝ≥0∞) < lifetime I p.2 p.1
        · have hph : (fun i : Fin k => cemPhase I T t (pathMap I T p.1 p.2 (Fin.castLE hk i)))
              = (fun i : Fin k => wrapConfig I.geom (solAt I p.2 p.1 t) (Fin.castLE hk i)) := by
            funext i
            exact cemPhase_pathMap I ht p.1 p.2 hp _
          simp only [Set.mem_preimage, Set.mem_inter_iff, hA, Set.mem_setOf_eq, survSet, gMap,
            allLeftSet, hph]
          exact ⟨fun h => ⟨h.2, hp⟩ , fun h => ⟨(allLeft_iff I hk1 hk p.1 p.2).2 hp, h.1⟩⟩
        · simp only [Set.mem_preimage, Set.mem_inter_iff, hA, survSet, gMap, allLeftSet,
            Set.mem_setOf_eq]
          constructor
          · rintro ⟨hl, _⟩
            exact absurd ((allLeft_iff I hk1 hk p.1 p.2).1 hl) hp
          · rintro ⟨_, h⟩
            exact absurd h hp
      rw [measureReal_def, measureReal_def]
      unfold firstMarginal particleLaw
      rw [Measure.map_apply hpi hAm, Measure.map_apply_of_aemeasurable
        (pathMap_aemeasurable_of I T μ W hW) (hpi hAm), hset]
    rw [hPA]
    exact nu_real_bound I T t ht μ W hW ν0 hdom (hcfg hSm)
  -- (b) the limit side: the Hahn set controls `A`
  have hA2 : (Measure.pi fun _ : Fin k => Bm).real A ≤ (Measure.pi fun _ : Fin k => F).real S := by
    have hpiF : Measure.pi (fun _ : Fin k => F) =
        (Measure.pi fun _ : Fin k => Bm).map (fun x : Fin k → CemPath T =>
          fun i : Fin k => cemPhase I T t (x i)) := by
      have h := Measure.pi_map_pi (μ := fun _ : Fin k => Bm)
        (f := fun _ : Fin k => cemPhase I T t) (fun _ => (measurable_cemPhase I T t).aemeasurable)
      simp only [hF] at h
      exact h.symm
    rw [hpiF, measureReal_def, measureReal_def, Measure.map_apply hPhi hSm]
    exact measureReal_mono (Set.inter_subset_right)
  -- (c) the marginal of the all-alive event
  have hPE : (firstMarginal hk (particleLaw I T μ W)).real (allLeftSet k T) =
      (fullLaw μ W).real (survSet I T) := by
    have hset : (fun p : Config N × (Fin N → C(ℝ≥0, Pos)) => pathMap I T p.1 p.2) ⁻¹'
        ((fun x : Fin N → CemPath T => fun i : Fin k => x (Fin.castLE hk i)) ⁻¹'
          allLeftSet k T) = survSet I T := by
      ext p
      exact allLeft_iff I hk1 hk p.1 p.2
    rw [measureReal_def, measureReal_def]
    unfold firstMarginal particleLaw
    rw [Measure.map_apply hpi (measurableSet_allLeftSet k T), Measure.map_apply_of_aemeasurable
      (pathMap_aemeasurable_of I T μ W hW) (hpi (measurableSet_allLeftSet k T)), hset]
  -- (d) the limit product charges only the all-alive event
  have hBE : (Measure.pi fun _ : Fin k => Bm).real (allLeftSet k T)ᶜ = 0 := by
    have h1 : (Measure.pi fun _ : Fin k => Bm) (allLeftSet k T) = 1 := by
      rw [allLeftSet_eq_pi, Measure.pi_pi]
      simp [hBm]
    rw [probReal_compl_eq_one_sub (measurableSet_allLeftSet k T), measureReal_def, h1]
    simp
  -- (e) the two estimates for the set `A ∪ (all alive)ᶜ`
  have hG1 : (firstMarginal hk (particleLaw I T μ W)).real (A ∪ (allLeftSet k T)ᶜ) =
      (firstMarginal hk (particleLaw I T μ W)).real A
        + (1 - (fullLaw μ W).real (survSet I T)) := by
    have hd : Disjoint A (allLeftSet k T)ᶜ :=
      Set.disjoint_left.2 fun x hx hx' => hx' hx.1
    rw [measureReal_union hd (measurableSet_allLeftSet k T).compl,
      probReal_compl_eq_one_sub (measurableSet_allLeftSet k T), hPE]
  have hG2 : (Measure.pi fun _ : Fin k => Bm).real (A ∪ (allLeftSet k T)ᶜ) ≤
      (Measure.pi fun _ : Fin k => Bm).real A := by
    have := measureReal_union_le (μ := Measure.pi fun _ : Fin k => Bm) A (allLeftSet k T)ᶜ
    linarith
  linarith [hA1, hA2, hG1, hG2]

/-- The `k = 0` case: both marginals live on a one-point space. -/
theorem tvDist_eq_zero_of_subsingleton {X : Type*} [MeasurableSpace X] [Subsingleton X]
    (m₁ m₂ : Measure X) [IsProbabilityMeasure m₁] [IsProbabilityMeasure m₂] :
    tvDist m₁ m₂ = 0 := by
  have h : m₁ = m₂ := by
    ext s _
    rcases s.eq_empty_or_nonempty with hs | ⟨x, hx⟩
    · simp [hs]
    · have hu : s = univ := Set.eq_univ_of_forall fun y => by rwa [Subsingleton.elim y x]
      simp [hu]
  rw [h, tvDist_self]

/-- **`forward_contraction`** (E7, blueprint `Endgame.lean` section E7). Statement as in the
blueprint, with one added instance argument `[IsProbabilityMeasure (initialMeasure fIn)]`:
the one-particle limit law must be normalised for `tvDist` to be the total variation of
probability measures (see the STATEMENT_ISSUE report). -/
theorem forward_contraction (T : ℝ≥0) {N : ℕ} (μ : Measure (Config N))
    [IsProbabilityMeasure μ] (ν : ℝ → Measure (Config N))
    (hν : IsForwardSol I T μ ν) (W : Measure C(ℝ≥0, Pos)) (hW : IsWienerMeasure W)
    (fIn : Phase → ℝ) (f : ℝ → Measure Phase) [IsProbabilityMeasure (initialMeasure fIn)]
    (hmarg : ∀ t ∈ Icc (0 : ℝ) T, margAt I T fIn (canonicalField I f) W t = f t)
    (k : ℕ) (hk : k ≤ N) (t : ℝ≥0) (ht : t ≤ T)
    (hdom : survLaw I μ W t ≤ (ν t).restrict (collisionFree I.geom N)) :
    tvDist (firstMarginal hk (ν t)) (Measure.pi fun _ : Fin k => f t)
      ≤ tvDist (firstMarginal hk (particleLaw I T μ W))
        (Measure.pi fun _ : Fin k => onePathLawCem I T fIn (canonicalField I f) W) := by
  haveI : IsProbabilityMeasure W := hW.isProbabilityMeasure
  have htI : (t : ℝ) ∈ Icc (0 : ℝ) T := ⟨t.2, by exact_mod_cast ht⟩
  haveI : IsProbabilityMeasure (ν t) := hν.isProbabilityMeasure t htI
  haveI : IsProbabilityMeasure (onePathLaw I T fIn (canonicalField I f) W) :=
    onePathLaw_isProbabilityMeasure I T fIn _ W
  haveI : IsProbabilityMeasure (onePathLawCem I T fIn (canonicalField I f) W) := by
    unfold onePathLawCem
    infer_instance
  have hBm : onePathLawCem I T fIn (canonicalField I f) W (Set.range Sum.inl) = 1 := by
    unfold onePathLawCem
    rw [Measure.map_apply measurable_inl measurableSet_range_inl]
    have h : (Sum.inl : C(Set.Icc (0 : ℝ) (T : ℝ), Phase) → CemPath T) ⁻¹'
        Set.range Sum.inl = univ := by
      ext γ
      simp
    rw [h, measure_univ]
  have hwm : Measurable (fun z : Phase => (I.geom.wrap z.1, z.2)) := measurable_wrapZ I
  have hev : Measurable fun γ : C(Set.Icc (0 : ℝ) (T : ℝ), Phase) =>
      γ (Set.projIcc (0 : ℝ) (T : ℝ) T.2 (t : ℝ)) :=
    (continuous_eval_const _).measurable
  have hF : (onePathLawCem I T fIn (canonicalField I f) W).map (cemPhase I T t) = f t := by
    rw [← hmarg t htI]
    unfold onePathLawCem margAt
    rw [Measure.map_map (measurable_cemPhase I T t) measurable_inl,
      Measure.map_map hwm hev]
    congr 1
  haveI : IsProbabilityMeasure (f t) := by
    rw [← hF]
    infer_instance
  have hdom' : survLaw I μ W t ≤ ν t := hdom.trans Measure.restrict_le_self
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · haveI := firstMarginal_isProbabilityMeasure hk (ν t)
    have h0 : tvDist (firstMarginal hk (ν t)) (Measure.pi fun _ : Fin 0 => f t) = 0 :=
      tvDist_eq_zero_of_subsingleton _ _
    rw [h0]
    unfold tvDist
    exact ENNReal.toReal_nonneg
  · exact contraction_core I T t ht hk1 hk μ W hW (ν t) hdom' _ hBm (f t) hF

end VPFPChaos
