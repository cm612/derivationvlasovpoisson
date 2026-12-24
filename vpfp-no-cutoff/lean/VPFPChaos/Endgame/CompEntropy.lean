module

public import VPFPChaos.Endgame.CompExch

/-!
# Entropy of the time-`t` comparison positions (ENDGAME FILE 3, `comp_entropy_time`)

The proof truncates the drift at time `t`: `δ_t(u) = 1{u ≤ t} δ(u)`. Girsanov on the full
horizon `T` with drift `δ_t` gives the energy `driftEnergy … T δ_t = driftEnergy … t δ`.
The time-`t` positions do not see the drift after `t` (causality of the one-particle
equation), and the time-`t` marginal of `onePathLaw` is `margAt … t = f_t` (`hmarg`).
Data processing for the map `γ ↦ (wrap (γ(t)).1)_i` closes the estimate.
-/

@[expose] public section

namespace VPFPChaos.Endgame

open CoulombCutoff MeasureTheory ProbabilityTheory InformationTheory Filter Topology Set
open VPFPChaos VPFPChaos.Dynkin VPFPChaos.Hierarchy VPFPChaos.Stops VPFPChaos.Girsanov
open scoped NNReal ENNReal

variable {I : Interaction} {α Mα Λ : ℝ} {T : ℝ≥0} {c : StopConsts} {Cρ Cℓ : ℝ}

/-- Congruence of the noise in the one-particle equation on the interval `[a,b]`. -/
theorem oneEq_congr_noise {E : ℝ → Pos → Pos} {c a b : ℝ} {n n' : ℝ → Pos} {γ : ℝ → Phase}
    (h : OneEq E c n a b γ) (hn : ∀ s ∈ Icc a b, n s = n' s) : OneEq E c n' a b γ := by
  refine ⟨h.1, fun s hs => ?_⟩
  have ha : a ∈ Icc a b := ⟨le_rfl, hs.1.trans hs.2⟩
  obtain ⟨h1, h2⟩ := h.2 s hs
  exact ⟨h1, by rw [h2, hn s hs, hn a ha]⟩

/-- Two solutions of the same one-particle equation agree on `[0,t]` when the noises agree on
`[0,t]`: the value at time `s ∈ [0,t]` depends only on the noise on `[0,t]`. -/
theorem onePath_causal {E : ℝ → Pos → Pos} {ℓ : ℝ → ℝ} {T t : ℝ≥0}
    (hF : OneField (T : ℝ) E ℓ) (htT : t ≤ T) {x : Phase} {w w' : C(ℝ≥0, Pos)}
    (hw0 : w 0 = 0) (hw0' : w' 0 = 0) (hww : ∀ r : ℝ≥0, r ≤ t → w r = w' r)
    (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) (hst : s ∈ Icc (0 : ℝ) t) :
    onePath I T E x w ⟨s, hs⟩ = onePath I T E x w' ⟨s, hs⟩ := by
  obtain ⟨γ, hγ, -⟩ := onePath_exists_unique (I := I) hF hw0 x
  obtain ⟨γ', hγ', -⟩ := onePath_exists_unique (I := I) hF hw0' x
  obtain ⟨hγO, hγ0⟩ := (isOneParticleSol_iff (I := I) hF hw0 x γ).1 hγ
  obtain ⟨hγO', hγ0'⟩ := (isOneParticleSol_iff (I := I) hF hw0' x γ').1 hγ'
  have htR : (t : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.2 htT
  have ht0 : (0 : ℝ) ≤ (t : ℝ) := NNReal.coe_nonneg t
  have hFt : OneField (t : ℝ) E ℓ := oneField_mono hF htR ht0
  have hr := oneEq_restrict hF hγO (le_refl (0 : ℝ)) ht0 htR
  have hn : ∀ r ∈ Icc (0 : ℝ) (t : ℝ), noiseAt w r = noiseAt w' r := by
    intro r hr'
    unfold noiseAt
    exact hww _ (Real.toNNReal_le_iff_le_coe.2 hr'.2)
  have hr' := oneEq_congr_noise hr hn
  have hr'' := oneEq_restrict hF hγO' (le_refl (0 : ℝ)) ht0 htR
  have huniq := oneEq_global_unique hFt ht0 hr' hr'' (by rw [hγ0, hγ0'])
  rw [onePath_apply_eq hF hw0 hγO hγ0 ⟨s, hs⟩, onePath_apply_eq hF hw0' hγO' hγ0' ⟨s, hs⟩]
  exact huniq s hst

/-- Relabelling-free causality for the compensated path: `compPathsM` at time `s ≤ t` only
depends on the drift on `[0,t]`. -/
theorem compPathsM_trunc {N : ℕ} {U : Type*} [MeasurableSpace U] {E : ℝ → Pos → Pos}
    {ℓ : ℝ → ℝ} (I : Interaction) {T t : ℝ≥0} (hF : OneField (T : ℝ) E ℓ) (htT : t ≤ T)
    (z0 : U → Config N) {δ δ' : ℝ≥0 → Samp U N → Fin N → Pos} {Cδ Cδ' : ℝ}
    (hδ : Measurable fun q : ℝ≥0 × Samp U N => δ q.1 q.2) (hb : ∀ u p i, ‖δ u p i‖ ≤ Cδ)
    (hδ' : Measurable fun q : ℝ≥0 × Samp U N => δ' q.1 q.2) (hb' : ∀ u p i, ‖δ' u p i‖ ≤ Cδ')
    (hag : ∀ u : ℝ≥0, u ≤ t → ∀ (p : Samp U N) (i : Fin N), δ u p i = δ' u p i)
    (p : Samp U N) (i : Fin N) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) (hst : s ∈ Icc (0 : ℝ) t) :
    compPathsM I T E z0 δ p i ⟨s, hs⟩ = compPathsM I T E z0 δ' p i ⟨s, hs⟩ := by
  unfold compPathsM
  refine onePath_causal hF htT (shiftZero_zero _) (shiftZero_zero _) ?_ s hs hst
  intro r hr
  simp only [shiftZero, ContinuousMap.sub_apply, ContinuousMap.const_apply]
  have hint : (∫ u in (0 : ℝ)..(r : ℝ), δ u.toNNReal p i)
      = ∫ u in (0 : ℝ)..(r : ℝ), δ' u.toNNReal p i := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le (NNReal.coe_nonneg r)] at hu
    exact hag _ (Real.toNNReal_le_iff_le_coe.2 (hu.2.trans (NNReal.coe_le_coe.2 hr))) p i
  rw [driftPath_apply hδ hb p i r, driftPath_apply hδ hb p i 0,
    driftPath_apply hδ' hb' p i r, driftPath_apply hδ' hb' p i 0, hint]
  simp only [NNReal.coe_zero, intervalIntegral.integral_same, add_zero]

/-- The drift truncated at time `t`: `δ_t(u) = 1{u ≤ t} δ(u)`. -/
noncomputable def truncDrift (S : CompSetting I α Mα Λ T c Cρ Cℓ) (t : ℝ≥0) :
    ℝ≥0 → Sp S.N → Fin S.N → Pos :=
  fun u q j => if u ≤ t then S.delta u q j else 0

/-- The truncated drift is jointly measurable. -/
theorem truncDrift_meas (S : CompSetting I α Mα Λ T c Cρ Cℓ) (t : ℝ≥0) :
    Measurable (fun q : ℝ≥0 × Sp S.N => truncDrift S t q.1 q.2) := by
  refine measurable_pi_iff.mpr fun j => ?_
  have hset : MeasurableSet {q : ℝ≥0 × Sp S.N | q.1 ≤ t} :=
    measurableSet_le measurable_fst measurable_const
  have hj : Measurable fun q : ℝ≥0 × Sp S.N => S.delta q.1 q.2 j :=
    (measurable_pi_apply j).comp (delta_measurable S)
  exact Measurable.ite hset hj measurable_const

/-- The truncated drift is progressive. -/
theorem truncDrift_isProg (S : CompSetting I α Mα Λ T c Cρ Cℓ) (t : ℝ≥0) :
    IsProg (truncDrift S t) := by
  have hcomp : ∀ j : Fin S.N, IsProg (fun (u : ℝ≥0) (p : Sp S.N) => S.delta u p j) :=
    fun j s => (measurable_pi_apply j).comp (delta_isProg S s)
  exact isProg_pi_of (F := fun j u p => if u ≤ t then S.delta u p j else 0)
    (fun j => isProg_ite_le t (hcomp j))

/-- The truncated drift is bounded when `δ` is. -/
theorem truncDrift_bdd (S : CompSetting I α Mα Λ T c Cρ Cℓ) (t : ℝ≥0) {Cδ : ℝ}
    (hCδ : ∀ u p i, ‖S.delta u p i‖ ≤ Cδ) : ∀ u p i, ‖truncDrift S t u p i‖ ≤ max Cδ 0 := by
  intro u p i
  unfold truncDrift
  split_ifs with h
  · exact (hCδ u p i).trans (le_max_left _ _)
  · rw [norm_zero]
    exact le_max_right _ _

/-- The energy of the truncated drift over `[0,T]` is the energy of `δ` over `[0,t]`. -/
theorem driftEnergy_trunc (S : CompSetting I α Mα Λ T c Cρ Cℓ) {t : ℝ≥0} (ht : t ≤ T)
    {Cδ : ℝ} (hCδ : ∀ u p i, ‖S.delta u p i‖ ≤ Cδ) :
    driftEnergy (margin S.fIn S.N) S.W T (truncDrift S t)
      = driftEnergy (margin S.fIn S.N) S.W t S.delta := by
  unfold driftEnergy
  congr 1
  funext p
  have hmeas : Measurable (fun u : ℝ => ∑ i : Fin S.N, ‖truncDrift S t u.toNNReal p i‖ ^ 2) := by
    refine Finset.measurable_sum _ fun i _ => ?_
    exact ((((measurable_pi_apply i).comp ((truncDrift_meas S t).comp
      (measurable_real_toNNReal.prodMk measurable_const))).norm).pow_const 2)
  have hB : ∀ u : ℝ, ‖∑ i : Fin S.N, ‖truncDrift S t u.toNNReal p i‖ ^ 2‖
      ≤ (S.N : ℝ) * (max Cδ 0) ^ 2 := by
    intro u
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _)]
    calc ∑ i : Fin S.N, ‖truncDrift S t u.toNNReal p i‖ ^ 2
        ≤ ∑ _i : Fin S.N, (max Cδ 0) ^ 2 :=
          Finset.sum_le_sum fun i _ =>
            pow_le_pow_left₀ (norm_nonneg _) (truncDrift_bdd S t hCδ _ _ _) 2
      _ = (S.N : ℝ) * (max Cδ 0) ^ 2 := by simp
  have hi1 : IntervalIntegrable
      (fun u : ℝ => ∑ i : Fin S.N, ‖truncDrift S t u.toNNReal p i‖ ^ 2) volume 0 (t : ℝ) :=
    intervalIntegrable_of_bdd' hmeas (NNReal.coe_nonneg t) (fun u _ => hB u)
  have hi2 : IntervalIntegrable
      (fun u : ℝ => ∑ i : Fin S.N, ‖truncDrift S t u.toNNReal p i‖ ^ 2) volume (t : ℝ) (T : ℝ) :=
    intervalIntegrable_of_bdd' hmeas (NNReal.coe_le_coe.2 ht) (fun u _ => hB u)
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have h1 : ∫ u in (0 : ℝ)..(t : ℝ), ∑ i : Fin S.N, ‖truncDrift S t u.toNNReal p i‖ ^ 2
      = ∫ u in (0 : ℝ)..(t : ℝ), ∑ i : Fin S.N, ‖S.delta u.toNNReal p i‖ ^ 2 := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le (NNReal.coe_nonneg t)] at hu
    have hut : u.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hu.2
    simp only [truncDrift, if_pos hut]
  have hz : ∀ᵐ u ∂(volume : Measure ℝ), u ∈ Set.uIoc (t : ℝ) (T : ℝ) →
      (∑ i : Fin S.N, ‖truncDrift S t u.toNNReal p i‖ ^ 2) = 0 := by
    refine Filter.Eventually.of_forall fun u hu => ?_
    rw [uIoc_of_le (NNReal.coe_le_coe.2 ht)] at hu
    have hnot : ¬ (u.toNNReal ≤ t) := fun h => (not_le.2 hu.1) (Real.toNNReal_le_iff_le_coe.1 h)
    simp [truncDrift, hnot]
  have h2 : ∫ u in (t : ℝ)..(T : ℝ), ∑ i : Fin S.N, ‖truncDrift S t u.toNNReal p i‖ ^ 2 = 0 := by
    rw [intervalIntegral.integral_congr_ae hz]
    simp
  rw [h1, h2, add_zero]

/-- The time-`t` marginal of the one-particle law is `rho t`. -/
theorem rho_eq_map (S : CompSetting I α Mα Λ T c Cρ Cℓ) (t : ℝ≥0) (ht : t ≤ T) :
    (onePathLaw I T S.fIn (canonicalField I S.f) S.W).map
        (fun γ : C(Set.Icc (0 : ℝ) (T : ℝ), Phase) =>
          I.geom.wrap (γ ⟨(t : ℝ), ⟨t.2, by exact_mod_cast ht⟩⟩).1)
      = S.rho t := by
  have hm := S.hmarg (t : ℝ) ⟨t.2, by exact_mod_cast ht⟩
  unfold CompSetting.rho
  rw [← hm]
  unfold margAt marginalX
  have hev : Measurable (fun γ : C(Set.Icc (0 : ℝ) (T : ℝ), Phase) =>
      γ (Set.projIcc (0 : ℝ) (T : ℝ) T.2 (t : ℝ))) :=
    (continuous_eval_const _).measurable
  have hpair : Measurable (fun z : Phase => (I.geom.wrap z.1, z.2)) :=
    ((measurable_wrap I.geom).comp measurable_fst).prodMk measurable_snd
  rw [Measure.map_map measurable_fst hpair, Measure.map_map (measurable_fst.comp hpair) hev]
  congr 1
  funext γ
  have hp : Set.projIcc (0 : ℝ) (T : ℝ) T.2 (t : ℝ) = ⟨(t : ℝ), ⟨t.2, by exact_mod_cast ht⟩⟩ :=
    Set.projIcc_of_mem _ _
  simp only [Function.comp_apply, hp]

/-- **Entropy of the time-`t` positions** (proof of `comp_entropy_time`). -/
theorem comp_entropy_time_thm (S : CompSetting I α Mα Λ T c Cρ Cℓ) (t : ℝ≥0) (ht : t ≤ T) :
    klDiv (S.P.map (fun p => fun i => I.geom.wrap (S.compMap ⟨(t : ℝ), ⟨t.2, by exact_mod_cast ht⟩⟩ p i).1))
        (Measure.pi fun _ : Fin S.N => S.rho t)
      ≤ ENNReal.ofReal (S.calA t / (4 * I.σ)) := by
  have := S.instProb
  have : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  have : IsProbabilityMeasure (margin S.fIn S.N) := by unfold margin; infer_instance
  have hW := S.hW.isProbabilityMeasure
  haveI : IsProbabilityMeasure S.P := by
    unfold CompSetting.P PP
    infer_instance
  haveI : IsFiniteMeasure (onePathLaw I T S.fIn (canonicalField I S.f) S.W) := by
    unfold onePathLaw
    infer_instance
  obtain ⟨Cδ, hCδ⟩ := delta_bounded S
  have hσ : 0 < I.σ := I.σ_pos
  have hσ' : I.σ ≠ 0 := hσ.ne'
  have hT0 : (T : ℝ≥0) ≠ 0 := S.hT.ne'
  have hz0law : (margin S.fIn S.N).map (fun u : Config S.N × ℝ => u.1)
      = Measure.pi fun _ : Fin S.N => initialMeasure S.fIn := by
    unfold margin
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hMb := truncDrift_bdd S t hCδ
  have hPw : ∀ᵐ p ∂S.P, ∀ i : Fin S.N, p.2 i 0 = 0 := by
    have h1 : ∀ᵐ x ∂(Measure.pi fun _ : Fin S.N => S.W), ∀ i : Fin S.N, x i 0 = 0 :=
      ae_all_iff.mpr fun i =>
        ((Measure.quasiMeasurePreserving_eval (fun _ : Fin S.N => S.W) i).ae (wiener_ae_zero S.hW))
    exact (Measure.quasiMeasurePreserving_snd
      (μ := margin S.fIn S.N) (ν := Measure.pi fun _ : Fin S.N => S.W)).ae h1
  -- the truncated compensated path, measurable
  have hΨm : Measurable (compPathsM I T (canonicalField I S.f) (fun u : Config S.N × ℝ => u.1)
      (truncDrift S t)) :=
    measurable_compPathsM I S.hF (fun u : Config S.N × ℝ => u.1) measurable_fst
      (δ := truncDrift S t) (truncDrift_meas S t) hMb
  -- evaluation at time `t` and wrapping
  have hGm : Measurable (fun γ : Fin S.N → C(Set.Icc (0 : ℝ) (T : ℝ), Phase) => fun i =>
      I.geom.wrap (γ i ⟨(t : ℝ), ⟨t.2, by exact_mod_cast ht⟩⟩).1) := by
    refine measurable_pi_iff.mpr fun i => ?_
    exact (measurable_wrap I.geom).comp (measurable_fst.comp
      ((continuous_eval_const _).measurable.comp (measurable_pi_apply i)))
  -- the comparison paths agree a.e. with the compensated paths of the truncated drift
  have hag : ∀ u : ℝ≥0, u ≤ t → ∀ (p : Sp S.N) (i : Fin S.N),
      S.delta u p i = truncDrift S t u p i := fun u hu p i => by
    unfold truncDrift
    rw [if_pos hu]
  have hΓ : (fun p : Sp S.N => fun i =>
      I.geom.wrap (S.compMap ⟨(t : ℝ), ⟨t.2, by exact_mod_cast ht⟩⟩ p i).1)
      =ᵐ[S.P] (fun p : Sp S.N =>
        (fun γ : Fin S.N → C(Set.Icc (0 : ℝ) (T : ℝ), Phase) => fun i =>
          I.geom.wrap (γ i ⟨(t : ℝ), ⟨t.2, by exact_mod_cast ht⟩⟩).1)
          (compPathsM I T (canonicalField I S.f) (fun u : Config S.N × ℝ => u.1)
            (truncDrift S t) p)) := by
    filter_upwards [hPw] with p hp
    funext i
    unfold CompSetting.compMap
    rw [congrFun (compPaths_eq_compPathsM I T (canonicalField I S.f)
      (fun u : Config S.N × ℝ => u.1) S.delta p hp) i]
    show I.geom.wrap ((compPathsM I T (canonicalField I S.f) (fun u : Config S.N × ℝ => u.1)
        S.delta p i) ⟨(t : ℝ), ⟨t.2, by exact_mod_cast ht⟩⟩).1
      = I.geom.wrap ((compPathsM I T (canonicalField I S.f) (fun u : Config S.N × ℝ => u.1)
        (truncDrift S t) p i) ⟨(t : ℝ), ⟨t.2, by exact_mod_cast ht⟩⟩).1
    rw [compPathsM_trunc I S.hF ht (fun u : Config S.N × ℝ => u.1) (delta_measurable S) hCδ
      (truncDrift_meas S t) hMb hag p i (t : ℝ)
      ⟨t.2, by exact_mod_cast ht⟩ ⟨t.2, le_rfl⟩]
  have hae_t : (compPathsM I T (canonicalField I S.f) (fun u : Config S.N × ℝ => u.1)
      (truncDrift S t)) =ᵐ[S.P] (compPaths I T (canonicalField I S.f)
      (fun u : Config S.N × ℝ => u.1) (truncDrift S t)) := by
    filter_upwards [hPw] with p hp
    exact (compPaths_eq_compPathsM I T (canonicalField I S.f) (fun u : Config S.N × ℝ => u.1)
      (truncDrift S t) p hp).symm
  have hμ : Measure.pi (fun _ : Fin S.N => S.rho t)
      = (Measure.pi fun _ : Fin S.N => onePathLaw I T S.fIn (canonicalField I S.f) S.W).map
        (fun γ : Fin S.N → C(Set.Icc (0 : ℝ) (T : ℝ), Phase) => fun i =>
          I.geom.wrap (γ i ⟨(t : ℝ), ⟨t.2, by exact_mod_cast ht⟩⟩).1) := by
    have hh : Measurable (fun γ : C(Set.Icc (0 : ℝ) (T : ℝ), Phase) =>
        I.geom.wrap (γ ⟨(t : ℝ), ⟨t.2, by exact_mod_cast ht⟩⟩).1) :=
      (measurable_wrap I.geom).comp (measurable_fst.comp (continuous_eval_const _).measurable)
    haveI : IsFiniteMeasure (onePathLaw I T S.fIn (canonicalField I S.f) S.W) := by
      unfold onePathLaw
      infer_instance
    have hpi : (Measure.pi fun _ : Fin S.N => onePathLaw I T S.fIn (canonicalField I S.f) S.W).map
        (fun γ : Fin S.N → C(Set.Icc (0 : ℝ) (T : ℝ), Phase) => fun i =>
          I.geom.wrap (γ i ⟨(t : ℝ), ⟨t.2, by exact_mod_cast ht⟩⟩).1)
        = Measure.pi fun _ : Fin S.N => (onePathLaw I T S.fIn (canonicalField I S.f) S.W).map
          (fun γ : C(Set.Icc (0 : ℝ) (T : ℝ), Phase) =>
            I.geom.wrap (γ ⟨(t : ℝ), ⟨t.2, by exact_mod_cast ht⟩⟩).1) :=
      Measure.pi_map_pi (fun _ => hh.aemeasurable)
    rw [hpi, rho_eq_map S t ht]
  have hGirs := girsanov_klDiv S.hW I (fIn := S.fIn) hT0 S.hF (fun u : Config S.N × ℝ => u.1)
    measurable_fst hz0law (truncDrift S t) (truncDrift_isProg S t) (truncDrift_meas S t) hMb
    (N := S.N) (ν := margin S.fIn S.N)
  have hcomp : S.P.map (fun p : Sp S.N =>
        (fun γ : Fin S.N → C(Set.Icc (0 : ℝ) (T : ℝ), Phase) => fun i =>
          I.geom.wrap (γ i ⟨(t : ℝ), ⟨t.2, by exact_mod_cast ht⟩⟩).1)
          (compPathsM I T (canonicalField I S.f) (fun u : Config S.N × ℝ => u.1)
            (truncDrift S t) p))
      = (S.P.map (compPathsM I T (canonicalField I S.f) (fun u : Config S.N × ℝ => u.1)
          (truncDrift S t))).map
        (fun γ : Fin S.N → C(Set.Icc (0 : ℝ) (T : ℝ), Phase) => fun i =>
          I.geom.wrap (γ i ⟨(t : ℝ), ⟨t.2, by exact_mod_cast ht⟩⟩).1) :=
    (Measure.map_map hGm hΨm).symm
  rw [hμ, Measure.map_congr hΓ, hcomp]
  refine le_trans (InformationTheory.klDiv_map_le _ _ hGm) ?_
  rw [Measure.map_congr hae_t]
  refine le_trans hGirs ?_
  apply le_of_eq
  congr 1
  rw [driftEnergy_trunc S ht hCδ]
  unfold CompSetting.calA
  field_simp
  ring

end VPFPChaos.Endgame
