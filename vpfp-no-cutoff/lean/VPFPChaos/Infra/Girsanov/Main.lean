module

public import VPFPChaos.Infra.Girsanov.Limit

/-!
# Girsanov bound for the comparison paths: the main theorem

Blueprint `harness/blueprint/GIRSANOV.md`, group G9 (and, to be added, G10 and G11).

* G9 (`girsanov_klDiv`): the law of the comparison paths `compPaths` under `Pr ν W` has relative
  entropy with respect to the product of the one-particle laws at most `driftEnergy / 2`. It is the
  pair lower semicontinuity lemma applied to the mesh paths (`Xmesh`) and their reference
  (`Xref`), with the reference energies `meshEnergy` converging to `driftEnergy / 2`.

Main declarations: `girsanov_klDiv`.
-/

@[expose] public section

namespace VPFPChaos.Girsanov

open CoulombCutoff MeasureTheory ProbabilityTheory Filter Topology Set VPFPChaos.Dynkin
open InformationTheory
open scoped NNReal ENNReal

section main

variable {U : Type*} [MeasurableSpace U] {N : ℕ} {ν : Measure U} [IsProbabilityMeasure ν]
  {W : Measure C(ℝ≥0, Pos)}

/-- The interpolated mesh paths of the shifted noise increments, as a function of the sample. -/
noncomputable def Xmesh (I : Interaction) (T : ℝ≥0) (E : ℝ → Pos → Pos) (z0 : U → Config N)
    (δ : ℝ≥0 → Samp U N → Fin N → Pos) (n : ℕ) (p : Samp U N) :
    Fin N → C(Set.Icc (0 : ℝ) (T : ℝ), Phase) :=
  meshPaths I T E n z0 (meshVec T n (avgDrift δ T n) p)

/-- The reference paths: the driftless mesh paths on the reference space `Config N × (Fin N → C)`. -/
noncomputable def Xref (I : Interaction) (T : ℝ≥0) (E : ℝ → Pos → Pos) (n : ℕ)
    (p : Samp (Config N) N) : Fin N → C(Set.Icc (0 : ℝ) (T : ℝ), Phase) :=
  meshPaths I T E n id (meshVec T n (fun _ _ _ => (0 : Pos)) p)

/-- The mesh energy `(1/2) E ∑_m h ∑_i |δ̄_m^i|²` of the window averages of the drift. -/
noncomputable def meshEnergy (ν : Measure U) (W : Measure C(ℝ≥0, Pos)) (T : ℝ≥0)
    (δ : ℝ≥0 → Samp U N → Fin N → Pos) (n : ℕ) : ℝ :=
  (1 / 2 : ℝ) * ∫ p, ∑ m ∈ Finset.range n, ((T / n : ℝ≥0) : ℝ)
    * ∑ i, ‖avgDrift δ T n m p i‖ ^ 2 ∂(Pr (N := N) ν W)

theorem measurable_Xmesh (I : Interaction) {T : ℝ≥0} {E : ℝ → Pos → Pos} {ℓ : ℝ → ℝ}
    (hF : OneField (T : ℝ) E ℓ) (z0 : U → Config N) (hz0 : Measurable z0)
    {δ : ℝ≥0 → Samp U N → Fin N → Pos} (hδP : IsProg δ) (n : ℕ) :
    Measurable (Xmesh I T E z0 δ n) :=
  (measurable_meshPaths I hF n z0 hz0).comp
    (measurable_meshVec T n _ fun m => (measurable_avgDrift hδP T n m).mono (filt_le _) le_rfl)

theorem measurable_Xref (I : Interaction) {T : ℝ≥0} {E : ℝ → Pos → Pos} {ℓ : ℝ → ℝ}
    (hF : OneField (T : ℝ) E ℓ) (n : ℕ) : Measurable (Xref (N := N) I T E n) :=
  (measurable_meshPaths I hF n id measurable_id).comp
    (measurable_meshVec T n _ fun _ => measurable_const)

/-- The mesh energy converges to `driftEnergy / 2` (G8c). -/
theorem meshEnergy_tendsto (hW : IsWienerMeasure W) {T : ℝ≥0} (hT : T ≠ 0)
    {δ : ℝ≥0 → Samp U N → Fin N → Pos} (hδP : IsProg δ)
    (hδ : Measurable fun q : ℝ≥0 × Samp U N => δ q.1 q.2) {Cδ : ℝ}
    (hb : ∀ u p i, ‖δ u p i‖ ≤ Cδ) :
    Tendsto (fun n => meshEnergy ν W T δ n) atTop (𝓝 (driftEnergy ν W T δ / 2)) := by
  have h := (tendsto_energy (ν := ν) (N := N) hW hT hδP hδ hb).const_mul (1 / 2 : ℝ)
  rw [show driftEnergy ν W T δ / 2
      = (1 / 2 : ℝ) * ∫ p, (∫ u in (0 : ℝ)..(T : ℝ), ∑ i, ‖δ u.toNNReal p i‖ ^ 2)
          ∂(Pr (N := N) ν W) by
    unfold driftEnergy; ring]
  exact h

/-- The energy integral splits over the mesh steps. -/
theorem integral_energy_sum (hW : IsWienerMeasure W) {T : ℝ≥0}
    {δ : ℝ≥0 → Samp U N → Fin N → Pos} (hδP : IsProg δ) {Cδ : ℝ}
    (hb : ∀ u p i, ‖δ u p i‖ ≤ Cδ) {n : ℕ} (hn : 0 < n) :
    ∫ p, ∑ m ∈ Finset.range n, ((T / n : ℝ≥0) : ℝ) * ∑ i, ‖avgDrift δ T n m p i‖ ^ 2
        ∂(Pr (N := N) ν W)
      = ∑ m ∈ Finset.range n, ((T / n : ℝ≥0) : ℝ)
          * ∫ p, ∑ i, ‖avgDrift δ T n m p i‖ ^ 2 ∂(Pr (N := N) ν W) := by
  haveI := hW.isProbabilityMeasure
  have hbA : ∀ m p i, ‖avgDrift δ T n m p i‖ ≤ Cδ := fun m p i =>
    norm_winAvg_le (fun v => hb v.toNNReal p i) T hn m
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl fun m _ => integral_const_mul _ _
  · intro m _
    refine Integrable.const_mul (Integrable.of_bound ?_ (∑ i : Fin N, Cδ ^ 2)
      (Eventually.of_forall fun p => ?_)) _
    · have hA : Measurable (avgDrift δ T n m) :=
        (measurable_avgDrift hδP T n m).mono (filt_le _) le_rfl
      exact (Finset.measurable_sum _ fun i _ =>
        (((measurable_pi_apply i).comp hA).norm).pow_const 2).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _)]
      exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hbA m p i) 2

/-- The mesh paths satisfy the entropy bound of G7 with the reference law of `Xref`. -/
theorem klDiv_Xmesh_le (hW : IsWienerMeasure W) (I : Interaction) {fIn : Phase → ℝ}
    [IsProbabilityMeasure (initialMeasure fIn)] {T : ℝ≥0} (hT : T ≠ 0) {E : ℝ → Pos → Pos}
    {ℓ : ℝ → ℝ} (hF : OneField (T : ℝ) E ℓ) (z0 : U → Config N) (hz0 : Measurable z0)
    (hz0law : ν.map z0 = Measure.pi fun _ : Fin N => initialMeasure fIn)
    (δ : ℝ≥0 → Samp U N → Fin N → Pos) (hδP : IsProg δ)
    (hδ : Measurable fun q : ℝ≥0 × Samp U N => δ q.1 q.2) {Cδ : ℝ}
    (hb : ∀ u p i, ‖δ u p i‖ ≤ Cδ) {n : ℕ} (hn : 0 < n) :
    klDiv ((Pr (N := N) ν W).map (Xmesh I T E z0 δ n))
        ((Pr (N := N) (Measure.pi fun _ : Fin N => initialMeasure fIn) W).map (Xref I T E n))
      ≤ ENNReal.ofReal (meshEnergy ν W T δ n) := by
  haveI := hW.isProbabilityMeasure
  have hbA : ∀ m p i, ‖avgDrift δ T n m p i‖ ≤ Cδ := fun m p i =>
    norm_winAvg_le (fun v => hb v.toNNReal p i) T hn m
  have hG7 := klDiv_meshPaths_le (ν := ν) I hF hW hT z0 hz0 hn (avgDrift δ T n)
    (fun m => measurable_avgDrift hδP T n m) hbA
  have hRef : (Pr (N := N) (Measure.pi fun _ : Fin N => initialMeasure fIn) W).map (Xref I T E n)
      = (ν.prod (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin N => gaussPos (T / n))).map
          (meshPaths I T E n z0) := by
    unfold Xref
    rw [show (fun p : Samp (Config N) N => meshPaths I T E n id
          (meshVec T n (fun _ _ _ => (0 : Pos)) p))
        = (meshPaths I T E n id ∘ meshVec T n (fun _ _ _ => (0 : Pos))) from rfl,
      ← Measure.map_map (measurable_meshPaths I hF n id measurable_id)
        (measurable_meshVec T n _ fun _ => measurable_const),
      map_meshVec_zero hW hT hn, ← hz0law]
    exact map_prod_meshPaths I hF z0 hz0 n _
  rw [hRef]
  refine hG7.trans_eq (congrArg ENNReal.ofReal ?_)
  unfold meshEnergy
  rw [integral_energy_sum hW hδP hb hn, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ => by ring

/-- **G9. The main theorem.** The law of the comparison paths relative to the product of the
one-particle laws has entropy at most `driftEnergy / 2`.

Deviation from the blueprint: the hypothesis `hT : T ≠ 0` is added (as for `interp_mesh`); for
`T = 0` the paths are constant and the statement is trivial but is not covered by the argument. -/
theorem girsanov_klDiv (hW : IsWienerMeasure W) (I : Interaction) {fIn : Phase → ℝ}
    [IsProbabilityMeasure (initialMeasure fIn)] {T : ℝ≥0} (hT : T ≠ 0) {E : ℝ → Pos → Pos}
    {ℓ : ℝ → ℝ} (hF : OneField (T : ℝ) E ℓ) (z0 : U → Config N) (hz0 : Measurable z0)
    (hz0law : ν.map z0 = Measure.pi fun _ : Fin N => initialMeasure fIn)
    (δ : ℝ≥0 → Samp U N → Fin N → Pos) (hδP : IsProg δ)
    (hδ : Measurable fun q : ℝ≥0 × Samp U N => δ q.1 q.2) {Cδ : ℝ}
    (hb : ∀ u p i, ‖δ u p i‖ ≤ Cδ) :
    klDiv ((Pr (N := N) ν W).map (compPaths I T E z0 δ))
        (Measure.pi fun _ : Fin N => onePathLaw I T fIn E W)
      ≤ ENNReal.ofReal (driftEnergy ν W T δ / 2) := by
  haveI := hW.isProbabilityMeasure
  haveI : IsProbabilityMeasure (Pr (N := N) (Measure.pi fun _ : Fin N => initialMeasure fIn) W) :=
    inferInstance
  set δ0 : ℝ≥0 → Samp (Config N) N → Fin N → Pos := fun _ _ _ => (0 : Pos) with hδ0def
  have hδ0P : IsProg δ0 := fun _ => measurable_const
  have hδ0m : Measurable fun q : ℝ≥0 × Samp (Config N) N => δ0 q.1 q.2 := measurable_const
  have hb0 : ∀ (u : ℝ≥0) (p : Samp (Config N) N) (i : Fin N), ‖δ0 u p i‖ ≤ (0 : ℝ) :=
    fun u p i => by simp [δ0]
  have hav : ∀ n : ℕ, avgDrift δ0 T n = fun _ _ _ => (0 : Pos) := fun n => by
    funext m p j
    simp [avgDrift, winAvg, δ0]
  have hconv' : TendstoInMeasure (Pr (N := N) (Measure.pi fun _ : Fin N => initialMeasure fIn) W)
      (fun k => Xref I T E (k + 1)) atTop (compPathsM I T E id δ0) := by
    have h2 := tendstoInMeasure_meshPaths (U := Config N)
      (ν := Measure.pi fun _ : Fin N => initialMeasure fIn) I hF hW hT id measurable_id
      hδ0P hδ0m hb0
    have hfun : (fun n (p : Samp (Config N) N) =>
        meshPaths I T E n id (meshVec T n (avgDrift δ0 T n) p))
        = fun n p => Xref I T E n p := by
      funext n p
      simp only [Xref, hav]
    rw [hfun] at h2
    exact fun ε hε => (h2 ε hε).comp (tendsto_add_atTop_nat 1)
  have hconv : TendstoInMeasure (Pr (N := N) ν W) (fun k => Xmesh I T E z0 δ (k + 1)) atTop
      (compPathsM I T E z0 δ) :=
    fun ε hε => ((tendstoInMeasure_meshPaths I hF hW hT z0 hz0 hδP hδ hb) ε hε).comp
      (tendsto_add_atTop_nat 1)
  have hc : Tendsto (fun k => meshEnergy ν W T δ (k + 1)) atTop
      (𝓝 (driftEnergy ν W T δ / 2)) :=
    (meshEnergy_tendsto hW hT hδP hδ hb).comp (tendsto_add_atTop_nat 1)
  have hP := VPFPChaos.klDiv_law_le_of_tendstoInMeasure_pair
    (fun k => measurable_Xmesh I hF z0 hz0 hδP (k + 1))
    (measurable_compPathsM I hF z0 hz0 hδ hb)
    (fun k => measurable_Xref I hF (k + 1))
    (measurable_compPathsM I hF id measurable_id hδ0m hb0)
    hconv hconv' hc
    (fun k => klDiv_Xmesh_le hW I hT hF z0 hz0 hz0law δ hδP hδ hb (Nat.succ_pos k))
  rw [Measure.map_congr (compPaths_ae_eq hW I T E z0 hδ hb),
    ← map_compPathsM_zero I hF hW (fIn := fIn)]
  exact hP

end main

section identification

variable {U : Type*} [MeasurableSpace U] {N : ℕ}

/-- The drift of the comparison paths of the true particles: `(b - E(Z)) / √(2σ)` for `u ≤ T`
and `u < τ_j`, and `0` otherwise (blueprint G11). -/
noncomputable def indDrift (I : Interaction) (T : ℝ≥0) (E : ℝ → Pos → Pos)
    (τ : Fin N → Samp U N → ℝ≥0∞) (Z : ℝ≥0 → Samp U N → Config N)
    (b : ℝ≥0 → Samp U N → Fin N → Pos) (u : ℝ≥0) (q : Samp U N) (j : Fin N) : Pos :=
  by
    classical
    exact if u ≤ T ∧ (u : ℝ≥0∞) < τ j q then
      (Real.sqrt (2 * I.σ))⁻¹ • (b u q j - E u (Z u q j).1) else 0

/-- Restricting the field's regularity to a shorter horizon. -/
theorem oneField_mono {T t : ℝ} {E : ℝ → Pos → Pos} {ℓ : ℝ → ℝ} (hF : OneField T E ℓ)
    (ht : t ≤ T) (ht0 : 0 ≤ t) : OneField t E ℓ where
  cont := hF.cont.mono (prod_mono (Icc_subset_Icc le_rfl ht) subset_rfl)
  ℓint := hF.ℓint.mono_set (by
    rw [Set.uIcc_of_le ht0, Set.uIcc_of_le (ht0.trans ht)]
    exact Icc_subset_Icc le_rfl ht)
  ℓnn := fun s hs => hF.ℓnn s ⟨hs.1, hs.2.trans ht⟩
  lip := fun s hs => hF.lip s ⟨hs.1, hs.2.trans ht⟩

/-- For a drift whose coordinate integrates on every interval, the driftPath is the explicit
primitive. -/
theorem driftPath_formula {δ : ℝ≥0 → Samp U N → Fin N → Pos} (p : Samp U N) (i : Fin N)
    (hint : ∀ a b : ℝ, IntervalIntegrable (fun u : ℝ => δ u.toNNReal p i) volume a b)
    (s : ℝ≥0) :
    driftPath δ p i s = p.2 i s + ∫ u in (0 : ℝ)..(s : ℝ), δ u.toNNReal p i := by
  have hc : Continuous fun s : ℝ≥0 => p.2 i s + ∫ u in (0 : ℝ)..(s : ℝ), δ u.toNNReal p i :=
    (p.2 i).continuous.add
      ((intervalIntegral.continuous_primitive hint 0).comp NNReal.continuous_coe)
  unfold driftPath
  rw [dif_pos hc]
  rfl

/-- Uniform bound of the field along the true path on `[0, T]`. -/
theorem E_bound_fixed {T : ℝ≥0} {E : ℝ → Pos → Pos} {ℓ : ℝ → ℝ} (hF : OneField (T : ℝ) E ℓ)
    (Z : ℝ≥0 → Samp U N → Config N) (hZc : ∀ p, Continuous fun t => Z t p)
    (p : Samp U N) (i : Fin N) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℝ≥0, s ≤ T → ‖E (s : ℝ) (Z s p i).1‖ ≤ M := by
  set K : Set (ℝ × Pos) := (fun s : ℝ≥0 => ((s : ℝ), (Z s p i).1)) '' Icc (0 : ℝ≥0) T with hK
  have hKc : Continuous fun s : ℝ≥0 => ((s : ℝ), (Z s p i).1) :=
    NNReal.continuous_coe.prodMk (((continuous_apply i).comp (hZc p)).fst)
  have hKcomp : IsCompact K := isCompact_Icc.image hKc
  have hEK : ContinuousOn (fun q : ℝ × Pos => E q.1 q.2) K := by
    refine hF.cont.mono ?_
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨⟨NNReal.coe_nonneg s, NNReal.coe_le_coe.2 hs.2⟩, mem_univ _⟩
  obtain ⟨M, hM⟩ := hKcomp.exists_bound_of_continuousOn hEK
  refine ⟨max M 0, le_max_right _ _, fun s hs => ?_⟩
  exact (hM _ ⟨s, ⟨by positivity, hs⟩, rfl⟩).trans (le_max_left _ _)

/-- The indicator drift is measurable in the time variable for a fixed sample. -/
theorem measurable_indDrift_fixed (I : Interaction) {T : ℝ≥0} {E : ℝ → Pos → Pos}
    (τ : Fin N → Samp U N → ℝ≥0∞) (Z : ℝ≥0 → Samp U N → Config N)
    (b : ℝ≥0 → Samp U N → Fin N → Pos) (p : Samp U N) (i : Fin N)
    (hcont : ContinuousOn (fun s : ℝ≥0 => E (s : ℝ) (Z s p i).1) (Icc (0 : ℝ≥0) T))
    (hbp : Measurable fun s : ℝ≥0 => b s p i) :
    Measurable fun s : ℝ≥0 => indDrift I T E τ Z b s p i := by
  have hEc : Measurable ((Icc (0 : ℝ≥0) T).piecewise
      (fun s : ℝ≥0 => E (s : ℝ) (Z s p i).1) (fun _ => (0 : Pos))) :=
    ContinuousOn.measurable_piecewise hcont continuousOn_const measurableSet_Icc
  have hS : MeasurableSet {s : ℝ≥0 | s ≤ T ∧ (s : ℝ≥0∞) < τ i p} :=
    (measurableSet_le measurable_id measurable_const).inter
      (measurableSet_lt measurable_coe_nnreal_ennreal measurable_const)
  have hsub : Measurable fun s : ℝ≥0 => b s p i - (Icc (0 : ℝ≥0) T).piecewise
      (fun s : ℝ≥0 => E (s : ℝ) (Z s p i).1) (fun _ => (0 : Pos)) s := hbp.sub hEc
  have hm : Measurable fun s : ℝ≥0 => if s ≤ T ∧ (s : ℝ≥0∞) < τ i p then
      (Real.sqrt (2 * I.σ))⁻¹ • (b s p i - (Icc (0 : ℝ≥0) T).piecewise
        (fun s : ℝ≥0 => E (s : ℝ) (Z s p i).1) (fun _ => (0 : Pos)) s) else 0 :=
    Measurable.ite hS (Measurable.smul (f := fun _ => (Real.sqrt (2 * I.σ))⁻¹) measurable_const hsub) measurable_const
  have heq : (fun s : ℝ≥0 => indDrift I T E τ Z b s p i) = fun s : ℝ≥0 =>
      if s ≤ T ∧ (s : ℝ≥0∞) < τ i p then
        (Real.sqrt (2 * I.σ))⁻¹ • (b s p i - (Icc (0 : ℝ≥0) T).piecewise
          (fun s : ℝ≥0 => E (s : ℝ) (Z s p i).1) (fun _ => (0 : Pos)) s) else 0 := by
    funext s
    unfold indDrift
    by_cases h : s ≤ T ∧ (s : ℝ≥0∞) < τ i p
    · have hmem : s ∈ Icc (0 : ℝ≥0) T := ⟨by positivity, h.1⟩
      rw [if_pos h, if_pos h, Set.piecewise_eq_of_mem _ _ _ hmem]
    · simp only [if_neg h]
  rw [heq]
  exact hm

open Classical in
/-- **G11. Identification with the true particles.** On `[0, T ∧ τ_i]` the comparison path with
the drift `(b - E(Z))/√(2σ)` on `{u < τ_j}` coincides with the true particle `Z_i`. -/
theorem compPaths_eq_of_sol (I : Interaction) {T : ℝ≥0} {E : ℝ → Pos → Pos} {ℓ : ℝ → ℝ}
    (hF : OneField T E ℓ) (z0 : U → Config N) (τ : Fin N → Samp U N → ℝ≥0∞)
    (Z : ℝ≥0 → Samp U N → Config N) (b : ℝ≥0 → Samp U N → Fin N → Pos) {Cδ : ℝ}
    (hZc : ∀ p, Continuous fun t => Z t p) (hZ0 : ∀ p, Z 0 p = z0 p.1)
    (hbm : Measurable fun q : ℝ≥0 × Samp U N => b q.1 q.2) (hbb : ∀ u p i, ‖b u p i‖ ≤ Cδ)
    (p : Samp U N) (hw0 : ∀ i, p.2 i 0 = 0)
    (hpos : ∀ (i : Fin N) (t : ℝ≥0), (t : ℝ≥0∞) ≤ τ i p →
      (Z t p i).1 = (Z 0 p i).1 + ∫ u in (0 : ℝ)..(t : ℝ), (Z u.toNNReal p i).2)
    (hvel : ∀ (i : Fin N) (t : ℝ≥0), (t : ℝ≥0∞) ≤ τ i p →
      (Z t p i).2 = (Z 0 p i).2 + (∫ u in (0 : ℝ)..(t : ℝ), b u.toNNReal p i)
        + Real.sqrt (2 * I.σ) • p.2 i t)
    (i : Fin N) (t : Set.Icc (0 : ℝ) (T : ℝ)) (ht : ((t : ℝ).toNNReal : ℝ≥0∞) ≤ τ i p) :
    compPaths I T E z0
      (fun u q j => if u ≤ T ∧ (u : ℝ≥0∞) < τ j q then
        (Real.sqrt (2 * I.σ))⁻¹ • (b u q j - E u (Z u q j).1) else 0) p i t = Z t.1.toNNReal p i := by
  have hσ : 0 < I.σ := I.σ_pos
  have hc : 0 < Real.sqrt (2 * I.σ) := Real.sqrt_pos.2 (by linarith)
  change compPaths I T E z0 (indDrift I T E τ Z b) p i t = _
  change onePath I T E (z0 p.1 i) (driftPath (indDrift I T E τ Z b) p i) t = _
  have hcont : ContinuousOn (fun s : ℝ≥0 => E (s : ℝ) (Z s p i).1) (Icc (0 : ℝ≥0) T) := by
    have hKc : Continuous fun s : ℝ≥0 => ((s : ℝ), (Z s p i).1) :=
      NNReal.continuous_coe.prodMk (((continuous_apply i).comp (hZc p)).fst)
    refine hF.cont.comp hKc.continuousOn ?_
    intro s hs
    exact ⟨⟨NNReal.coe_nonneg s, NNReal.coe_le_coe.2 hs.2⟩, mem_univ _⟩
  have hbp : Measurable fun s : ℝ≥0 => b s p i :=
    (measurable_pi_apply i).comp (hbm.comp (measurable_id.prodMk measurable_const))
  obtain ⟨M, hM0, hM⟩ := E_bound_fixed hF Z hZc p i
  have hCδ0 : 0 ≤ Cδ := (norm_nonneg _).trans (hbb 0 p i)
  have hmeasI : Measurable fun s : ℝ≥0 => indDrift I T E τ Z b s p i :=
    measurable_indDrift_fixed I τ Z b p i hcont hbp
  have hbnd : ∀ s : ℝ≥0, ‖indDrift I T E τ Z b s p i‖ ≤ (Real.sqrt (2 * I.σ))⁻¹ * (Cδ + M) := by
    intro s
    unfold indDrift
    split_ifs with h
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hc)]
      exact mul_le_mul_of_nonneg_left
        ((norm_sub_le _ _).trans (add_le_add (hbb s p i) (hM s h.1))) (inv_nonneg.2 hc.le)
    · rw [norm_zero]
      exact mul_nonneg (inv_nonneg.2 hc.le) (add_nonneg hCδ0 hM0)
  have hint : ∀ a b' : ℝ, IntervalIntegrable (fun u : ℝ => indDrift I T E τ Z b u.toNNReal p i)
      volume a b' := fun a b' =>
    intervalIntegrable_of_bdd (hmeasI.comp measurable_real_toNNReal) (fun u => hbnd _) a b'
  set w : C(ℝ≥0, Pos) := driftPath (indDrift I T E τ Z b) p i with hw_def
  have hwf : ∀ s : ℝ≥0, w s = p.2 i s + ∫ u in (0 : ℝ)..(s : ℝ), indDrift I T E τ Z b u.toNNReal p i :=
    fun s => driftPath_formula p i hint s
  have hwz : w 0 = 0 := by
    rw [hwf 0, hw0 i]
    simp
  obtain ⟨γ', hγ'sol, -⟩ := onePath_exists_unique hF hwz (z0 p.1 i)
  have hγ'eq := (isOneParticleSol_iff hF hwz (z0 p.1 i) γ').1 hγ'sol
  rw [onePath_apply_eq hF hwz hγ'eq.1 hγ'eq.2 t]
  obtain ⟨H, hH0, hHT⟩ := t
  show γ' H = Z H.toNNReal p i
  have hFH : OneField H E ℓ := oneField_mono hF hHT hH0
  have hγc : Continuous fun s : ℝ => Z s.toNNReal p i :=
    (continuous_apply i).comp ((hZc p).comp continuous_real_toNNReal)
  have hEr : ContinuousOn (fun u : ℝ => E u (Z u.toNNReal p i).1) (Icc 0 (T : ℝ)) := by
    refine hF.cont.comp (continuous_id.prodMk
      (((continuous_apply i).comp ((hZc p).comp continuous_real_toNNReal)).fst)).continuousOn ?_
    intro u hu
    exact ⟨hu, mem_univ _⟩
  have hbR : Measurable fun u : ℝ => b u.toNNReal p i := hbp.comp measurable_real_toNNReal
  have hOneTrue : OneEq E (Real.sqrt (2 * I.σ)) (fun s => w s.toNNReal) 0 H
      (fun s => Z s.toNNReal p i) := by
    refine ⟨hγc.continuousOn, fun s hs => ?_⟩
    have hs0 : 0 ≤ s := hs.1
    have hsH : s ≤ H := hs.2
    have hsτ : ((s.toNNReal : ℝ≥0) : ℝ≥0∞) ≤ τ i p :=
      (ENNReal.coe_le_coe.2 (Real.toNNReal_le_toNNReal hsH)).trans ht
    have hcoe : ((s.toNNReal : ℝ≥0) : ℝ) = s := Real.coe_toNNReal s hs0
    have hIb : IntervalIntegrable (fun u : ℝ => b u.toNNReal p i) volume 0 s :=
      intervalIntegrable_of_bdd hbR (fun u => hbb _ p i) 0 s
    have hIE : IntervalIntegrable (fun u : ℝ => E u (Z u.toNNReal p i).1) volume 0 s :=
      ContinuousOn.intervalIntegrable (hEr.mono (by
        rw [Set.uIcc_of_le hs0]; exact Icc_subset_Icc le_rfl (hsH.trans hHT)))
    have hdrift : Real.sqrt (2 * I.σ) • (∫ u in (0 : ℝ)..s, indDrift I T E τ Z b u.toNNReal p i)
        = ∫ u in (0 : ℝ)..s, (b u.toNNReal p i - E u (Z u.toNNReal p i).1) := by
      rw [← intervalIntegral.integral_smul]
      apply intervalIntegral.integral_congr_ae
      filter_upwards [ae_ne_pt s] with u hu hIu
      rw [Set.uIoc_of_le hs0] at hIu
      have hu' : ((u.toNNReal : ℝ≥0) : ℝ) = u := Real.coe_toNNReal u hIu.1.le
      have hlt : u < s := lt_of_le_of_ne hIu.2 hu
      have hcond : u.toNNReal ≤ T ∧ ((u.toNNReal : ℝ≥0) : ℝ≥0∞) < τ i p := by
        refine ⟨Real.toNNReal_le_iff_le_coe.2 ((hlt.le.trans hsH).trans hHT), ?_⟩
        have hlt' : u.toNNReal < s.toNNReal := (Real.toNNReal_lt_toNNReal_iff (hIu.1.trans hlt)).2 hlt
        exact lt_of_lt_of_le (ENNReal.coe_lt_coe.2 hlt') hsτ
      unfold indDrift
      rw [if_pos hcond, smul_smul, mul_inv_cancel₀ hc.ne', one_smul, hu']
    have hsplit : ∫ u in (0 : ℝ)..s, (b u.toNNReal p i - E u (Z u.toNNReal p i).1)
        = (∫ u in (0 : ℝ)..s, b u.toNNReal p i) - ∫ u in (0 : ℝ)..s, E u (Z u.toNNReal p i).1 :=
      intervalIntegral.integral_sub hIb hIE
    have hwS := hwf s.toNNReal
    rw [hcoe] at hwS
    have hv := hvel i s.toNNReal hsτ
    rw [hcoe] at hv
    have hp := hpos i s.toNNReal hsτ
    rw [hcoe] at hp
    refine ⟨?_, ?_⟩
    · show (Z s.toNNReal p i).1 = (Z (0 : ℝ).toNNReal p i).1
        + ∫ u in (0 : ℝ)..s, (Z u.toNNReal p i).2
      rw [Real.toNNReal_zero]
      exact hp
    · show (Z s.toNNReal p i).2 = (Z (0 : ℝ).toNNReal p i).2
        + (∫ u in (0 : ℝ)..s, E u (Z u.toNNReal p i).1)
        + Real.sqrt (2 * I.σ) • (w s.toNNReal - w (0 : ℝ).toNNReal)
      rw [Real.toNNReal_zero, hwz, sub_zero, hwS, hv, smul_add, hdrift, hsplit]
      abel
  have hOneGam : OneEq E (Real.sqrt (2 * I.σ)) (fun s => w s.toNNReal) 0 H γ' := by
    obtain ⟨hc', hv'⟩ := hγ'eq.1
    exact ⟨hc'.mono (Icc_subset_Icc le_rfl hHT), fun s hs => hv' s ⟨hs.1, hs.2.trans hHT⟩⟩
  have hstart : (fun s : ℝ => Z s.toNNReal p i) 0 = γ' 0 := by
    show Z (0 : ℝ).toNNReal p i = γ' 0
    rw [Real.toNNReal_zero, hγ'eq.2, hZ0 p]
  have huniq := oneEq_global_unique hFH hH0 hOneTrue hOneGam hstart H ⟨hH0, le_rfl⟩
  exact huniq.symm

end identification

end VPFPChaos.Girsanov
