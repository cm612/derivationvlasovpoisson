module

public import RieszChaos.ProofsB.StrongProfile.Dilation.SPDilationSmooth
public import RieszChaos.ProofsB.StrongProfile.SFClassical

/-!
# Interval-length extension of the local strong-profile solution

The local classical solution of `SFClassical.lean` lives on `[0, spTau]`
with `spTau ≤ 1/4`.  The dilation `spDil α μ` converts it into a classical
solution on any prescribed strip `[0, T + 1]`, `T > 0`, with positivity,
mass one and Gaussian decay preserved.  The remaining inputs for
`StrongProfile` are isolated as the short-interval bounds
`UniformSchwartz`, `UniformBoundedLipschitzScore` and
`UniformLogDerivativeBounds`; the theorem `spDil_strongProfile` reduces
their long-interval versions to them without loss.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal InnerProductSpace

namespace RieszChaos.I1

open RieszChaos

/-- Integrability of the phase-space Gaussian `exp(-c |z|²)`. -/
lemma spPhaseGaussIntegrable {c : ℝ} (hc : 0 < c) :
    Integrable (fun z : Phase => Real.exp (-c * phaseNormSq z)) volume := by
  have hpos : Integrable (fun x : Pos => Real.exp (-c * ‖x‖ ^ 2)) volume :=
    spGaussIntegrable c hc
  have hprod : Integrable (fun z : Phase =>
      Real.exp (-c * ‖z.1‖ ^ 2) * Real.exp (-c * ‖z.2‖ ^ 2)) volume := by
    have h : Integrable (fun z : Phase =>
        Real.exp (-c * ‖z.1‖ ^ 2) * Real.exp (-c * ‖z.2‖ ^ 2)) (volume.prod volume) :=
      hpos.mul_prod hpos
    rwa [← Measure.volume_eq_prod Pos Pos] at h
  refine hprod.congr (Filter.Eventually.of_forall fun z => ?_)
  dsimp only
  rw [phaseNormSq_def, ← Real.exp_add]
  congr 1
  ring

/-- The short local solution with its positivity, mass-one and Gaussian
information packaged together (reusing the accepted local construction). -/
theorem sp_exists_classicalSolution_pos (α : ℝ) (hα : 1 < α) (hα2 : α < 2) :
    ∃ f : ℝ → Phase → ℝ,
      IsClassicalVlasovOnInterval α (spTau α hα hα2 - 1) f ∧
      (∀ t ∈ profileTimeInterval (spTau α hα hα2 - 1), ∀ z : Phase, 0 < f t z) ∧
      (∫ z : Phase, f 0 z = 1) ∧
      (∀ t ∈ profileTimeInterval (spTau α hα hα2 - 1), ∀ z : Phase,
        ‖f t z‖ ≤ ((Real.pi ^ (3 : ℝ))⁻¹ * Real.exp (1 / 4)) *
          Real.exp (-(1 / 8 : ℝ) * phaseNormSq z)) ∧
      UniformBoundedLipschitzField α (spTau α hα hα2 - 1) f := by
  obtain ⟨hM0, hL0, hτpos, hτ1, hMτ, -⟩ := spConsts_spec α hα hα2
  set τ := spTau α hα hα2 with hτ_def
  obtain ⟨E, hbound, hlip, hcont, hfixed, hEd, hDbound, hDEcont, hTransC1, hself⟩ :=
    sp_exists_fixedField_transportContDiff α hα hα2
  obtain ⟨D, hD0, hD⟩ := hDbound
  let f : ℝ → Phase → ℝ := spTransDens E
  -- the Vlasov equation for `spTransDens E` from the given-field transport
  have hK0 : 0 ≤ D := hD0
  obtain ⟨φ, hflow, hinv, hmp, hlipflow, -, -, hfcont, hf0, hfpos, hfint, hfmass0,
    heq⟩ :=
    sp_exists_field_transport (E := E) (K := D) hcont hEd hDEcont hD
      spDatum_contDiff_one spDatum_pos spDatum_integrable spDatum_integral
  have hφsp : CoulombCutoff.IsTimeDepFlow (spVF E) (spFlow E) :=
    spFlow_isFlow (spFlow_exists hL0 hcont hlip)
  have hφeq : φ = spFlow E :=
    CoulombCutoff.timedepFlow_unique (fun t => spVF_lipschitzWith hL0 hlip t) hflow hφsp
  have hfeq : (fun t z => spDatum (φ 0 t z)) = f := by
    funext t z
    change spDatum (φ 0 t z) = spDatum (spFlow E 0 t z)
    rw [hφeq]
  -- integrability of `f t`
  have hfint' : ∀ t : ℝ, Integrable (f t) := by
    intro t
    have h := hfint t
    rwa [hfeq] at h
  -- positivity
  have hfpos' : ∀ t z, 0 < f t z := by
    intro t z
    change 0 < spDatum (spFlow E 0 t z)
    exact spDatum_pos _
  -- mass one
  have hfmass : ∀ t : ℝ, (∫ z : Phase, f t z) = 1 := by
    intro t
    have h := hfmass0 t
    rwa [hfeq] at h
  -- equation for `f`
  have heq' : ∀ (t : ℝ) (z : Phase),
      fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (t, z) (1, spVF E t z) = 0 := by
    intro t z
    have h := heq t z
    have hfun : (fun p : ℝ × Phase => f p.1 p.2) =
        (fun p : ℝ × Phase => spDatum (φ 0 p.1 p.2)) := by
      funext p
      exact (congrFun (congrFun hfeq p.1) p.2).symm
    rw [hfun]
    exact h
  have hclass : IsClassicalVlasovOnInterval α (τ - 1) f := by
    have hT1 : profileTimeInterval (τ - 1) = Set.Icc 0 τ :=
      profileTimeInterval_sub_one τ
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact hTransC1.contDiffOn
    · intro t ht
      exact hfint' t
    · intro t ht x
      rw [hT1] at ht
      exact spTransDens_slice_integrable (E := E) (M := spM α hα hα2)
        (L := spL α hα hα2) (τ := τ) hL0 hcont hlip hbound hτ1 hMτ ht.1 ht.2 x
    · intro t ht x
      rw [hT1] at ht
      obtain ⟨Ck, hCk0, hKint, hKbd⟩ :=
        spKernelIntegralBound (α := α) (c := (1 / 8 : ℝ)) hα hα2 (by norm_num)
      have hρc : Continuous (fun y : Pos => spatialDensity f t y) :=
        sp_density_continuous_y (E := E) (M := spM α hα hα2) (L := spL α hα hα2)
          (τ := τ) hL0 hcont hlip hbound hτ1 hMτ ht.1 ht.2
      have hρb : ∀ y : Pos, ‖spatialDensity f t y‖ ≤
          spDensConst * Real.exp (-(1 / 8 : ℝ) * ‖y‖ ^ 2) :=
        fun y => sp_density_bound_y (E := E) (M := spM α hα hα2) (L := spL α hα hα2)
          (τ := τ) hL0 hcont hlip hbound hτ1 hMτ ht.1 ht.2 y
      have hmeas : AEStronglyMeasurable (fun y : Pos =>
          spatialDensity f t y • rieszKernel α (x - y)) volume := by
        have hk : Measurable (fun y : Pos => rieszKernel α (x - y)) :=
          (RieszChaos.ProofsB.measurable_rieszKernel α).comp
            (measurable_const.sub measurable_id)
        exact hρc.aestronglyMeasurable.smul hk.aestronglyMeasurable
      refine (hKint x).const_mul spDensConst |>.mono' hmeas ?_
      filter_upwards with y
      rw [norm_smul]
      calc ‖spatialDensity f t y‖ * ‖rieszKernel α (x - y)‖
          ≤ (spDensConst * Real.exp (-(1 / 8 : ℝ) * ‖y‖ ^ 2)) *
              ‖rieszKernel α (x - y)‖ :=
            mul_le_mul_of_nonneg_right (hρb y) (norm_nonneg _)
        _ = spDensConst * (‖rieszKernel α (x - y)‖ *
              Real.exp (-(1 / 8 : ℝ) * ‖y‖ ^ 2)) := by ring
    · intro t ht z
      rw [hT1] at ht
      have hUD : UniqueDiffWithinAt ℝ ((profileTimeInterval (τ - 1)) ×ˢ
          (Set.univ : Set Phase)) (t, z) := by
        rw [hT1]
        exact ((uniqueDiffOn_Icc (a := 0) (b := τ) hτpos).prod
          (uniqueDiffOn_univ (E := Phase))) (t, z) ⟨ht, Set.mem_univ z⟩
      have hfd : fderivWithin ℝ (fun p : ℝ × Phase => f p.1 p.2)
          ((profileTimeInterval (τ - 1)) ×ˢ (Set.univ : Set Phase)) (t, z) =
          fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (t, z) :=
        ((hTransC1.differentiable one_ne_zero (t, z)).hasFDerivAt.hasFDerivWithinAt).fderivWithin
          hUD
      rw [hfd]
      have h := heq' t z
      have hself' : E t (position z) = rieszField α f t (position z) := hself t ht (position z)
      simpa [spVF_apply, hself'] using h
  have hfbl : UniformBoundedLipschitzField α (τ - 1) f := by
    constructor
    · refine ⟨spM α hα hα2, hM0, fun t ht z => ?_⟩
      rw [profileTimeInterval_sub_one] at ht
      rw [← hself t ht (position z)]
      exact hbound t (position z)
    · refine ⟨spL α hα hα2, hL0, fun t ht z z' => ?_⟩
      rw [profileTimeInterval_sub_one] at ht
      rw [← hself t ht (position z), ← hself t ht (position z')]
      calc ‖E t (position z) - E t (position z')‖
          ≤ spL α hα hα2 * ‖position z - position z'‖ := hlip t (position z) (position z')
        _ ≤ spL α hα hα2 * phaseDist z z' := by
            gcongr
            simpa [position] using norm_fst_sub_le_phaseDist z z'
  refine ⟨f, hclass, ?_, ?_, ?_, hfbl⟩
  · intro t ht z
    exact hfpos' t z
  · have h0 : (0 : ℝ) ∈ profileTimeInterval (τ - 1) := by
      rw [profileTimeInterval_sub_one]
      exact ⟨le_rfl, hτpos.le⟩
    exact hfmass 0
  · intro t ht z
    rw [profileTimeInterval_sub_one] at ht
    exact spTransDens_point_bound (E := E) (M := spM α hα hα2) (L := spL α hα hα2)
      (τ := τ) hL0 hcont hlip hbound hτ1 hMτ ht.1 ht.2 z

/-- The dilation parameter chosen to map `[0, τ]` onto `[0, T + 1]`. -/
noncomputable def spDilMu (α τ T : ℝ) : ℝ :=
  (τ / (T + 1)) ^ (2 / (α + 1))

/-- **Conditional `StrongProfile` conversion.**  All the profile fields on the
strip `[0, T + 1]` follow from their short-interval counterparts on `[0, τ]`
once `τ / spDilT α μ = T + 1`. -/
theorem spDil_strongProfile {α μ τ T : ℝ} (hμ : 0 < μ) (hτ : 0 < τ) (hT : 0 < T)
    (hinterval : τ / spDilT α μ - 1 = T)
    {f : ℝ → Phase → ℝ}
    (hfclass : IsClassicalVlasovOnInterval α (τ - 1) f)
    (hfpos : ∀ t ∈ profileTimeInterval (τ - 1), ∀ z : Phase, 0 < f t z)
    (hfint : Integrable (f 0)) (hfmass : (∫ z : Phase, f 0 z) = 1)
    (hfschwartz : UniformSchwartz (τ - 1) f)
    (hfbl : UniformBoundedLipschitzField α (τ - 1) f)
    (hfscore : UniformBoundedLipschitzScore (τ - 1) f)
    (hflog : UniformLogDerivativeBounds (τ - 1) f) :
    StrongProfile α T (spDil α μ f) := by
  rw [← hinterval]
  have hT2 : profileTimeInterval (τ / spDilT α μ - 1) = Set.Icc 0 (τ / spDilT α μ) := by
    unfold profileTimeInterval
    congr 2
    ring
  have hT' : 0 < τ / spDilT α μ - 1 := by rw [hinterval]; exact hT
  have hclass := spDil_classical hμ hτ hfclass
  have hsch := spDil_uniformSchwartz (α := α) hμ hτ hfschwartz
  have hbl := spDil_field_boundedLipschitz hμ hτ hfclass hfbl
  have hscore := spDil_score_boundedLipschitz hμ hτ hfclass hfpos hfscore
  have hlog := spDil_uniformLogDerivativeBounds (α := α) hμ hτ hfschwartz.contDiff hfpos hflog
  refine ⟨⟨hT', ?_, hclass, hsch, hbl, hscore, ?_⟩, hlog⟩
  · intro t ht z
    rw [hT2] at ht
    unfold spDil
    exact mul_pos (spDilA_pos hμ)
      (hfpos (spDilT α μ * t) (htime_mem (α := α) (μ := μ) (τ := τ) (t := t) hμ ht)
        (μ • z.1, spDilV α μ • z.2))
  · exact spDil_mass hμ hfint hfmass

/-- **The interval-length gap closed.**  For every `1 < α < 2` and every
`T > 0`, the short local solution dilates to a nonzero positive classical
Riesz–Vlasov solution on the full strip `[0, T + 1]`, with mass one and
Gaussian decay.  (The witness is strictly positive, so no zero-density
witness is used.) -/
theorem sp_exists_classicalSolution_long (α : ℝ) (hα : 1 < α) (hα2 : α < 2)
    (T : ℝ) (hT : 0 < T) :
    ∃ g : ℝ → Phase → ℝ,
      IsClassicalVlasovOnInterval α T g ∧
      (∀ t ∈ profileTimeInterval T, ∀ z : Phase, 0 < g t z) ∧
      (∫ z : Phase, g 0 z = 1) ∧
      (∀ t ∈ profileTimeInterval T, ∀ z : Phase,
        ‖g t z‖ ≤
          (spDilA α (spDilMu α (spTau α hα hα2) T) *
              ((Real.pi ^ (3 : ℝ))⁻¹ * Real.exp (1 / 4))) *
            Real.exp (-((1 / 8 : ℝ) *
              min ((spDilMu α (spTau α hα hα2) T) ^ 2)
                (spDilV α (spDilMu α (spTau α hα hα2) T) ^ 2)) *
              phaseNormSq z)) ∧
      UniformBoundedLipschitzField α T g := by
  obtain ⟨hM0, hL0, hτpos, hτ1, hMτ, -⟩ := spConsts_spec α hα hα2
  set τ := spTau α hα hα2 with hτ_def
  set μ := spDilMu α τ T with hμ_def
  have hbase_pos : 0 < τ / (T + 1) := div_pos hτpos (by linarith)
  have hμpos : 0 < μ := Real.rpow_pos_of_pos hbase_pos _
  have hlam_eq : spDilT α μ = τ / (T + 1) := by
    unfold spDilT
    rw [show μ = (τ / (T + 1)) ^ (2 / (α + 1)) from rfl, ← Real.rpow_mul hbase_pos.le]
    have hexp : (2 / (α + 1)) * ((α + 1) / 2) = 1 := by
      field_simp
    rw [hexp, Real.rpow_one]
  have hT_eq : τ / spDilT α μ - 1 = T := by
    rw [hlam_eq]
    field_simp
    ring
  obtain ⟨f, hfclass, hfpos, hfmass, hfgauss, hfbl⟩ :=
    sp_exists_classicalSolution_pos α hα hα2
  have hT2 : profileTimeInterval (τ / spDilT α μ - 1) = Set.Icc 0 (τ / spDilT α μ) := by
    unfold profileTimeInterval
    congr 2
    ring
  have hfgauss' : ∀ t ∈ Set.Icc 0 τ, ∀ z : Phase,
      ‖f t z‖ ≤ ((Real.pi ^ (3 : ℝ))⁻¹ * Real.exp (1 / 4)) *
        Real.exp (-(1 / 8 : ℝ) * phaseNormSq z) := by
    intro t ht z
    exact hfgauss t (by rw [profileTimeInterval_sub_one]; exact ht) z
  have hfint0 : Integrable (f 0) :=
    hfclass.integrable 0 (by
      rw [profileTimeInterval_sub_one]
      exact ⟨le_rfl, hτpos.le⟩)
  refine ⟨spDil α μ f, ?_, ?_, ?_, ?_, ?_⟩
  · have hc := spDil_classical hμpos hτpos hfclass
    rwa [hT_eq] at hc
  · intro t ht z
    have htI : t ∈ Set.Icc 0 (τ / spDilT α μ) := by
      rw [profileTimeInterval] at ht
      exact ⟨ht.1, by linarith [ht.2, hT_eq]⟩
    unfold spDil
    exact mul_pos (spDilA_pos hμpos)
      (hfpos (spDilT α μ * t) (htime_mem (α := α) (μ := μ) (τ := τ) (t := t) hμpos htI)
        (μ • z.1, spDilV α μ • z.2))
  · exact spDil_mass hμpos hfint0 hfmass
  · intro t ht z
    have htI : t ∈ Set.Icc 0 (τ / spDilT α μ) := by
      rw [profileTimeInterval] at ht
      exact ⟨ht.1, by linarith [ht.2, hT_eq]⟩
    have hC0 : 0 ≤ (Real.pi ^ (3 : ℝ))⁻¹ * Real.exp (1 / 4) := by
      have hpi : 0 ≤ Real.pi ^ (3 : ℝ) := (Real.rpow_pos_of_pos Real.pi_pos 3).le
      positivity
    have hc0 : (0 : ℝ) ≤ 1 / 8 := by norm_num
    exact spDil_gaussian hμpos hC0 hc0 hfgauss' htI z
  · have hbl' := spDil_field_boundedLipschitz hμpos hτpos hfclass hfbl
    rwa [hT_eq] at hbl'

/-- **Existence-level reduction of `exists_strongProfile`.**  If the short
solution on `[0, spTau]` has `UniformSchwartz`,
`UniformBoundedLipschitzScore` and `UniformLogDerivativeBounds`, then it
dilates to a `StrongProfile` on `[0, T + 1]` for every `T > 0`.  Thus the
interval-length gap is removed and the only remaining analytic inputs are the
three short-interval bounds stated as hypotheses. -/
theorem sp_exists_strongProfile_of_shortInputs (α : ℝ) (hα : 1 < α) (hα2 : α < 2)
    (T : ℝ) (hT : 0 < T)
    {f : ℝ → Phase → ℝ}
    (hfclass : IsClassicalVlasovOnInterval α (spTau α hα hα2 - 1) f)
    (hfpos : ∀ t ∈ profileTimeInterval (spTau α hα hα2 - 1), ∀ z : Phase, 0 < f t z)
    (hfint : Integrable (f 0)) (hfmass : (∫ z : Phase, f 0 z) = 1)
    (hfschwartz : UniformSchwartz (spTau α hα hα2 - 1) f)
    (hfbl : UniformBoundedLipschitzField α (spTau α hα hα2 - 1) f)
    (hfscore : UniformBoundedLipschitzScore (spTau α hα hα2 - 1) f)
    (hflog : UniformLogDerivativeBounds (spTau α hα hα2 - 1) f) :
    ∃ g : ℝ → Phase → ℝ, StrongProfile α T g := by
  obtain ⟨hM0, hL0, hτpos, hτ1, hMτ, -⟩ := spConsts_spec α hα hα2
  set τ := spTau α hα hα2 with hτ_def
  set μ := spDilMu α τ T with hμ_def
  have hbase_pos : 0 < τ / (T + 1) := div_pos hτpos (by linarith)
  have hμpos : 0 < μ := Real.rpow_pos_of_pos hbase_pos _
  have hlam_eq : spDilT α μ = τ / (T + 1) := by
    unfold spDilT
    rw [show μ = (τ / (T + 1)) ^ (2 / (α + 1)) from rfl, ← Real.rpow_mul hbase_pos.le]
    have hexp : (2 / (α + 1)) * ((α + 1) / 2) = 1 := by
      field_simp
    rw [hexp, Real.rpow_one]
  have hT_eq : τ / spDilT α μ - 1 = T := by
    rw [hlam_eq]
    field_simp
    ring
  exact ⟨spDil α μ f,
    spDil_strongProfile hμpos hτpos hT hT_eq hfclass hfpos hfint hfmass hfschwartz hfbl
      hfscore hflog⟩

end RieszChaos.I1
