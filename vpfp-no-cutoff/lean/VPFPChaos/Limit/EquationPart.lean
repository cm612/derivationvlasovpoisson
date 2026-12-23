module

public import VPFPChaos.Limit.ProbIsB
public import VPFPChaos.Limit.Nonlinear
public import VPFPChaos.Limit.TransBound
public import VPFPChaos.Limit.LipBound
public import VPFPChaos.Limit.Marginals
public import VPFPChaos.Limit.Linear
public import VPFPChaos.Setting.MainStatement
public import VPFPChaos.Setting.NoiseExists

/-!
# The limiting equation (blueprint `Limit.lean`, section 8, `limit_equation_part`)

For initial data `fIn` with `IsInitialDensity`, we construct the nonlinear B-solution `h` with
field `fieldOf I h` (`nonlinear_exists`), show that every probability solution of the equation has
the density `h t` (`prob_solution_nonlinear`, via `prob_solution_is_B`), deduce uniqueness
(`prob_solution_unique`) and the regularity of the canonical field with one-particle well-posedness
(`prob_solution_regular`), and construct a probability solution by the one-particle flow
(`exists_prob_solution`).

Main declaration: `limit_equation_part`.
-/

@[expose] public section

namespace VPFPChaos

open CoulombCutoff MeasureTheory Filter Topology Set
open scoped NNReal ENNReal

/-- The period lattice is countable. -/
theorem countable_geom_periods (G : Geometry) : G.periods.Countable := by
  cases G with
  | whole => exact Set.countable_singleton _
  | torus =>
    have hsub : Geometry.lattice ⊆ Set.range
        (fun n : Fin 3 → ℤ => (WithLp.toLp 2 (fun i => (n i : ℝ)) : Pos)) := by
      intro y hy
      choose n hn using hy
      exact ⟨fun i => n i, by ext i; simp [hn i]⟩
    exact Set.Countable.mono hsub (Set.countable_range _)

/-- The wrapped point lies in the cell. -/
theorem wrap_mem_cell_geom (G : Geometry) (x : Pos) : G.wrap x ∈ G.cell := by
  cases G with
  | whole => exact Set.mem_univ _
  | torus => exact wrap_mem_cell_torus x

/-- A point whose first component lies in the cell lies in the domain. -/
theorem mem_domain_geom (G : Geometry) {x : Phase} (hx : x.1 ∈ G.cell) : x ∈ G.domain :=
  Set.mk_mem_prod hx (Set.mem_univ _)

/-- A periodic function vanishing a.e. on the domain vanishes a.e. on the whole phase space. -/
theorem ae_global_of_periodic (G : Geometry) {β : Type*} [Zero β] {Φ : Phase → β}
    (hΦ : ∀ y ∈ G.periods, ∀ z : Phase, Φ (z.1 + y, z.2) = Φ z)
    (h : ∀ᵐ z ∂(volume.restrict G.domain), Φ z = 0) :
    ∀ᵐ z ∂(volume : Measure Phase), Φ z = 0 := by
  have hD : MeasurableSet G.domain := measurableSet_domain_geom G
  have h2 : ∀ᵐ z ∂(volume : Measure Phase), z ∈ G.domain → Φ z = 0 :=
    (ae_restrict_iff' hD).mp h
  have hN : volume {z : Phase | z ∈ G.domain ∧ Φ z ≠ 0} = 0 := by
    have h3 : volume {a : Phase | ¬ (a ∈ G.domain → Φ a = 0)} = 0 := ae_iff.mp h2
    have hset : {z : Phase | z ∈ G.domain ∧ Φ z ≠ 0} = {a : Phase | ¬ (a ∈ G.domain → Φ a = 0)} := by
      ext a
      simp [not_imp]
    rw [hset]
    exact h3
  rw [ae_iff]
  have : Countable G.periods := (countable_geom_periods G).to_subtype
  have hcov : {z : Phase | ¬ Φ z = 0} ⊆ ⋃ y : G.periods,
      (fun w : Phase => w + ((-(y : Pos), (0 : Pos)) : Phase)) ⁻¹'
        {z : Phase | z ∈ G.domain ∧ Φ z ≠ 0} := by
    intro z hz
    have hz' : Φ z ≠ 0 := hz
    have hyp : z.1 - G.wrap z.1 ∈ G.periods := sub_wrap_mem_periods_gen G z.1
    have hper := hΦ (z.1 - G.wrap z.1) hyp (G.wrap z.1, z.2)
    have hpt : ((G.wrap z.1, z.2).1 + (z.1 - G.wrap z.1), (G.wrap z.1, z.2).2) = z :=
      Prod.ext (by simp) (by simp)
    rw [hpt] at hper
    refine Set.mem_iUnion.mpr ⟨⟨z.1 - G.wrap z.1, hyp⟩, ?_⟩
    show z + ((-(z.1 - G.wrap z.1), (0 : Pos)) : Phase) ∈ {z : Phase | z ∈ G.domain ∧ Φ z ≠ 0}
    have hsum : z + ((-(z.1 - G.wrap z.1), (0 : Pos)) : Phase) = (G.wrap z.1, z.2) :=
      Prod.ext (by simp only [Prod.fst_add]; abel) (by simp)
    rw [hsum]
    refine ⟨mem_domain_geom G (wrap_mem_cell_geom G z.1), ?_⟩
    rw [← hper]
    exact hz'
  exact measure_mono_null hcov (measure_iUnion_null fun y => by
    rw [measure_preimage_add_right]
    exact hN)

/-- Lebesgue measure on the phase space is invariant under negation. -/
theorem phase_isNegInvariant :
    (volume : Measure (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))).IsNegInvariant := by
  have hP : (volume : Measure (EuclideanSpace ℝ (Fin 3))).IsNegInvariant := inferInstance
  constructor
  rw [Measure.volume_eq_prod]
  have hfun : (fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) => -z) =
      Prod.map (fun x : EuclideanSpace ℝ (Fin 3) => -x) (fun x : EuclideanSpace ℝ (Fin 3) => -x) := by
    funext z; rfl
  have h1 : Measure.map (fun x : EuclideanSpace ℝ (Fin 3) => -x)
      (volume : Measure (EuclideanSpace ℝ (Fin 3))) = volume :=
    Measure.IsNegInvariant.neg_eq_self (μ := (volume : Measure (EuclideanSpace ℝ (Fin 3))))
  show Measure.map (fun z => -z) ((volume : Measure (EuclideanSpace ℝ (Fin 3))).prod volume) =
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).prod volume
  rw [hfun, ← Measure.map_prod_map _ _
    (measurable_neg : Measurable fun x : EuclideanSpace ℝ (Fin 3) => -x)
    (measurable_neg : Measurable fun x : EuclideanSpace ℝ (Fin 3) => -x), h1]

/-- The shear map `q ↦ shearPt τ q z` is quasi-measure-preserving. -/
theorem shearPt_qmp (τ : ℝ) (z : Phase) :
    QuasiMeasurePreserving (fun q : Pos × Pos => shearPt τ q z) volume volume := by
  have : (volume : Measure Phase).IsNegInvariant := phase_isNegInvariant
  have : (volume : Measure Phase).IsAddLeftInvariant := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hqmp : QuasiMeasurePreserving (fun q : Phase => z - q) volume volume :=
    (Measure.measurePreserving_sub_left (volume : Measure Phase) z).quasiMeasurePreserving
  have hsh : QuasiMeasurePreserving (fun w : Phase => (w.1 - τ • w.2, w.2)) volume volume :=
    (measurePreserving_shear_elem τ).quasiMeasurePreserving
  have heq : (fun q : Pos × Pos => shearPt τ q z) =
      (fun w : Phase => (w.1 - τ • w.2, w.2)) ∘ (fun q : Phase => z - q) := by
    funext q
    simp [shearPt]
  rw [heq]
  exact hsh.comp hqmp

/-- The Duhamel-type time integral only depends on the a.e. class of the integrand in `w`. -/
theorem SdivV_congr_ae (σ τ : ℝ) {F F' : Phase → Pos}
    (h : ∀ᵐ w ∂(volume : Measure Phase), F w = F' w) (z : Phase) :
    SdivV σ τ F z = SdivV σ τ F' z := by
  unfold SdivV shearOpD
  refine integral_congr_ae ?_
  have hq := (shearPt_qmp τ z).ae h
  filter_upwards [hq] with q hq'
  rw [hq']

/-- Replacing the integrand of the Duhamel time integral on a.e. `s` changes nothing. -/
theorem duhamel_int_congr (σ : ℝ) {F F' : ℝ → Phase → Pos} {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ᵐ s ∂(volume : Measure ℝ), s ∈ Ioc (0 : ℝ) t →
      ∀ᵐ w ∂(volume : Measure Phase), F s w = F' s w)
    (z : Phase) :
    ∫ s in (0 : ℝ)..t, SdivV σ (t - s) (F s) z = ∫ s in (0 : ℝ)..t, SdivV σ (t - s) (F' s) z := by
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [h] with s hs hsI
  rw [Set.uIoc_of_le ht] at hsI
  exact SdivV_congr_ae σ (t - s) (hs hsI) z

/-- Bounded-field estimate: the field of a B-solution is bounded on `[0,T]`. -/
theorem fieldOf_bdd (I : Interaction) {T Bd : ℝ} {h : ℝ → Phase → ℝ}
    (hh : BSolution I.geom T h Bd) :
    ∃ M : ℝ, ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos, ‖fieldOf I h t x‖ ≤ M := by
  obtain ⟨Cr, hCr0, hrho⟩ := rho_bounds I.geom
  obtain ⟨C, hC0, hK⟩ := kconv_bound I
  refine ⟨C * max (Cr * Bd) 0, fun t ht x => ?_⟩
  obtain ⟨hρm, hsum⟩ := rho_facts I hh hCr0 hrho ht
  have h1 : eLpNorm (rhoOf (h t)) 1 (volume.restrict I.geom.cell) < ⊤ :=
    lt_of_le_of_lt (le_trans le_self_add hsum) ENNReal.ofReal_lt_top
  have h256 : eLpNorm (rhoOf (h t)) 256 (volume.restrict I.geom.cell) < ⊤ :=
    lt_of_le_of_lt (le_trans le_add_self hsum) ENNReal.ofReal_lt_top
  have hk := (hK (rhoOf (h t)) hρm h1 h256 x).2
  have hle : (eLpNorm (rhoOf (h t)) 1 (volume.restrict I.geom.cell)
      + eLpNorm (rhoOf (h t)) 256 (volume.restrict I.geom.cell)).toReal ≤ max (Cr * Bd) 0 :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hsum).trans (le_of_eq ENNReal.toReal_ofReal')
  show ‖kconv I (rhoOf (h t)) x‖ ≤ C * max (Cr * Bd) 0
  exact hk.trans (mul_le_mul_of_nonneg_left hle hC0)

/-- Continuity and boundedness of the field of a B-solution with Duhamel identity. -/
theorem field_cont_bdd (I : Interaction) {T : ℝ} (hT : T ∈ Ioc (0 : ℝ) 1) {fIn : Phase → ℝ}
    {Bd : ℝ} {h : ℝ → Phase → ℝ} (hh : BSolution I.geom T h Bd) (hfm : Measurable fIn)
    (hper : ∀ y ∈ I.geom.periods, ∀ z : Phase, fIn (z.1 + y, z.2) = fIn z)
    (hfin : normB I.geom fIn < ⊤)
    (hdu : ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ z ∂(volume.restrict I.geom.domain),
      h t z = duhamel I.σ fIn (fieldOf I h) h t z) :
    ContinuousOn (fun p : ℝ × Pos => fieldOf I h p.1 p.2) (Icc (0 : ℝ) T ×ˢ univ) ∧
      ∃ M : ℝ, ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos, ‖fieldOf I h t x‖ ≤ M := by
  obtain ⟨M, hM⟩ := fieldOf_bdd I hh
  have hw : ∀ g : Phase → ℝ, Continuous g → (∃ C0 : ℝ, ∀ z, |g z| ≤ C0) →
      (∀ y ∈ I.geom.periods, ∀ z : Phase, g (z.1 + y, z.2) = g z) →
      ContinuousOn (fun t => ∫ z in I.geom.domain, h t z * g z) (Icc (0 : ℝ) T) := by
    intro g hg hC0 hgper
    obtain ⟨C0, hC0'⟩ := hC0
    exact duhamel_weak_continuous I.geom I.σ_pos hT (measurable_fieldOf_joint I hh.meas)
      (fun t y hy x => fieldOf_periodic I h t y hy x) hM hfm hper hfin hh hdu hg hC0' hgper
  exact field_continuous I hh hw

/-- The one-particle Lipschitz structure of the field of a B-solution. -/
theorem field_oneField (I : Interaction) {T : ℝ} (hT : T ∈ Ioc (0 : ℝ) 1) {fIn : Phase → ℝ}
    {Bd : ℝ} {h : ℝ → Phase → ℝ} (hh : BSolution I.geom T h Bd) (hfm : Measurable fIn)
    (hper : ∀ y ∈ I.geom.periods, ∀ z : Phase, fIn (z.1 + y, z.2) = fIn z)
    (hfin : normB I.geom fIn < ⊤)
    (hdu : ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ z ∂(volume.restrict I.geom.domain),
      h t z = duhamel I.σ fIn (fieldOf I h) h t z) :
    ∃ C : ℝ, 0 ≤ C ∧ OneField T (fieldOf I h) (fun t => C * t ^ (-(9 / (2 * 256) : ℝ))) := by
  obtain ⟨C0, hC0, htr⟩ := translation_bound I hT hh hdu hfm hper hfin
  obtain ⟨C, hC, hlip⟩ := lip_bound I hT hh C0 htr
  obtain ⟨hcont, -⟩ := field_cont_bdd I hT hh hfm hper hfin hdu
  refine ⟨C, hC, ?_, ?_, ?_, ?_⟩
  · exact hcont
  · exact (intervalIntegral.intervalIntegrable_rpow'
      (by norm_num : (-1 : ℝ) < -(9 / (2 * 256) : ℝ))).const_mul C
  · intro t ht
    exact mul_nonneg hC (Real.rpow_nonneg ht.1 _)
  · intro t ht x y
    exact hlip t ht x y

/-- Replacing the field of a one-particle structure on `[0,T]`. -/
theorem oneField_congr {T : ℝ} {E E' : ℝ → Pos → Pos} {ℓ : ℝ → ℝ} (hF : OneField T E ℓ)
    (hEq : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos, E' t x = E t x) : OneField T E' ℓ := by
  refine ⟨?_, hF.ℓint, hF.ℓnn, ?_⟩
  · exact hF.cont.congr fun p hp => hEq p.1 hp.1 p.2
  · intro t ht x y
    rw [hEq t (Ioc_subset_Icc_self ht) x, hEq t (Ioc_subset_Icc_self ht) y]
    exact hF.lip t ht x y

/-- The slice `h t` of a B-solution is measurable and integrable on the domain. -/
theorem slice_facts (G : Geometry) {T Bd : ℝ} {h : ℝ → Phase → ℝ} (hh : BSolution G T h Bd)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    Measurable (h t) ∧ Integrable (h t) (volume.restrict G.domain) := by
  have hm : Measurable (h t) := hh.meas.comp (measurable_const.prodMk measurable_id)
  exact ⟨hm, integrable_of_normB_lt G hm (lt_of_le_of_lt (hh.bound t ht) ENNReal.ofReal_lt_top)⟩

/-- Replacing the field by its canonical identification `h`-a.e. in the phase variable, for a
fixed time `s`, given the density representation of `f s`. -/
theorem field_replace_ae (I : Interaction) {T : ℝ} {Bd : ℝ} {h : ℝ → Phase → ℝ}
    (hh : BSolution I.geom T h Bd) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) T)
    {f : ℝ → Measure Phase} {E : ℝ → Pos → Pos}
    (hfs : f s = (volume.restrict I.geom.domain).withDensity (fun z => ENNReal.ofReal (h s z)))
    (hnn : ∀ᵐ z ∂(volume.restrict I.geom.domain), 0 ≤ h s z)
    (hid : ∀ᵐ x ∂(marginalX (f s)), E s x = ∫ y, I.K (x - y) ∂(marginalX (f s))) :
    ∀ᵐ w ∂(volume : Measure Phase),
      h s w • E s (I.geom.wrap w.1) = h s w • fieldOf I h s w.1 := by
  obtain ⟨hm, hint⟩ := slice_facts I.geom hh hs
  have hcan : ∀ x : Pos, canonicalField I f s x = fieldOf I h s x :=
    fun x => canonicalField_eq I h f s hfs hnn hm hint x
  have hx : ∀ᵐ x ∂(marginalX (f s)), E s x = fieldOf I h s x := by
    filter_upwards [hid] with x hx
    rw [hx]
    exact hcan x
  have hx0 : ∀ᵐ x ∂(Measure.map Prod.fst (f s)), E s x = fieldOf I h s x := hx
  have hx' : ∀ᵐ w ∂(f s), E s w.1 = fieldOf I h s w.1 :=
    ae_of_ae_map measurable_fst.aemeasurable hx0
  rw [hfs] at hx'
  have hw : ∀ᵐ w ∂(volume.restrict I.geom.domain),
      ENNReal.ofReal (h s w) ≠ 0 → E s w.1 = fieldOf I h s w.1 :=
    (ae_withDensity_iff (show Measurable (fun w => ENNReal.ofReal (h s w)) from
      ENNReal.measurable_ofReal.comp hm)).mp hx'
  have hD : MeasurableSet I.geom.domain := measurableSet_domain_geom I.geom
  have hP : ∀ᵐ w ∂(volume.restrict I.geom.domain),
      h s w • E s (I.geom.wrap w.1) - h s w • fieldOf I h s w.1 = 0 := by
    filter_upwards [hw, hnn, ae_restrict_mem hD] with w hw1 hnw hwD
    have hwrap : I.geom.wrap w.1 = w.1 := wrap_eq_of_mem_cell_geom I.geom hwD.1
    rw [hwrap, sub_eq_zero]
    by_cases hz : ENNReal.ofReal (h s w) = 0
    · have hle : h s w ≤ 0 := ENNReal.ofReal_eq_zero.mp hz
      have h0 : h s w = 0 := le_antisymm hle hnw
      simp [h0]
    · rw [hw1 hz]
  have hP' : ∀ᵐ w ∂(volume : Measure Phase),
      h s w • E s (I.geom.wrap w.1) - h s w • fieldOf I h s w.1 = 0 := by
    refine ae_global_of_periodic I.geom (Φ := fun w : Phase =>
      h s w • E s (I.geom.wrap w.1) - h s w • fieldOf I h s w.1) ?_ hP
    intro y hy z
    simp only [hh.periodic s y hy z, wrap_add_period I.geom hy, fieldOf_periodic I h s y hy]
  filter_upwards [hP'] with w hw
  exact sub_eq_zero.mp hw

/-- Integrability of the density-weighted kernel on the domain versus on the cell (the transfer
used in `canonicalField_eq`). -/
theorem integrable_dom_iff (I : Interaction) {h : Phase → ℝ} (hm : Measurable h)
    (hint : Integrable h (volume.restrict I.geom.domain))
    (hnn : ∀ᵐ z ∂(volume.restrict I.geom.domain), 0 ≤ h z) (x : Pos) :
    Integrable (fun z : Phase => h z • I.K (x - z.1)) (volume.restrict I.geom.domain) ↔
      Integrable (fun y : Pos => rhoOf h y • I.K (x - y)) (volume.restrict I.geom.cell) := by
  have hdom : (volume : Measure Phase).restrict I.geom.domain =
      (volume.restrict I.geom.cell).prod (volume : Measure Pos) := by
    rw [show I.geom.domain = I.geom.cell ×ˢ (Set.univ : Set Pos) from rfl,
      show (volume : Measure Phase) = (volume : Measure Pos).prod volume from rfl,
      ← Measure.prod_restrict, Measure.restrict_univ]
  rw [hdom] at hint hnn ⊢
  set μ := volume.restrict I.geom.cell with hμ
  have hKm : Measurable fun y : Pos => I.K (x - y) :=
    (kernel_measurable I).comp (measurable_const.sub measurable_id)
  have hFm : AEStronglyMeasurable (fun z : Phase => h z • I.K (x - z.1))
      (μ.prod (volume : Measure Pos)) :=
    (hm.smul (hKm.comp measurable_fst)).aestronglyMeasurable
  have hfib_ae : ∀ᵐ y ∂μ, Integrable (fun v => h (y, v)) (volume : Measure Pos) :=
    ((integrable_prod_iff hm.aestronglyMeasurable).mp hint).1
  have hnonneg_ae : ∀ᵐ y ∂μ, ∀ᵐ v ∂(volume : Measure Pos), 0 ≤ h (y, v) :=
    Measure.ae_ae_of_ae_prod hnn
  have hRnn : ∀ᵐ y ∂μ, 0 ≤ ∫ v, h (y, v) :=
    hnonneg_ae.mono fun y hy => integral_nonneg_of_ae hy
  have hG : (fun y => ∫ v, ‖h (y, v) • I.K (x - y)‖) =ᵐ[μ]
      (fun y => ‖(∫ v, h (y, v)) • I.K (x - y)‖) := by
    filter_upwards [hnonneg_ae, hRnn] with y hy hR
    have l1 : ∫ v, ‖h (y, v) • I.K (x - y)‖ = ∫ v, h (y, v) * ‖I.K (x - y)‖ := by
      refine integral_congr_ae ?_
      filter_upwards [hy] with v hv
      rw [norm_smul, Real.norm_of_nonneg hv]
    rw [l1, integral_mul_const, norm_smul, Real.norm_of_nonneg hR]
  have hrhoAE : AEStronglyMeasurable (fun y => ∫ v, h (y, v)) μ :=
    (StronglyMeasurable.integral_prod_right' (ν := (volume : Measure Pos))
      hm.stronglyMeasurable).aestronglyMeasurable
  have hRm : AEStronglyMeasurable (fun y => (∫ v, h (y, v)) • I.K (x - y)) μ :=
    hrhoAE.smul hKm.aestronglyMeasurable
  have hiffG : Integrable (fun y => ∫ v, ‖h (y, v) • I.K (x - y)‖) μ ↔
      Integrable (fun y => (∫ v, h (y, v)) • I.K (x - y)) μ := by
    rw [integrable_congr hG, integrable_norm_iff hRm]
  have hiffF : Integrable (fun z : Phase => h z • I.K (x - z.1)) (μ.prod (volume : Measure Pos)) ↔
      Integrable (fun y => (∫ v, h (y, v)) • I.K (x - y)) μ := by
    rw [integrable_prod_iff hFm]
    constructor
    · rintro ⟨_, h2⟩
      exact hiffG.mp h2
    · intro hh
      refine ⟨?_, hiffG.mpr hh⟩
      filter_upwards [hfib_ae] with y hy
      exact hy.smul_const (I.K (x - y))
  rw [hiffF]
  rfl

/-- The slice integrability of the kernel against the position marginal of a B-solution slice. -/
theorem integrable_kernel_marginal (I : Interaction) {T Bd : ℝ} {h : ℝ → Phase → ℝ}
    (hh : BSolution I.geom T h Bd) (_hT : T ∈ Ioc (0 : ℝ) 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T)
    {μ : Measure Phase}
    (hμ : μ = (volume.restrict I.geom.domain).withDensity (fun z => ENNReal.ofReal (h t z)))
    (hnn : ∀ᵐ z ∂(volume.restrict I.geom.domain), 0 ≤ h t z) (x : Pos) :
    Integrable (fun y => I.K (x - y)) (marginalX μ) := by
  obtain ⟨hm, hint⟩ := slice_facts I.geom hh ht
  obtain ⟨Cr, hCr0, hrho⟩ := rho_bounds I.geom
  obtain ⟨C, hC0, hK⟩ := kconv_bound I
  obtain ⟨hρm, hsum⟩ := rho_facts I hh hCr0 hrho ht
  have h1 : eLpNorm (rhoOf (h t)) 1 (volume.restrict I.geom.cell) < ⊤ :=
    lt_of_le_of_lt (le_trans le_self_add hsum) ENNReal.ofReal_lt_top
  have h256 : eLpNorm (rhoOf (h t)) 256 (volume.restrict I.geom.cell) < ⊤ :=
    lt_of_le_of_lt (le_trans le_add_self hsum) ENNReal.ofReal_lt_top
  have hker := (hK (rhoOf (h t)) hρm h1 h256 x).1
  have hstep := integrable_dom_iff I hm hint hnn x
  have hKm : Measurable fun y : Pos => I.K (x - y) :=
    (kernel_measurable I).comp (measurable_const.sub measurable_id)
  have hA : Integrable (fun y => I.K (x - y)) (marginalX μ) ↔
      Integrable (fun z : Phase => I.K (x - z.1)) μ := by
    unfold marginalX
    exact integrable_map_measure hKm.aestronglyMeasurable measurable_fst.aemeasurable
  have hB : Integrable (fun z : Phase => I.K (x - z.1)) μ ↔
      Integrable (fun z : Phase => h t z • I.K (x - z.1)) (volume.restrict I.geom.domain) := by
    rw [hμ]
    refine (integrable_withDensity_iff_integrable_smul
      (f := fun z => (h t z).toNNReal) hm.real_toNNReal).trans ?_
    refine integrable_congr ?_
    filter_upwards [hnn] with z hz
    simp only [NNReal.smul_def, Real.coe_toNNReal _ hz]
  rw [hA, hB, hstep]
  exact hker

/-- The margin of the one-path law of the linear equation lives on the domain. -/
theorem margAt_carried (I : Interaction) (T : ℝ≥0) (fIn : Phase → ℝ) (E : ℝ → Pos → Pos)
    (W : Measure C(ℝ≥0, Pos)) (t : ℝ) :
    margAt I T fIn E W t (I.geom.domain)ᶜ = 0 := by
  unfold margAt
  have hm : Measurable (fun z : Phase => (I.geom.wrap z.1, z.2)) :=
    ((measurable_wrap_geom I.geom).comp measurable_fst).prodMk measurable_snd
  rw [Measure.map_apply hm (measurableSet_domain_geom I.geom).compl]
  have hempty : (fun z : Phase => (I.geom.wrap z.1, z.2)) ⁻¹' (I.geom.domain)ᶜ = ∅ := by
    ext z
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false, not_not]
    exact mem_domain_geom I.geom (wrap_mem_cell_geom I.geom z.1)
  rw [hempty, measure_empty]

/-- Every probability solution of the equation has the density `h t` for a B-solution `h`
with Duhamel identity for the field `fieldOf I h`. -/
theorem prob_solution_nonlinear (I : Interaction) {T : ℝ≥0} (hT : (T : ℝ) ∈ Ioc (0 : ℝ) 1)
    {fIn : Phase → ℝ} {f : ℝ → Measure Phase} {E : ℝ → Pos → Pos}
    (hfm : Measurable fIn) (hnn : ∀ z, 0 ≤ fIn z) (hfin : normB I.geom (perExt I.geom fIn) < ⊤)
    (hsol : IsProbSolution I T fIn f E) :
    ∃ (Bd : ℝ) (h : ℝ → Phase → ℝ), BSolution I.geom (T : ℝ) h Bd ∧
      (∀ t ∈ Icc (0 : ℝ) T, f t = (volume.restrict I.geom.domain).withDensity
        (fun z => ENNReal.ofReal (h t z))) ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ z ∂(volume.restrict I.geom.domain), 0 ≤ h t z) ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ z ∂(volume.restrict I.geom.domain),
        h t z = duhamel I.σ (perExt I.geom fIn) (fieldOf I h) h t z) := by
  have hlin : IsLinSol I (T : ℝ).toNNReal fIn f (fun t x => E t (I.geom.wrap x)) := by
    rw [Real.toNNReal_coe]
    exact hsol.toLin
  obtain ⟨Bd, h, hh, hdu, hfw⟩ := prob_solution_is_B I hT hlin hfm hnn hfin
  refine ⟨Bd, h, hh, fun t ht => (hfw t ht).1, fun t ht => (hfw t ht).2, ?_⟩
  have hid2 : ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) T)), ∀ᵐ w ∂(volume : Measure Phase),
      h s w • E s (I.geom.wrap w.1) = h s w • fieldOf I h s w.1 := by
    filter_upwards [hsol.fieldIdentified, ae_restrict_mem measurableSet_Icc] with s hs hsI
    exact field_replace_ae I hh hsI (hfs := (hfw s hsI).1) (hnn := (hfw s hsI).2)
      (hid := hs.mono fun x hx => hx.2)
  intro t ht
  have hsub : Ioc (0 : ℝ) t ⊆ Icc (0 : ℝ) T :=
    Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
  have hae : ∀ᵐ s ∂(volume : Measure ℝ), s ∈ Ioc (0 : ℝ) t → ∀ᵐ w ∂(volume : Measure Phase),
      h s w • E s (I.geom.wrap w.1) = h s w • fieldOf I h s w.1 := by
    have h1 := ae_restrict_of_ae_restrict_of_subset hsub hid2
    exact (ae_restrict_iff' measurableSet_Ioc).mp h1
  have hrep : ∀ z : Phase,
      duhamel I.σ (perExt I.geom fIn) (fun t x => E t (I.geom.wrap x)) h t z =
        duhamel I.σ (perExt I.geom fIn) (fieldOf I h) h t z := by
    intro z
    unfold duhamel
    congr 1
    exact duhamel_int_congr I.σ ht.1 hae z
  filter_upwards [hdu t ht] with z hz
  exact hz.trans (hrep z)

/-- Uniqueness of the density of a probability solution on `[0,T]`. -/
theorem prob_solution_unique (I : Interaction) {T : ℝ≥0} (hT : (T : ℝ) ∈ Ioc (0 : ℝ) 1)
    {fIn : Phase → ℝ} (hfm : Measurable fIn) (hnn : ∀ z, 0 ≤ fIn z)
    (hfin : normB I.geom (perExt I.geom fIn) < ⊤)
    {f f' : ℝ → Measure Phase} {E E' : ℝ → Pos → Pos}
    (hs : IsProbSolution I T fIn f E) (hs' : IsProbSolution I T fIn f' E') :
    ∀ t ∈ Icc (0 : ℝ) T, f t = f' t := by
  obtain ⟨Bd, h, hh, hfw, -, hdu⟩ := prob_solution_nonlinear I hT hfm hnn hfin hs
  obtain ⟨Bd', h', hh', hfw', -, hdu'⟩ := prob_solution_nonlinear I hT hfm hnn hfin hs'
  have hu := nonlinear_unique_B I (T : ℝ) hT (perExt I.geom fIn) (perExt_measurable I.geom hfm)
    (perExt_periodic I.geom fIn) hfin hh hh' hdu hdu'
  intro t ht
  rw [hfw t ht, hfw' t ht]
  refine withDensity_congr_ae ?_
  filter_upwards [hu t ht] with z hz
  simp [hz]

/-- Regularity of the canonical field of a probability solution, and well-posedness of the
one-particle equation. -/
theorem prob_solution_regular (I : Interaction) {T : ℝ≥0} (hT : (T : ℝ) ∈ Ioc (0 : ℝ) 1)
    {fIn : Phase → ℝ} (hfm : Measurable fIn) (hnn : ∀ z, 0 ≤ fIn z)
    (hfin : normB I.geom (perExt I.geom fIn) < ⊤)
    {f : ℝ → Measure Phase} {E : ℝ → Pos → Pos} (hs : IsProbSolution I T fIn f E) :
    ContinuousOn (fun p : ℝ × Pos => canonicalField I f p.1 p.2) (Icc (0 : ℝ) T ×ˢ univ) ∧
    (∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos, Integrable (fun y => I.K (x - y)) (marginalX (f t))) ∧
    (∃ M : ℝ, ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos, ‖canonicalField I f t x‖ ≤ M) ∧
    (∀ (z0 : Phase) (w : C(ℝ≥0, Pos)), w 0 = 0 → ∃ γ : ℝ → Phase,
      IsOneParticleSol I (canonicalField I f) T z0 w γ ∧
        ∀ γ' : ℝ → Phase, IsOneParticleSol I (canonicalField I f) T z0 w γ' →
          ∀ t ∈ Icc (0 : ℝ) T, γ' t = γ t) := by
  obtain ⟨Bd, h, hh, hfw, hpos, hdu⟩ := prob_solution_nonlinear I hT hfm hnn hfin hs
  have hcan : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos, canonicalField I f t x = fieldOf I h t x := by
    intro t ht x
    obtain ⟨hm, hint⟩ := slice_facts I.geom hh ht
    exact canonicalField_eq I h f t (hfw t ht) (hpos t ht) hm hint x
  have hfm' : Measurable (perExt I.geom fIn) := perExt_measurable I.geom hfm
  have hper' := perExt_periodic I.geom fIn
  obtain ⟨hcont, M, hM⟩ := field_cont_bdd I hT hh hfm' hper' hfin hdu
  refine ⟨hcont.congr fun p hp => hcan p.1 hp.1 p.2, fun t ht x => ?_, ?_, ?_⟩
  · exact integrable_kernel_marginal I hh hT ht (hfw t ht) (hpos t ht) x
  · exact ⟨M, fun t ht x => by rw [hcan t ht x]; exact hM t ht x⟩
  · intro z0 w hw0
    obtain ⟨C, -, hF⟩ := field_oneField I hT hh hfm' hper' hfin hdu
    have hF' := oneField_congr hF (fun t ht x => hcan t ht x)
    obtain ⟨γ, hγ, hu⟩ := onePath_exists_unique (I := I) hF' hw0 z0
    exact ⟨γ, hγ, hu⟩

/-- Existence of a probability solution, from the B-solution `h` and the one-particle flow. -/
theorem exists_prob_solution (I : Interaction) {α Mα Λ : ℝ} (hα : 0 < α) {T : ℝ≥0}
    (hT : (T : ℝ) ∈ Ioc (0 : ℝ) 1) {fIn : Phase → ℝ} (hfI : IsInitialDensity I.geom α Mα Λ fIn)
    {Bd : ℝ} {h : ℝ → Phase → ℝ} (hh : BSolution I.geom (T : ℝ) h Bd)
    (hdu : ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ z ∂(volume.restrict I.geom.domain),
      h t z = duhamel I.σ (perExt I.geom fIn) (fieldOf I h) h t z)
    (hfin : normB I.geom (perExt I.geom fIn) < ⊤) :
    ∃ (f : ℝ → Measure Phase) (E : ℝ → Pos → Pos), IsProbSolution I T fIn f E := by
  have hfm' : Measurable (perExt I.geom fIn) := perExt_measurable I.geom hfI.1
  have hper' := perExt_periodic I.geom fIn
  obtain ⟨W, hW⟩ := exists_isWienerMeasure
  obtain ⟨M, hM⟩ := fieldOf_bdd I hh
  obtain ⟨C, hC, hF⟩ := field_oneField I hT hh hfm' hper' hfin hdu
  have hEper : ∀ t, ∀ y ∈ I.geom.periods, ∀ x : Pos, fieldOf I h t (x + y) = fieldOf I h t x :=
    fun t y hy x => fieldOf_periodic I h t y hy x
  obtain ⟨hprob, hinit, hnarrow, hweak⟩ :=
    onePath_marginals_weak I ⟨α, Mα, Λ, hα, hfI⟩ hF ⟨M, hM⟩ hEper hW
  have hlin : IsLinSol I T fIn (margAt I T fIn (fieldOf I h) W) (fieldOf I h) :=
    { prob := hprob
      carried := fun t _ => margAt_carried I T fIn (fieldOf I h) W t
      initial := hinit
      narrow := hnarrow
      bdd := ⟨M, hM⟩
      periodic := fun t => fieldOf_periodic I h t
      borel := measurable_fieldOf_joint I hh.meas
      weak := hweak }
  have hlin' : IsLinSol I ((T : ℝ).toNNReal) fIn (margAt I T fIn (fieldOf I h) W) (fieldOf I h) := by
    rw [Real.toNNReal_coe]
    exact hlin
  obtain ⟨Bd1, g, hg, hdug, hfg⟩ := prob_solution_is_B I hT hlin' hfI.1 (fun z => hfI.2.1 z) hfin
  obtain ⟨Bd0, h0, -, -, huniq⟩ := linear_exists_unique I.geom I.σ I.σ_pos (T : ℝ) hT
    (fieldOf I h) (measurable_fieldOf_joint I hh.meas) (fun t y hy x => fieldOf_periodic I h t y hy x)
    M hM (perExt I.geom fIn) hfm' hper' hfin
  have hg_eq := huniq Bd1 g hg hdug
  have hh_eq := huniq Bd h hh hdu
  have hfw : ∀ t ∈ Icc (0 : ℝ) T,
      margAt I T fIn (fieldOf I h) W t = (volume.restrict I.geom.domain).withDensity
        (fun z => ENNReal.ofReal (h t z)) ∧
      ∀ᵐ z ∂(volume.restrict I.geom.domain), 0 ≤ h t z := by
    intro t ht
    obtain ⟨hft, hgnn⟩ := hfg t ht
    have hgh : g t =ᵐ[volume.restrict I.geom.domain] h t := (hg_eq t ht).trans (hh_eq t ht).symm
    refine ⟨?_, ?_⟩
    · rw [hft]
      refine withDensity_congr_ae ?_
      filter_upwards [hgh] with z hz
      simp [hz]
    · filter_upwards [hgh, hgnn] with z hz hz0
      rw [← hz]
      exact hz0
  refine ⟨margAt I T fIn (fieldOf I h) W, fieldOf I h, ?_⟩
  refine
    { isProbabilityMeasure := hprob
      carried := hlin.carried
      initial := hinit
      narrowContinuous := hnarrow
      fieldBounded := ⟨M, hM⟩
      fieldBorel := measurable_fieldOf_joint I hh.meas
      fieldIdentified := ?_
      weakForm := hweak }
  refine (ae_restrict_iff' measurableSet_Icc).mpr (ae_of_all _ fun t ht => ?_)
  refine ae_of_all _ fun x => ?_
  obtain ⟨hm, hint⟩ := slice_facts I.geom hh ht
  obtain ⟨hfw_t, hnn_t⟩ := hfw t ht
  have hcx : canonicalField I (margAt I T fIn (fieldOf I h) W) t x = fieldOf I h t x :=
    canonicalField_eq I h _ t hfw_t hnn_t hm hint x
  exact ⟨integrable_kernel_marginal I hh hT ht hfw_t hnn_t x, hcx.symm⟩

/-- **Assembly.** With `T0` from `nonlinear_exists` (applied to the bound from `data_normB_le`),
every `T ∈ (0, T0]` and every initial density satisfy `LimitEquationPart`. -/
theorem limit_equation_part (I : Interaction) (α Mα Λ : ℝ) (hα : 0 < α) :
    ∃ T0 : ℝ≥0, 0 < T0 ∧ T0 ≤ 1 ∧ ∀ T : ℝ≥0, 0 < T → T ≤ T0 →
      ∀ fIn : Phase → ℝ, IsInitialDensity I.geom α Mα Λ fIn → LimitEquationPart I T fIn := by
  obtain ⟨B0, hB0, hdata⟩ := data_normB_le I α Mα Λ hα
  obtain ⟨T1, hT1, Bd, hex⟩ := nonlinear_exists I B0 hB0
  have hT1' : ((Real.toNNReal T1 : ℝ≥0) : ℝ) = T1 := Real.coe_toNNReal _ hT1.1.le
  refine ⟨Real.toNNReal T1, Real.toNNReal_pos.mpr hT1.1, ?_, ?_⟩
  · exact Real.toNNReal_le_one.mpr hT1.2
  intro T hT0 hTle fIn hfI
  have hTle' : (T : ℝ) ≤ T1 := by
    rw [← hT1']
    exact NNReal.coe_le_coe.mpr hTle
  have hTI : (T : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨NNReal.coe_pos.mpr hT0, hTle'.trans hT1.2⟩
  have hfin : normB I.geom (perExt I.geom fIn) < ⊤ :=
    lt_of_le_of_lt (hdata fIn hfI) ENNReal.ofReal_lt_top
  obtain ⟨h, hh, hdu⟩ := hex (perExt I.geom fIn) (perExt_measurable I.geom hfI.1)
    (perExt_periodic I.geom fIn) (hdata fIn hfI)
  have hhT : BSolution I.geom (T : ℝ) h Bd :=
    ⟨hh.meas, hh.periodic, fun t ht => hh.bound t ⟨ht.1, ht.2.trans hTle'⟩⟩
  have hduT : ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ z ∂(volume.restrict I.geom.domain),
      h t z = duhamel I.σ (perExt I.geom fIn) (fieldOf I h) h t z :=
    fun t ht => hdu t ⟨ht.1, ht.2.trans hTle'⟩
  refine ⟨?_, ?_, ?_⟩
  · exact exists_prob_solution I hα hTI hfI hhT hduT hfin
  · intro f E f' E' hs hs'
    exact prob_solution_unique I hTI hfI.1 hfI.2.1 hfin hs hs'
  · intro f E hs
    exact prob_solution_regular I hTI hfI.1 hfI.2.1 hfin hs

end VPFPChaos
