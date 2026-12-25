module

public import RieszChaos.Loss.PathLossFieldDefs
public import RieszChaos.Loss.GaussianPathLossInputs
public import RieszChaos.ProofsB.GaussianLossMain
public import RieszChaos.ProofsB.GaussianCLTMoments
public import RieszChaos.ProofsB.GaussianEmpiricalLaws
public import RieszChaos.ProofsB.ReplacementEngine
public import RieszChaos.ProofsB.AssemblyAux
public import RieszChaos.ProofsB.FiniteAux
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Static coupling of the Gaussian and mixture reference laws

At one time `s`, the Gaussian reference law `G_s = f_s^{⊗ N}` and the
mixture reference law `Q_s = ((1 - N⁻¹) f_s + N⁻¹ W)^{⊗ N}` are coupled
coordinatewise by the product of the one-coordinate law

`κ₁ = (1 - N⁻¹) (diag)_# μ_s + N⁻¹ (μ_s ⊗ W)`

where `μ_s = f_s dz` and `W` is the mixture density.  Each label is either
exactly equal or independent, so the expected number of differing labels is
at most one.  This is the static input M1 of the 2026-12-25 08:12 orders;
the vector difference and tail consequences M2–M4 are in `MixtureTransfer`.
-/

set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology InnerProductSpace RealInnerProductSpace ENNReal BigOperators Matrix.Norms.L2Operator

namespace RieszChaos

noncomputable section

/-! ## The one-particle mixture decomposition -/

/-- The one-particle mixture density measure is the convex combination of
the Gaussian one-particle measure and the `W` measure. -/
lemma oneParticleMeasure_mixture_eq {f : ℝ → Phase → ℝ} {W : Phase → ℝ} {M : ℝ}
    (hW : IsReferenceMixtureDensity W M) {N : ℕ} {s : ℝ}
    (hfmeas : Measurable (f s)) (hfnn : ∀ z : Phase, 0 ≤ f s z) :
    referenceOneParticleMeasure f W N .mixture s =
      ENNReal.ofReal (1 - (N : ℝ)⁻¹) • referenceOneParticleMeasure f W N .gaussian s +
        ENNReal.ofReal ((N : ℝ)⁻¹) • oneParticleMeasure W := by
  have ha0 : 0 ≤ 1 - (N : ℝ)⁻¹ := one_sub_inv_natCast_nonneg N
  have hb0 : 0 ≤ (N : ℝ)⁻¹ := inv_natCast_nonneg N
  let A : Phase → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (1 - (N : ℝ)⁻¹) * ENNReal.ofReal (f s z)
  let B : Phase → ℝ≥0∞ := fun z =>
    ENNReal.ofReal ((N : ℝ)⁻¹) * ENNReal.ofReal (W z)
  have hAmeas : Measurable A :=
    measurable_const.mul (ENNReal.measurable_ofReal.comp hfmeas)
  have hBmeas : Measurable B :=
    measurable_const.mul (ENNReal.measurable_ofReal.comp hW.continuous.measurable)
  have hfun : (fun z : Phase => ENNReal.ofReal
        (referenceOneParticleDensity f W N .mixture s z)) = A + B := by
    funext z
    rw [referenceOneParticleDensity_mixture]
    change ENNReal.ofReal _ =
      ENNReal.ofReal (1 - (N : ℝ)⁻¹) * ENNReal.ofReal (f s z) +
        ENNReal.ofReal ((N : ℝ)⁻¹) * ENNReal.ofReal (W z)
    rw [ENNReal.ofReal_add (mul_nonneg ha0 (hfnn z)) (mul_nonneg hb0 (hW.nonneg z)),
      ENNReal.ofReal_mul ha0, ENNReal.ofReal_mul hb0]
  have hAeq : A = ENNReal.ofReal (1 - (N : ℝ)⁻¹) •
      (fun z : Phase => ENNReal.ofReal (f s z)) := by
    funext z
    simp [A, Pi.smul_apply, smul_eq_mul]
  have hBeq : B = ENNReal.ofReal ((N : ℝ)⁻¹) •
      (fun z : Phase => ENNReal.ofReal (W z)) := by
    funext z
    simp [B, Pi.smul_apply, smul_eq_mul]
  have hfirst : (volume : Measure Phase).withDensity A =
      ENNReal.ofReal (1 - (N : ℝ)⁻¹) • oneParticleMeasure (f s) := by
    rw [hAeq]
    exact withDensity_smul (μ := (volume : Measure Phase)) _ (ENNReal.measurable_ofReal.comp hfmeas)
  have hsecond : (volume : Measure Phase).withDensity B =
      ENNReal.ofReal ((N : ℝ)⁻¹) • oneParticleMeasure W := by
    rw [hBeq]
    exact withDensity_smul (μ := (volume : Measure Phase)) _
      (ENNReal.measurable_ofReal.comp hW.continuous.measurable)
  unfold referenceOneParticleMeasure oneParticleMeasure
  rw [hfun, withDensity_add_left hAmeas B, hfirst, hsecond]
  rfl

/-- `ENNReal.ofReal (1 - 1/N) + ENNReal.ofReal (1/N) = 1`. -/
lemma ennreal_ofReal_one_sub_inv_add {N : ℕ} :
    ENNReal.ofReal (1 - (N : ℝ)⁻¹) + ENNReal.ofReal ((N : ℝ)⁻¹) = 1 := by
  rw [← ENNReal.ofReal_add (one_sub_inv_natCast_nonneg N) (inv_natCast_nonneg N)]
  have hsum : (1 - (N : ℝ)⁻¹) + (N : ℝ)⁻¹ = (1 : ℝ) := by ring
  rw [hsum, ENNReal.ofReal_one]

/-! ## The one-coordinate coupling and its `N`-fold product -/

/-- Measurable equivalence `(ι → α × β) ≃ᵐ (ι → α) × (ι → β)`. -/
def piProdMeasurableEquiv (ι : Type*) (α β : Type*) [MeasurableSpace α] [MeasurableSpace β] :
    (ι → α × β) ≃ᵐ (ι → α) × (ι → β) where
  toFun q := (fun i => (q i).1, fun i => (q i).2)
  invFun p i := (p.1 i, p.2 i)
  left_inv q := by funext i; rfl
  right_inv p := by rcases p with ⟨p1, p2⟩; rfl
  measurable_toFun := by
    refine Measurable.prodMk ?_ ?_
    · exact measurable_pi_iff.mpr fun i => measurable_fst.comp (measurable_pi_apply i)
    · exact measurable_pi_iff.mpr fun i => measurable_snd.comp (measurable_pi_apply i)
  measurable_invFun := by
    exact measurable_pi_iff.mpr fun i =>
      Measurable.prodMk ((measurable_pi_apply i).comp measurable_fst)
        ((measurable_pi_apply i).comp measurable_snd)

/-- One-coordinate coupling of the Gaussian and mixture one-particle laws. -/
noncomputable def referenceCoordCoupling (f : ℝ → Phase → ℝ) (W : Phase → ℝ)
    (N : ℕ) (s : ℝ) : Measure (Phase × Phase) :=
  ENNReal.ofReal (1 - (N : ℝ)⁻¹) •
      (referenceOneParticleMeasure f W N .gaussian s).map (fun z => (z, z)) +
    ENNReal.ofReal ((N : ℝ)⁻¹) •
      ((referenceOneParticleMeasure f W N .gaussian s).prod (oneParticleMeasure W))

/-- The `N`-fold product coupling of the Gaussian and mixture `N`-particle
reference laws at one time `s`. -/
noncomputable def mixtureCoupling (f : ℝ → Phase → ℝ) (W : Phase → ℝ)
    (N : ℕ) (s : ℝ) : Measure (Config N × Config N) :=
  (Measure.pi (fun _ : Fin N => referenceCoordCoupling f W N s)).map
    (piProdMeasurableEquiv (Fin N) Phase Phase)

lemma referenceCoordCoupling_isProbabilityMeasure {f : ℝ → Phase → ℝ} {W : Phase → ℝ}
    {N : ℕ} {s : ℝ}
    [IsProbabilityMeasure (referenceOneParticleMeasure f W N .gaussian s)]
    [IsProbabilityMeasure (oneParticleMeasure W)] :
    IsProbabilityMeasure (referenceCoordCoupling f W N s) := by
  constructor
  have hdiagm : Measurable (fun z : Phase => (z, z)) :=
    measurable_id.prodMk measurable_id
  have h1 : ((referenceOneParticleMeasure f W N .gaussian s).map (fun z => (z, z))) Set.univ = 1 := by
    rw [Measure.map_apply hdiagm MeasurableSet.univ]
    simp
  have h2 : ((referenceOneParticleMeasure f W N .gaussian s).prod (oneParticleMeasure W)) Set.univ = 1 := by
    simp
  simp only [referenceCoordCoupling, add_apply, smul_apply, smul_eq_mul, h1, h2,
    mul_one, ennreal_ofReal_one_sub_inv_add]

lemma referenceCoordCoupling_fst {f : ℝ → Phase → ℝ} {W : Phase → ℝ} {M : ℝ}
    (_hW : IsReferenceMixtureDensity W M) {N : ℕ} {s : ℝ}
    [IsProbabilityMeasure (referenceOneParticleMeasure f W N .gaussian s)]
    [IsProbabilityMeasure (oneParticleMeasure W)] :
    (referenceCoordCoupling f W N s).map Prod.fst =
      referenceOneParticleMeasure f W N .gaussian s := by
  have hdiag : Measurable (fun z : Phase => (z, z)) :=
    measurable_id.prodMk measurable_id
  rw [referenceCoordCoupling, Measure.map_add _ _ measurable_fst,
    Measure.map_smul _ measurable_fst.aemeasurable, Measure.map_smul _ measurable_fst.aemeasurable]
  rw [Measure.map_map measurable_fst hdiag]
  have h1 : (Prod.fst ∘ fun z : Phase => (z, z)) = id := rfl
  rw [h1, Measure.map_id, Measure.map_fst_prod]
  simp only [measure_univ, one_smul]
  rw [← add_smul, ennreal_ofReal_one_sub_inv_add, one_smul]

lemma referenceCoordCoupling_snd {f : ℝ → Phase → ℝ} {W : Phase → ℝ} {M : ℝ}
    (hW : IsReferenceMixtureDensity W M) {N : ℕ} {s : ℝ}
    [IsProbabilityMeasure (referenceOneParticleMeasure f W N .gaussian s)]
    [IsProbabilityMeasure (oneParticleMeasure W)]
    (hfmeas : Measurable (f s)) (hfnn : ∀ z : Phase, 0 ≤ f s z) :
    (referenceCoordCoupling f W N s).map Prod.snd =
      referenceOneParticleMeasure f W N .mixture s := by
  have hdiag : Measurable (fun z : Phase => (z, z)) :=
    measurable_id.prodMk measurable_id
  rw [referenceCoordCoupling, Measure.map_add _ _ measurable_snd,
    Measure.map_smul _ measurable_snd.aemeasurable, Measure.map_smul _ measurable_snd.aemeasurable]
  rw [Measure.map_map measurable_snd hdiag]
  have h1 : (Prod.snd ∘ fun z : Phase => (z, z)) = id := rfl
  rw [h1, Measure.map_id, Measure.map_snd_prod]
  simp only [measure_univ, one_smul]
  rw [oneParticleMeasure_mixture_eq hW hfmeas hfnn]

/-! ## Marginals of the product coupling (M1) -/

lemma referenceOneParticleMeasure_gaussian_isProbabilityMeasure
    {T : ℝ} {f : ℝ → Phase → ℝ} (hbase : PathLossProfile T f)
    {W : Phase → ℝ} {M : ℝ} (_hW : IsReferenceMixtureDensity W M)
    {s : ℝ} (hτ : s ∈ profileTimeInterval T) (N : ℕ) :
    IsProbabilityMeasure (referenceOneParticleMeasure f W N .gaussian s) :=
  isProbabilityMeasure_oneParticleMeasure_of_pathLossProfile hbase hτ

lemma mixtureCoupling_isProbabilityMeasure {T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f) {W : Phase → ℝ} {M : ℝ}
    (hW : IsReferenceMixtureDensity W M) {s : ℝ} (hτ : s ∈ profileTimeInterval T) (N : ℕ) :
    IsProbabilityMeasure (mixtureCoupling f W N s) := by
  haveI h1 : IsProbabilityMeasure (referenceOneParticleMeasure f W N .gaussian s) :=
    referenceOneParticleMeasure_gaussian_isProbabilityMeasure hbase hW hτ N
  haveI h2 : IsProbabilityMeasure (oneParticleMeasure W) := hW.probability
  haveI h3 : IsProbabilityMeasure (referenceCoordCoupling f W N s) :=
    referenceCoordCoupling_isProbabilityMeasure
  unfold mixtureCoupling
  infer_instance

lemma mixtureCoupling_fst {T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f) {W : Phase → ℝ} {M : ℝ}
    (hW : IsReferenceMixtureDensity W M) {s : ℝ} (hτ : s ∈ profileTimeInterval T) (N : ℕ) :
    (mixtureCoupling f W N s).map Prod.fst = referenceLaw f (fun _ => 0) N .gaussian s := by
  haveI h1 : IsProbabilityMeasure (referenceOneParticleMeasure f W N .gaussian s) :=
    referenceOneParticleMeasure_gaussian_isProbabilityMeasure hbase hW hτ N
  haveI h2 : IsProbabilityMeasure (oneParticleMeasure W) := hW.probability
  haveI h3 : IsProbabilityMeasure (referenceCoordCoupling f W N s) :=
    referenceCoordCoupling_isProbabilityMeasure
  let e := piProdMeasurableEquiv (Fin N) Phase Phase
  rw [mixtureCoupling, Measure.map_map measurable_fst e.measurable]
  have hfun : (Prod.fst ∘ e) =
      fun q : Fin N → Phase × Phase => fun i : Fin N => Prod.fst (q i) := rfl
  rw [hfun]
  have hmap := Measure.pi_map_pi (μ := fun _ : Fin N => referenceCoordCoupling f W N s)
    (f := fun _ : Fin N => (Prod.fst : Phase × Phase → Phase))
    (fun _ => measurable_fst.aemeasurable)
  rw [hmap]
  congr 1
  funext _
  exact referenceCoordCoupling_fst hW

lemma mixtureCoupling_snd {T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f) {W : Phase → ℝ} {M : ℝ}
    (hW : IsReferenceMixtureDensity W M) {s : ℝ} (hτ : s ∈ profileTimeInterval T) (N : ℕ) :
    (mixtureCoupling f W N s).map Prod.snd = referenceLaw f W N .mixture s := by
  haveI h1 : IsProbabilityMeasure (referenceOneParticleMeasure f W N .gaussian s) :=
    referenceOneParticleMeasure_gaussian_isProbabilityMeasure hbase hW hτ N
  haveI h2 : IsProbabilityMeasure (oneParticleMeasure W) := hW.probability
  haveI h3 : IsProbabilityMeasure (referenceCoordCoupling f W N s) :=
    referenceCoordCoupling_isProbabilityMeasure
  let e := piProdMeasurableEquiv (Fin N) Phase Phase
  rw [mixtureCoupling, Measure.map_map measurable_snd e.measurable]
  have hfun : (Prod.snd ∘ e) =
      fun q : Fin N → Phase × Phase => fun i : Fin N => Prod.snd (q i) := rfl
  rw [hfun]
  have hmap := Measure.pi_map_pi (μ := fun _ : Fin N => referenceCoordCoupling f W N s)
    (f := fun _ : Fin N => (Prod.snd : Phase × Phase → Phase))
    (fun _ => measurable_snd.aemeasurable)
  rw [hmap]
  congr 1
  funext _
  exact referenceCoordCoupling_snd hW (hbase.measurable_of_mem hτ)
    (fun z => le_of_lt (hbase.positive s hτ z))

/-! ## Expected number of differing labels (M1) -/

lemma mixtureCoupling_count_integral_le {T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f) {W : Phase → ℝ} {M : ℝ}
    (hW : IsReferenceMixtureDensity W M) {s : ℝ} (hτ : s ∈ profileTimeInterval T) (N : ℕ) :
    ∫ p : Config N × Config N,
        ((Finset.univ.filter fun i : Fin N => p.1 i ≠ p.2 i).card : ℝ) ∂
          (mixtureCoupling f W N s) ≤ 1 := by
  classical
  haveI h1 : IsProbabilityMeasure (referenceOneParticleMeasure f W N .gaussian s) :=
    referenceOneParticleMeasure_gaussian_isProbabilityMeasure hbase hW hτ N
  haveI h2 : IsProbabilityMeasure (oneParticleMeasure W) := hW.probability
  haveI h3 : IsProbabilityMeasure (referenceCoordCoupling f W N s) :=
    referenceCoordCoupling_isProbabilityMeasure
  let κ₁ := referenceCoordCoupling f W N s
  let κ := mixtureCoupling f W N s
  haveI hκprob : IsProbabilityMeasure κ := mixtureCoupling_isProbabilityMeasure hbase hW hτ N
  let e := piProdMeasurableEquiv (Fin N) Phase Phase
  have hSmeas : MeasurableSet {r : Phase × Phase | r.1 ≠ r.2} := by
    have hc : IsClosed {r : Phase × Phase | r.1 = r.2} :=
      isClosed_eq continuous_fst continuous_snd
    exact hc.isOpen_compl.measurableSet
  have hdiagm : Measurable (fun z : Phase => (z, z)) :=
    measurable_id.prodMk measurable_id
  have hκ₁_real : κ₁.real {r : Phase × Phase | r.1 ≠ r.2} ≤ (N : ℝ)⁻¹ := by
    have hdle : ((referenceOneParticleMeasure f W N .gaussian s).map
        (fun z : Phase => (z, z))) {r : Phase × Phase | r.1 ≠ r.2} = 0 := by
      rw [Measure.map_apply hdiagm hSmeas]
      have hemp : (fun z : Phase => (z, z)) ⁻¹' {r : Phase × Phase | r.1 ≠ r.2} = ∅ := by
        ext z
        simp
      rw [hemp, measure_empty]
    have h2le : ((referenceOneParticleMeasure f W N .gaussian s).prod
        (oneParticleMeasure W)) {r : Phase × Phase | r.1 ≠ r.2} ≤ 1 := by
      calc _ ≤ _ := measure_mono (Set.subset_univ _)
        _ = 1 := measure_univ
    have hle : κ₁ {r : Phase × Phase | r.1 ≠ r.2} ≤ ENNReal.ofReal ((N : ℝ)⁻¹) := by
      calc κ₁ {r : Phase × Phase | r.1 ≠ r.2}
          = ENNReal.ofReal (1 - (N : ℝ)⁻¹) *
                ((referenceOneParticleMeasure f W N .gaussian s).map
                  (fun z : Phase => (z, z))) {r : Phase × Phase | r.1 ≠ r.2} +
              ENNReal.ofReal ((N : ℝ)⁻¹) *
                ((referenceOneParticleMeasure f W N .gaussian s).prod
                  (oneParticleMeasure W)) {r : Phase × Phase | r.1 ≠ r.2} := by
                simp [κ₁, referenceCoordCoupling, add_apply, smul_apply, smul_eq_mul]
        _ ≤ ENNReal.ofReal (1 - (N : ℝ)⁻¹) * 0 +
              ENNReal.ofReal ((N : ℝ)⁻¹) * 1 := by
                rw [hdle]
                gcongr
        _ = ENNReal.ofReal ((N : ℝ)⁻¹) := by simp
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    simpa [Measure.real_def, ENNReal.toReal_ofReal (inv_natCast_nonneg N)] using this
  have hint_each : ∀ i : Fin N,
      ∫ p : Config N × Config N, (if p.1 i ≠ p.2 i then (1 : ℝ) else 0) ∂κ =
        κ₁.real {r : Phase × Phase | r.1 ≠ r.2} := by
    intro i
    let gi : Config N × Config N → ℝ := fun p => if p.1 i ≠ p.2 i then (1 : ℝ) else 0
    let g : Phase × Phase → ℝ := fun r => if r.1 ≠ r.2 then (1 : ℝ) else 0
    have himeas : MeasurableSet {p : Config N × Config N | p.1 i ≠ p.2 i} := by
      have hpre : {p : Config N × Config N | p.1 i ≠ p.2 i} =
          (fun p : Config N × Config N => ((p.1) i, (p.2) i)) ⁻¹'
            {r : Phase × Phase | r.1 ≠ r.2} := rfl
      rw [hpre]
      exact hSmeas.preimage (Measurable.prodMk ((measurable_pi_apply i).comp measurable_fst)
        ((measurable_pi_apply i).comp measurable_snd))
    have hgi_meas : Measurable gi := Measurable.ite himeas measurable_const measurable_const
    have hg_meas : Measurable g := Measurable.ite hSmeas measurable_const measurable_const
    have hgi_int : Integrable gi κ := by
      refine Integrable.of_bound hgi_meas.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun p => ?_)
      simp only [gi, Real.norm_eq_abs]
      split_ifs <;> simp
    calc ∫ p, (if p.1 i ≠ p.2 i then (1 : ℝ) else 0) ∂κ
        = ∫ p, gi p ∂κ := rfl
      _ = ∫ q : Fin N → Phase × Phase, gi (e q)
            ∂(Measure.pi fun _ : Fin N => κ₁) := by
            rw [show κ = (Measure.pi fun _ : Fin N => κ₁).map e from rfl]
            exact MeasureTheory.integral_map e.measurable.aemeasurable
              hgi_meas.aestronglyMeasurable
      _ = ∫ q : Fin N → Phase × Phase, g (q i)
            ∂(Measure.pi fun _ : Fin N => κ₁) := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
            simp [gi, g, e, piProdMeasurableEquiv]
      _ = ∫ r : Phase × Phase, g r ∂κ₁ :=
            MeasureTheory.integral_comp_eval (μ := fun _ : Fin N => κ₁) (i := i)
              (f := g) hg_meas.aestronglyMeasurable
      _ = κ₁.real {r : Phase × Phase | r.1 ≠ r.2} := by
            have hgind : g = {r : Phase × Phase | r.1 ≠ r.2}.indicator (1 : Phase × Phase → ℝ) := by
              funext r
              by_cases hr : r.1 ≠ r.2 <;> simp [g, Set.indicator, hr]
            rw [hgind, integral_indicator_one hSmeas]
  have hscalar : (∑ _i : Fin N, (N : ℝ)⁻¹) ≤ 1 := by
    rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN
      simp
    · have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
      have hsum : (∑ _i : Fin N, (N : ℝ)⁻¹) = (N : ℝ) * (N : ℝ)⁻¹ := by simp
      rw [hsum, mul_inv_cancel₀ hNpos.ne']
  have hgi_int_all : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      Integrable (fun p : Config N × Config N =>
        (if p.1 i ≠ p.2 i then (1 : ℝ) else 0)) κ := by
    intro i _
    refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun p => ?_)
    · have himeas : MeasurableSet {p : Config N × Config N | p.1 i ≠ p.2 i} := by
        have hpre : {p : Config N × Config N | p.1 i ≠ p.2 i} =
            (fun p : Config N × Config N => ((p.1) i, (p.2) i)) ⁻¹'
              {r : Phase × Phase | r.1 ≠ r.2} := rfl
        rw [hpre]
        exact hSmeas.preimage (Measurable.prodMk ((measurable_pi_apply i).comp measurable_fst)
          ((measurable_pi_apply i).comp measurable_snd))
      exact (Measurable.ite himeas measurable_const measurable_const).aestronglyMeasurable
    · simp only [Real.norm_eq_abs]
      split_ifs <;> simp
  calc ∫ p : Config N × Config N,
        ((Finset.univ.filter fun i : Fin N => p.1 i ≠ p.2 i).card : ℝ) ∂κ
      = ∫ p : Config N × Config N,
          (∑ i : Fin N, (if p.1 i ≠ p.2 i then (1 : ℝ) else 0)) ∂κ := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
          have hb := Finset.sum_boole (s := (Finset.univ : Finset (Fin N)))
            (p := fun i : Fin N => p.1 i ≠ p.2 i) (R := ℝ)
          simpa using hb.symm
    _ = ∑ i : Fin N, ∫ p : Config N × Config N,
          (if p.1 i ≠ p.2 i then (1 : ℝ) else 0) ∂κ :=
          integral_finsetSum _ hgi_int_all
    _ = ∑ _i : Fin N, κ₁.real {r : Phase × Phase | r.1 ≠ r.2} := by
          refine Finset.sum_congr rfl fun i _ => hint_each i
    _ ≤ ∑ _i : Fin N, (N : ℝ)⁻¹ := by
          refine Finset.sum_le_sum fun i _ => hκ₁_real
    _ ≤ 1 := hscalar

/-- **(M1) Static Gaussian/mixture coupling.** For every `N`, there is a
probability measure on `Config N × Config N` with marginals the Gaussian and
mixture reference laws at time `s`, under which the expected number of
differing labels is at most `1`. -/
theorem mixture_coupling_exists {T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f) {W : Phase → ℝ} {M : ℝ}
    (hW : IsReferenceMixtureDensity W M) {s : ℝ} (hτ : s ∈ profileTimeInterval T) (N : ℕ) :
    ∃ κ : Measure (Config N × Config N),
      IsProbabilityMeasure κ ∧
      Measure.map Prod.fst κ = referenceLaw f (fun _ => 0) N .gaussian s ∧
      Measure.map Prod.snd κ = referenceLaw f W N .mixture s ∧
      (∫ p : Config N × Config N,
        ((Finset.univ.filter fun i : Fin N => p.1 i ≠ p.2 i).card : ℝ) ∂κ) ≤ 1 :=
  ⟨mixtureCoupling f W N s,
    mixtureCoupling_isProbabilityMeasure hbase hW hτ N,
    mixtureCoupling_fst hbase hW hτ N,
    mixtureCoupling_snd hbase hW hτ N,
    mixtureCoupling_count_integral_le hbase hW hτ N⟩

/-! ## Pointwise estimates for the empirical vector difference (M2) -/

/-- The one-particle test vector is bounded by `sqrt l * A` when each
`φ a` is `C_b`-bounded by `A`. -/
lemma norm_testVec_le {l : ℕ} (φ : Fin l → Phase → ℝ) {C3 m : ℝ}
    (hCb : ∀ a : Fin l, IsCbBound 3 (φ a) (C3 * m ^ 6)) (z : Phase) :
    ‖testVec φ z‖ ≤ Real.sqrt (l : ℝ) * (C3 * m ^ 6) := by
  classical
  have hsquare : ‖testVec φ z‖ ^ 2 = ∑ a : Fin l, (φ a z) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [testVec, WithLp.ofLp_toLp]
  rcases Nat.eq_zero_or_pos l with hl | hl
  · subst hl
    have hzero : ‖testVec φ z‖ = 0 := by
      have : ‖testVec φ z‖ ^ 2 = 0 := by simp [hsquare]
      exact sq_eq_zero_iff.mp this
    rw [hzero]
    simp
  · have hA0 : 0 ≤ C3 * m ^ 6 := by
      have := cbBound_nonneg (hCb ⟨0, hl⟩)
      exact this
    have hsq_le : ‖testVec φ z‖ ^ 2 ≤ (l : ℝ) * (C3 * m ^ 6) ^ 2 := by
      rw [hsquare]
      calc ∑ a : Fin l, (φ a z) ^ 2 ≤ ∑ _a : Fin l, (C3 * m ^ 6) ^ 2 := by
            refine Finset.sum_le_sum fun a _ => ?_
            have hb := (hCb a).bound 0 (Nat.zero_le 3) z
            have hb' : |φ a z| ≤ C3 * m ^ 6 := by
              simpa [iteratedFDeriv_zero_eq_comp, Real.norm_eq_abs] using hb
            have hsq := sq_le_sq' (neg_abs_le (φ a z)) (le_abs_self (φ a z))
            nlinarith [abs_le.mp hb']
        _ = (l : ℝ) * (C3 * m ^ 6) ^ 2 := by simp
    have hnorm_sq : ‖testVec φ z‖ = Real.sqrt (‖testVec φ z‖ ^ 2) :=
      (Real.sqrt_sq (norm_nonneg _)).symm
    rw [hnorm_sq]
    calc Real.sqrt (‖testVec φ z‖ ^ 2)
        ≤ Real.sqrt ((l : ℝ) * (C3 * m ^ 6) ^ 2) := Real.sqrt_le_sqrt hsq_le
      _ = Real.sqrt (l : ℝ) * (C3 * m ^ 6) := by
            rw [Real.sqrt_mul (Nat.cast_nonneg l),
              Real.sqrt_sq (by positivity : (0 : ℝ) ≤ C3 * m ^ 6)]

/-- **(M2) Pointwise vector difference bound.** If only `#{i : Zᵢ ≠ Z'ᵢ}`
labels differ then the empirical vectors differ by at most
`2 √l (C3 m⁶) N^{-1/2}` times that number. -/
lemma norm_gaussPLVectorX_sub_le {T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedPropagatorData 2 T f) {l N : ℕ} {τ : ℝ}
    (φ : Fin l → Phase → ℝ) {C3 m : ℝ}
    (hCb : ∀ a : Fin l, IsCbBound 3 (φ a) (C3 * m ^ 6))
    (Z Z' : Config N) :
    ‖WithLp.toLp 2 (gaussPLVectorX D.Φ τ φ Z) -
        WithLp.toLp 2 (gaussPLVectorX D.Φ τ φ Z')‖ ≤
      2 * Real.sqrt (l : ℝ) * (C3 * m ^ 6) * (N : ℝ) ^ (-(1 / 2 : ℝ)) *
        ((Finset.univ.filter fun i : Fin N => Z i ≠ Z' i).card : ℝ) := by
  classical
  let v : Phase → EuclideanSpace ℝ (Fin l) := fun z => testVec φ (D.Φ 0 τ z)
  let A : ℝ := C3 * m ^ 6
  have hX : ∀ Z : Config N, WithLp.toLp 2 (gaussPLVectorX D.Φ τ φ Z) =
      (N : ℝ) ^ (-(1 / 2 : ℝ)) • ∑ i : Fin N, v (Z i) := by
    intro Z
    apply WithLp.ofLp_injective
    funext a
    rw [WithLp.ofLp_toLp]
    change empiricalField (fun z : Phase => φ a (D.Φ 0 τ z)) Z = _
    rw [empiricalField_eq_sum]
    simp [v, testVec, Finset.sum_apply, smul_eq_mul]
  have hsum_eq : (∑ i : Fin N, (v (Z i) - v (Z' i))) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin N => Z i ≠ Z' i), (v (Z i) - v (Z' i)) := by
    symm
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : Z i ≠ Z' i
    · simp [hi]
    · have heq : Z i = Z' i := not_not.mp hi
      simp [heq]
  have hsub : (N : ℝ) ^ (-(1 / 2 : ℝ)) • ∑ i : Fin N, v (Z i) -
      (N : ℝ) ^ (-(1 / 2 : ℝ)) • ∑ i : Fin N, v (Z' i) =
      (N : ℝ) ^ (-(1 / 2 : ℝ)) •
        ∑ i ∈ Finset.univ.filter (fun i : Fin N => Z i ≠ Z' i), (v (Z i) - v (Z' i)) := by
    rw [← smul_sub, ← Finset.sum_sub_distrib, hsum_eq]
  have hNnn : 0 ≤ (N : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg N) _
  rw [hX Z, hX Z', hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hNnn]
  have hnorm_sum : ‖∑ i ∈ Finset.univ.filter (fun i : Fin N => Z i ≠ Z' i),
        (v (Z i) - v (Z' i))‖ ≤
      2 * Real.sqrt (l : ℝ) * A *
        (((Finset.univ.filter fun i : Fin N => Z i ≠ Z' i).card : ℕ) : ℝ) := by
    calc ‖∑ i ∈ Finset.univ.filter (fun i : Fin N => Z i ≠ Z' i), (v (Z i) - v (Z' i))‖
        ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin N => Z i ≠ Z' i), ‖v (Z i) - v (Z' i)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin N => Z i ≠ Z' i),
            (‖v (Z i)‖ + ‖v (Z' i)‖) := by
          refine Finset.sum_le_sum fun i _ => norm_sub_le _ _
      _ ≤ ∑ _i ∈ Finset.univ.filter (fun i : Fin N => Z i ≠ Z' i),
            (2 * (Real.sqrt (l : ℝ) * A)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have h1 := norm_testVec_le φ hCb (D.Φ 0 τ (Z i))
          have h2 := norm_testVec_le φ hCb (D.Φ 0 τ (Z' i))
          dsimp [v, A] at h1 h2 ⊢
          linarith
      _ = (((Finset.univ.filter fun i : Fin N => Z i ≠ Z' i).card : ℕ) : ℝ) *
            (2 * (Real.sqrt (l : ℝ) * A)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = 2 * Real.sqrt (l : ℝ) * A *
            (((Finset.univ.filter fun i : Fin N => Z i ≠ Z' i).card : ℕ) : ℝ) := by ring
  calc (N : ℝ) ^ (-(1 / 2 : ℝ)) *
        ‖∑ i ∈ Finset.univ.filter (fun i : Fin N => Z i ≠ Z' i), (v (Z i) - v (Z' i))‖
      ≤ (N : ℝ) ^ (-(1 / 2 : ℝ)) *
          (2 * Real.sqrt (l : ℝ) * A *
            (((Finset.univ.filter fun i : Fin N => Z i ≠ Z' i).card : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hnorm_sum hNnn
    _ = 2 * Real.sqrt (l : ℝ) * A * (N : ℝ) ^ (-(1 / 2 : ℝ)) *
          (((Finset.univ.filter fun i : Fin N => Z i ≠ Z' i).card : ℕ) : ℝ) := by ring

/-- **(M2) Markov bound under the coupling** on the event that the two
empirical vectors are `ρ`-separated. -/
lemma measureReal_coupling_norm_diff_gt_le {T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f) (D : LinearisedPropagatorData 2 T f)
    {W : Phase → ℝ} {M : ℝ} (hW : IsReferenceMixtureDensity W M)
    {s : ℝ} (hτ : s ∈ profileTimeInterval T) {N : ℕ}
    {l : ℕ} (φ : Fin l → Phase → ℝ)
    (hφ : ∀ a : Fin l, IsCentredTest (vlasovMeasure f 0) (φ a))
    {C3 C6 mN ρ : ℝ} (hC3 : 0 ≤ C3) (_hC6 : 0 ≤ C6) (hm1 : 1 ≤ mN)
    (hCb : ∀ a : Fin l, IsCbBound 3 (φ a) (C3 * mN ^ 6))
    (_hl : (l : ℝ) ≤ C6 * mN ^ 6) (hρ : 0 < ρ) :
    (mixtureCoupling f W N s).real
        {p : Config N × Config N |
          ρ < ‖WithLp.toLp 2 (gaussPLVectorX D.Φ s φ p.1) -
            WithLp.toLp 2 (gaussPLVectorX D.Φ s φ p.2)‖} ≤
      (2 * Real.sqrt (l : ℝ) * (C3 * mN ^ 6) * (N : ℝ) ^ (-(1 / 2 : ℝ))) / ρ := by
  classical
  haveI hκprob : IsProbabilityMeasure (mixtureCoupling f W N s) :=
    mixtureCoupling_isProbabilityMeasure hbase hW hτ N
  let κ := mixtureCoupling f W N s
  let B : ℝ := 2 * Real.sqrt (l : ℝ) * (C3 * mN ^ 6) * (N : ℝ) ^ (-(1 / 2 : ℝ))
  have hA0 : 0 ≤ C3 * mN ^ 6 := by
    have hA0' : 0 ≤ C3 * mN ^ 6 := mul_nonneg hC3 (by positivity)
    exact hA0'
  have hB0 : 0 ≤ B := by
    dsimp [B]
    have hsqrt : 0 ≤ Real.sqrt (l : ℝ) := Real.sqrt_nonneg _
    have hN : 0 ≤ (N : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg N) _
    positivity
  let g : Config N × Config N → ℝ := fun p =>
    ‖WithLp.toLp 2 (gaussPLVectorX D.Φ s φ p.1) -
      WithLp.toLp 2 (gaussPLVectorX D.Φ s φ p.2)‖
  let cnt : Config N × Config N → ℝ := fun p =>
    ((Finset.univ.filter fun i : Fin N => p.1 i ≠ p.2 i).card : ℝ)
  have hXmeas : Measurable (fun Z : Config N => gaussPLVectorX D.Φ s φ Z) :=
    measurable_gaussPLVectorX_any D hτ N φ hφ
  have htoLp_cont : Continuous (fun x : Fin l → ℝ => WithLp.toLp 2 x) :=
    PiLp.continuous_toLp 2 (fun _ : Fin l => ℝ)
  have hg_meas : Measurable g := by
    have h1 : Measurable (fun Z : Config N => WithLp.toLp 2 (gaussPLVectorX D.Φ s φ Z)) :=
      htoLp_cont.measurable.comp hXmeas
    exact (h1.comp measurable_fst).sub (h1.comp measurable_snd) |>.norm
  have hcnt_meas : Measurable cnt := by
    have hSmeas : MeasurableSet {r : Phase × Phase | r.1 ≠ r.2} := by
      have hc : IsClosed {r : Phase × Phase | r.1 = r.2} :=
        isClosed_eq continuous_fst continuous_snd
      exact hc.isOpen_compl.measurableSet
    -- use a finite sum of indicators
    have hcard : ∀ p : Config N × Config N, cnt p =
        ∑ i : Fin N, (if p.1 i ≠ p.2 i then (1 : ℝ) else 0) := by
      intro p
      have hb := Finset.sum_boole (s := (Finset.univ : Finset (Fin N)))
        (p := fun i : Fin N => p.1 i ≠ p.2 i) (R := ℝ)
      simpa [cnt] using hb.symm
    have hsum_meas : Measurable (fun p : Config N × Config N =>
        ∑ i : Fin N, (if p.1 i ≠ p.2 i then (1 : ℝ) else 0)) := by
      refine Finset.measurable_sum _ fun i _ => ?_
      have himeas : MeasurableSet {p : Config N × Config N | p.1 i ≠ p.2 i} := by
        have hpre : {p : Config N × Config N | p.1 i ≠ p.2 i} =
            (fun p : Config N × Config N => ((p.1) i, (p.2) i)) ⁻¹'
              {r : Phase × Phase | r.1 ≠ r.2} := rfl
        rw [hpre]
        exact hSmeas.preimage (Measurable.prodMk ((measurable_pi_apply i).comp measurable_fst)
          ((measurable_pi_apply i).comp measurable_snd))
      exact Measurable.ite himeas measurable_const measurable_const
    have hfun : cnt = fun p => ∑ i : Fin N, (if p.1 i ≠ p.2 i then (1 : ℝ) else 0) :=
      funext hcard
    rw [hfun]
    exact hsum_meas
  have hg_le : ∀ p : Config N × Config N, g p ≤ B * cnt p := by
    intro p
    exact norm_gaussPLVectorX_sub_le D (τ := s) φ hCb p.1 p.2
  have hg_int : Integrable g κ := by
    refine Integrable.of_bound hg_meas.aestronglyMeasurable (B * (N : ℝ)) ?_
    filter_upwards with p
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    refine (hg_le p).trans ?_
    have hcntle : cnt p ≤ (N : ℝ) := by
      dsimp [cnt]
      have hcardle : ((Finset.univ.filter fun i : Fin N => p.1 i ≠ p.2 i).card : ℕ) ≤ N := by
        calc _ ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_le_card (Finset.filter_subset _ _)
          _ = N := by simp
      exact_mod_cast hcardle
    have hBnn := hB0
    nlinarith [hcntle]
  have hcnt_int : Integrable cnt κ := by
    refine Integrable.of_bound hcnt_meas.aestronglyMeasurable (N : ℝ) ?_
    filter_upwards with p
    rw [Real.norm_eq_abs]
    have hcnt0 : 0 ≤ cnt p := by dsimp [cnt]; positivity
    rw [abs_of_nonneg hcnt0]
    have hcardle : ((Finset.univ.filter fun i : Fin N => p.1 i ≠ p.2 i).card : ℕ) ≤ N := by
      calc _ ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = N := by simp
    dsimp [cnt]
    exact_mod_cast hcardle
  have hg_int_le : (∫ p, g p ∂κ) ≤ B := by
    have h1 : (∫ p, g p ∂κ) ≤ ∫ p, B * cnt p ∂κ :=
      integral_mono hg_int (hcnt_int.const_mul B) hg_le
    have h2 : (∫ p, B * cnt p ∂κ) = B * (∫ p, cnt p ∂κ) := integral_const_mul B cnt
    have h3 : (∫ p, cnt p ∂κ) ≤ 1 := mixtureCoupling_count_integral_le hbase hW hτ N
    rw [h2] at h1
    have := mul_le_mul_of_nonneg_left h3 hB0
    simpa using le_trans h1 this
  have hmark : κ.real {p : Config N × Config N | ρ < g p} ≤ (∫ p, g p ∂κ) / ρ :=
    markov_strict_le (μ := κ) (g := g) (hg0 := fun p => norm_nonneg _) hg_int hρ
  have hset : {p : Config N × Config N |
        ρ < ‖WithLp.toLp 2 (gaussPLVectorX D.Φ s φ p.1) -
          WithLp.toLp 2 (gaussPLVectorX D.Φ s φ p.2)‖} =
      {p : Config N × Config N | ρ < g p} := by
    ext p
    rfl
  rw [hset]
  exact hmark.trans (div_le_div_of_nonneg_right hg_int_le hρ.le)

lemma gaussPLXPolyConst_nonneg' {C3 C6 : ℝ} (hC6 : 0 ≤ C6) :
    0 ≤ PathLossMixture.gaussPLXPolyConst C3 C6 := by
  unfold PathLossMixture.gaussPLXPolyConst
  have h1 : 0 ≤ C6 * C3 ^ 2 := mul_nonneg hC6 (sq_nonneg C3)
  exact pow_nonneg (by linarith) 3

/-- **(M2) Gaussian second moment.** Under the Gaussian reference law at
time `τ`, the squared Euclidean norm of the empirical vector `X` has
expectation at most `gaussPLXPolyConst C3 C6 * mN ^ 18`. -/
lemma integral_norm_sq_gaussPLVectorX_le {T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedPropagatorData 2 T f)
    [IsProbabilityMeasure (vlasovMeasure f 0)]
    {l : ℕ} {τ : ℝ} (hτ : τ ∈ profileTimeInterval T)
    (φ : Fin l → Phase → ℝ) (hφ : ∀ a : Fin l, IsCentredTest (vlasovMeasure f 0) (φ a))
    (horth : Orthonormal ℝ
      (fun a : Fin l => centredTestClass (vlasovMeasure f 0) (φ a) (hφ a)))
    {C3 C6 mN : ℝ} (hC3 : 0 ≤ C3) (hC6 : 0 ≤ C6) (hm1 : 1 ≤ mN)
    (hCb : ∀ a : Fin l, IsCbBound 3 (φ a) (C3 * mN ^ 6))
    (hl : (l : ℝ) ≤ C6 * mN ^ 6) (N : ℕ) :
    Integrable (fun Z : Config N =>
        ‖WithLp.toLp 2 (gaussPLVectorX D.Φ τ φ Z)‖ ^ 2)
        (referenceLaw f (fun _ => 0) N .gaussian τ) ∧
    (∫ Z : Config N, ‖WithLp.toLp 2 (gaussPLVectorX D.Φ τ φ Z)‖ ^ 2 ∂
        (referenceLaw f (fun _ => 0) N .gaussian τ)) ≤
      PathLossMixture.gaussPLXPolyConst C3 C6 * mN ^ 18 := by
  classical
  let G : Measure (Config N) := referenceLaw f (fun _ => 0) N .gaussian τ
  cases N with
  | zero =>
      have hzero : ∀ Z : Config 0,
          ‖WithLp.toLp 2 (gaussPLVectorX D.Φ τ φ Z)‖ ^ 2 = 0 := by
        intro Z
        have hX0 : gaussPLVectorX D.Φ τ φ Z = fun _ : Fin l => (0 : ℝ) := by
          funext a
          simp [gaussPLVectorX, pulledBackEmpiricalField, empiricalField]
        rw [hX0]
        have h0 : WithLp.toLp 2 (fun _ : Fin l => (0 : ℝ)) = 0 := by
          ext a
          simp
        rw [h0]
        simp
      have hfun : (fun Z : Config 0 =>
          ‖WithLp.toLp 2 (gaussPLVectorX D.Φ τ φ Z)‖ ^ 2) = fun _ => (0 : ℝ) :=
        funext hzero
      constructor
      · simp only [hfun]
        exact integrable_zero _ _ _
      · simp only [hfun, integral_zero]
        exact mul_nonneg (gaussPLXPolyConst_nonneg' hC6)
          (pow_nonneg (by linarith : (0 : ℝ) ≤ mN) 18)
  | succ n =>
      let s : ℝ := (Real.sqrt (((n + 1 : ℕ) : ℝ)))⁻¹
      let μZ : Measure (PathLossMixture.Euc l) := gaussPLXLaw f φ
      let X : Config (n + 1) → PathLossMixture.Euc l :=
        fun Z => WithLp.toLp 2 (gaussPLVectorX D.Φ τ φ Z)
      let SM : (Fin (n + 1) → PathLossMixture.Euc l) → PathLossMixture.Euc l :=
        fun x => PathLossMixture.sumNorm_v3 n s x
      have hX_meas : Measurable X :=
        (PiLp.continuous_toLp 2 (fun _ : Fin l => ℝ)).measurable.comp
          (measurable_gaussPLVectorX_any D hτ (n + 1) φ hφ)
      have hSM_cont : Continuous SM := by
        unfold SM PathLossMixture.sumNorm_v3
        fun_prop
      have hSM_meas : Measurable SM := hSM_cont.measurable
      have hlaw : Measure.map X (referenceLaw f (fun _ => 0) (n + 1) .gaussian τ) =
          Measure.map SM (Measure.pi (fun _ : Fin (n + 1) => μZ)) := by
        simpa [X, SM, s, μZ, gaussPLXLaw] using gaussPLVectorX_law_succ (D := D) (τ := τ) hτ n φ hφ
      have hlawG : Measure.map X G = Measure.map SM (Measure.pi (fun _ : Fin (n + 1) => μZ)) := by
        simpa [G] using hlaw
      have hmom := PathLossMixture.gaussPLXLaw_poly_moments (f := f) (φ := φ) hφ horth
        (C3 := C3) (C6 := C6) (m := mN) hC3 hC6 hm1 hCb hl
      rcases hmom with ⟨hint2Z, hint4Z, hint6Z, hb2Z, hb4Z, hb6Z⟩
      haveI hμZprob : IsProbabilityMeasure μZ := by
        dsimp [μZ, gaussPLXLaw]
        exact (Measure.isProbabilityMeasure_map_iff
          (measurable_testVec φ hφ).aemeasurable).2 inferInstance
      let Xi : Fin (n + 1) → (Fin (n + 1) → PathLossMixture.Euc l) →
          PathLossMixture.Euc l := fun i x => x i
      have hXi_meas : ∀ i, Measurable (Xi i) := fun i => measurable_pi_apply i
      have hXi_center : ∀ i : Fin (n + 1),
          (∫ x : Fin (n + 1) → PathLossMixture.Euc l, Xi i x
            ∂(Measure.pi fun _ : Fin (n + 1) => μZ)) = 0 := by
        intro i
        have h1 := MeasureTheory.integral_comp_eval
          (μ := fun _ : Fin (n + 1) => μZ) (i := i)
          (f := fun z : PathLossMixture.Euc l => z) aestronglyMeasurable_id
        change (∫ x : Fin (n + 1) → PathLossMixture.Euc l, x i
            ∂(Measure.pi fun _ : Fin (n + 1) => μZ)) = 0
        rw [h1]
        exact gaussPLXLaw_mean_zero φ hφ
      have hXi_int2 : ∀ i : Fin (n + 1),
          Integrable (fun x : Fin (n + 1) → PathLossMixture.Euc l => ‖Xi i x‖ ^ 2)
            (Measure.pi fun _ : Fin (n + 1) => μZ) := by
        intro i
        exact MeasureTheory.integrable_comp_eval
          (μ := fun _ : Fin (n + 1) => μZ) (i := i)
          (f := fun z : PathLossMixture.Euc l => ‖z‖ ^ 2) hint2Z
      have hsum2 := PathLossMixture.second_moment_sum
        (P := Measure.pi fun _ : Fin (n + 1) => μZ) Xi
        (PathLossMixture.indepFun_pi_coord (fun _ : Fin (n + 1) => μZ))
        hXi_meas hXi_center hXi_int2 Finset.univ
      have hsum2_val : (∫ x : Fin (n + 1) → PathLossMixture.Euc l,
            ‖∑ i : Fin (n + 1), x i‖ ^ 2 ∂(Measure.pi fun _ : Fin (n + 1) => μZ)) =
          ((n + 1 : ℕ) : ℝ) * (∫ z : PathLossMixture.Euc l, ‖z‖ ^ 2 ∂μZ) := by
        have hfun : (fun x : Fin (n + 1) → PathLossMixture.Euc l =>
            ‖∑ i : Fin (n + 1), x i‖ ^ 2) =
            fun x => ‖∑ i ∈ Finset.univ, Xi i x‖ ^ 2 := by
          funext x
          simp [Xi]
        rw [hfun, hsum2]
        have hEach : ∀ i : Fin (n + 1),
            (∫ x : Fin (n + 1) → PathLossMixture.Euc l, ‖Xi i x‖ ^ 2
              ∂(Measure.pi fun _ : Fin (n + 1) => μZ)) =
            ∫ z : PathLossMixture.Euc l, ‖z‖ ^ 2 ∂μZ := by
          intro i
          exact MeasureTheory.integral_comp_eval
            (μ := fun _ : Fin (n + 1) => μZ) (i := i)
            (f := fun z : PathLossMixture.Euc l => ‖z‖ ^ 2)
            (by fun_prop : AEStronglyMeasurable
              (fun z : PathLossMixture.Euc l => ‖z‖ ^ 2) μZ)
        rw [Finset.sum_congr rfl (fun i _ => hEach i)]
        simp
      have hSM_val : (∫ x : Fin (n + 1) → PathLossMixture.Euc l,
            ‖SM x‖ ^ 2 ∂(Measure.pi fun _ : Fin (n + 1) => μZ)) =
          ∫ z : PathLossMixture.Euc l, ‖z‖ ^ 2 ∂μZ := by
        have hfun : (fun x : Fin (n + 1) → PathLossMixture.Euc l => ‖SM x‖ ^ 2) =
            fun x => s ^ 2 * ‖∑ i : Fin (n + 1), x i‖ ^ 2 := by
          funext x
          simp [SM, PathLossMixture.sumNorm_v3, norm_smul, mul_pow, sq_abs]
        rw [hfun, integral_const_mul, hsum2_val]
        have hs2 : s ^ 2 = ((n + 1 : ℕ) : ℝ)⁻¹ := by
          dsimp [s]
          rw [inv_pow, Real.sq_sqrt (by positivity)]
        rw [hs2]
        have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp
      have hG_eq : (∫ Z : Config (n + 1), ‖X Z‖ ^ 2 ∂G) =
          ∫ x : Fin (n + 1) → PathLossMixture.Euc l,
            ‖SM x‖ ^ 2 ∂(Measure.pi fun _ : Fin (n + 1) => μZ) := by
        have h1 := MeasureTheory.integral_map (μ := G) (φ := X)
          (f := fun y : PathLossMixture.Euc l => ‖y‖ ^ 2)
          hX_meas.aemeasurable (by fun_prop)
        have h2 := MeasureTheory.integral_map
          (μ := Measure.pi fun _ : Fin (n + 1) => μZ) (φ := SM)
          (f := fun y : PathLossMixture.Euc l => ‖y‖ ^ 2)
          hSM_meas.aemeasurable (by fun_prop)
        rw [hlawG] at h1
        exact h1.symm.trans h2
      have hSM_int : Integrable (fun x : Fin (n + 1) → PathLossMixture.Euc l =>
          ‖SM x‖ ^ 2) (Measure.pi fun _ : Fin (n + 1) => μZ) := by
        have h1 := PathLossMixture.integrable_norm2_sum
          (P := Measure.pi fun _ : Fin (n + 1) => μZ) Xi hXi_meas hXi_int2 Finset.univ
        have hfun : (fun x : Fin (n + 1) → PathLossMixture.Euc l => ‖SM x‖ ^ 2) =
            fun x => s ^ 2 * ‖∑ i ∈ Finset.univ, Xi i x‖ ^ 2 := by
          funext x
          simp [SM, Xi, PathLossMixture.sumNorm_v3, norm_smul, mul_pow, sq_abs]
        rw [hfun]
        exact h1.const_mul (s ^ 2)
      have hX_int : Integrable (fun Z : Config (n + 1) => ‖X Z‖ ^ 2)
          (referenceLaw f (fun _ => 0) (n + 1) .gaussian τ) := by
        have hIntMap : Integrable (fun y : PathLossMixture.Euc l => ‖y‖ ^ 2)
            (Measure.map SM (Measure.pi fun _ : Fin (n + 1) => μZ)) :=
          (integrable_map_measure
            (by fun_prop : AEStronglyMeasurable
              (fun y : PathLossMixture.Euc l => ‖y‖ ^ 2)
              (Measure.map SM (Measure.pi fun _ : Fin (n + 1) => μZ)))
            hSM_meas.aemeasurable).2 hSM_int
        rw [← hlaw] at hIntMap
        exact (integrable_map_measure
          (by fun_prop : AEStronglyMeasurable
            (fun y : PathLossMixture.Euc l => ‖y‖ ^ 2)
            (Measure.map X (referenceLaw f (fun _ => 0) (n + 1) .gaussian τ)))
          hX_meas.aemeasurable).1 hIntMap
      refine ⟨?_, ?_⟩
      · simpa [X, G] using hX_int
      · calc (∫ Z : Config (n + 1), ‖WithLp.toLp 2 (gaussPLVectorX D.Φ τ φ Z)‖ ^ 2 ∂
              referenceLaw f (fun _ => 0) (n + 1) .gaussian τ)
            = ∫ Z : Config (n + 1), ‖X Z‖ ^ 2 ∂G := rfl
          _ = ∫ x : Fin (n + 1) → PathLossMixture.Euc l,
                ‖SM x‖ ^ 2 ∂(Measure.pi fun _ : Fin (n + 1) => μZ) := hG_eq
          _ = ∫ z : PathLossMixture.Euc l, ‖z‖ ^ 2 ∂μZ := hSM_val
          _ ≤ PathLossMixture.gaussPLXPolyConst C3 C6 * mN ^ 18 := hb2Z

/-- Probability of the time-`τ` Vlasov measure from the frame pushforward. -/
lemma isProbabilityMeasure_vlasovMeasure_of_frame
    {T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : IsVlasovFrame 2 T f Φ) {τ : ℝ} (hτ : τ ∈ profileTimeInterval T)
    [IsProbabilityMeasure (vlasovMeasure f 0)] :
    IsProbabilityMeasure (vlasovMeasure f τ) := by
  constructor
  have hpres := hframe.pushes_measure_backward τ hτ
  have hmap := hpres.map_eq
  have hval : (Measure.map (Φ 0 τ) (vlasovMeasure f τ)) Set.univ = 1 := by
    rw [hmap]
    exact measure_univ
  rw [Measure.map_apply hpres.measurable MeasurableSet.univ, Set.preimage_univ] at hval
  exact hval

/-- **(M2) Markov bound for the norm of the Gaussian empirical vector.** -/
lemma measureReal_norm_gaussPLVectorX_gt_le {T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedPropagatorData 2 T f)
    [IsProbabilityMeasure (vlasovMeasure f 0)]
    {l : ℕ} {τ : ℝ} (hτ : τ ∈ profileTimeInterval T)
    (φ : Fin l → Phase → ℝ) (hφ : ∀ a : Fin l, IsCentredTest (vlasovMeasure f 0) (φ a))
    (horth : Orthonormal ℝ
      (fun a : Fin l => centredTestClass (vlasovMeasure f 0) (φ a) (hφ a)))
    {C3 C6 mN Y : ℝ} (hC3 : 0 ≤ C3) (hC6 : 0 ≤ C6) (hm1 : 1 ≤ mN)
    (hCb : ∀ a : Fin l, IsCbBound 3 (φ a) (C3 * mN ^ 6))
    (hl : (l : ℝ) ≤ C6 * mN ^ 6) (hY : 0 < Y) (N : ℕ) :
    (referenceLaw f (fun _ => 0) N .gaussian τ).real
        {Z : Config N | Y < ‖WithLp.toLp 2 (gaussPLVectorX D.Φ τ φ Z)‖} ≤
      (PathLossMixture.gaussPLXPolyConst C3 C6 * mN ^ 18) / Y ^ 2 := by
  classical
  haveI hτprob : IsProbabilityMeasure (vlasovMeasure f τ) :=
    isProbabilityMeasure_vlasovMeasure_of_frame D.frame hτ
  haveI hGprob : IsProbabilityMeasure
      (referenceLaw f (fun _ => 0) N .gaussian τ) := by
    change IsProbabilityMeasure (Measure.pi (fun _ : Fin N => vlasovMeasure f τ))
    infer_instance
  obtain ⟨hint, hbound⟩ :=
    integral_norm_sq_gaussPLVectorX_le D hτ φ hφ horth hC3 hC6 hm1 hCb hl N
  have hmark := markov_strict_le (μ := referenceLaw f (fun _ => 0) N .gaussian τ)
    (g := fun Z : Config N => ‖WithLp.toLp 2 (gaussPLVectorX D.Φ τ φ Z)‖ ^ 2)
    (hg0 := fun Z => sq_nonneg _) hint (ε := Y ^ 2) (sq_pos_of_pos hY)
  have hsub : {Z : Config N | Y < ‖WithLp.toLp 2 (gaussPLVectorX D.Φ τ φ Z)‖} ⊆
      {Z : Config N | Y ^ 2 < ‖WithLp.toLp 2 (gaussPLVectorX D.Φ τ φ Z)‖ ^ 2} := by
    intro Z hZ
    change Y < ‖WithLp.toLp 2 (gaussPLVectorX D.Φ τ φ Z)‖ at hZ
    change Y ^ 2 < ‖WithLp.toLp 2 (gaussPLVectorX D.Φ τ φ Z)‖ ^ 2
    have hnormpos : 0 < ‖WithLp.toLp 2 (gaussPLVectorX D.Φ τ φ Z)‖ := lt_trans hY hZ
    calc Y ^ 2 = Y * Y := by ring
      _ < ‖WithLp.toLp 2 (gaussPLVectorX D.Φ τ φ Z)‖ * Y :=
          mul_lt_mul_of_pos_right hZ hY
      _ < ‖WithLp.toLp 2 (gaussPLVectorX D.Φ τ φ Z)‖ *
            ‖WithLp.toLp 2 (gaussPLVectorX D.Φ τ φ Z)‖ :=
          mul_lt_mul_of_pos_left hZ hnormpos
      _ = ‖WithLp.toLp 2 (gaussPLVectorX D.Φ τ φ Z)‖ ^ 2 := by ring
  exact le_trans (measureReal_mono hsub) (le_trans hmark
    (div_le_div_of_nonneg_right hbound (sq_nonneg Y)))

end

end RieszChaos
