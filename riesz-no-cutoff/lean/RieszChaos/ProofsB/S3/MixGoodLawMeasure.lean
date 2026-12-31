module

public import RieszChaos.ProofsB.S3.MixGoodLawDecay
public import RieszChaos.ProofsB.S3.GoodBias

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal

namespace RieszChaos.ProofsB.MixAdapters

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB

/-! ## The mixture law as a convex combination of one-particle laws -/

/-- The second component `h_t = G ∘ Φ_{0,t}` has total mass one. -/
lemma component_vlasovMeasure_prob {α T : ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {G : Phase → ℝ}
    (hα : IsRieszExponent α) (hflat : FlatProfile α T g)
    (hclamped : CoulombCutoff.IsTimeDepFlow
      (CoulombCutoff.vlasovField (flowClampedRieszField α T g)) Φ)
    (hGcont : Continuous G) (hGint : Integrable G)
    (hGpos : ∀ z : Phase, 0 ≤ G z)
    (hGmass : (∫ z : Phase, G z) = 1)
    (t : ℝ) :
    IsProbabilityMeasure (vlasovMeasure (mixComp G Φ) t) := by
  let q : Phase → ℝ := fun z => G (Φ 0 t z)
  have hGmeas : Measurable (fun w : Phase => ENNReal.ofReal (G w)) :=
    ENNReal.measurable_ofReal.comp hGcont.measurable
  have hmp : MeasurePreserving (fun z => Φ 0 t z)
      (volume.withDensity (fun z => ENNReal.ofReal (q z)))
      (volume.withDensity (fun w => ENNReal.ofReal (G w))) :=
    FlatM4.pr_mp_withDensity
      (FlatM4.pr_flow_measurePreserving hα hflat hclamped 0 t)
      hGmeas (fun z => rfl)
  have htgt : (volume.withDensity (fun w : Phase => ENNReal.ofReal (G w))) Set.univ = 1 := by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    rw [← ofReal_integral_eq_lintegral_ofReal hGint (Filter.Eventually.of_forall hGpos)]
    rw [hGmass]
    simp
  have hmass : (volume.withDensity (fun z : Phase => ENNReal.ofReal (q z))) Set.univ = 1 := by
    have h1 := congrArg (fun μ : Measure Phase => μ Set.univ) hmp.map_eq
    rw [Measure.map_apply hmp.measurable MeasurableSet.univ, Set.preimage_univ] at h1
    exact h1.trans htgt
  have heq : vlasovMeasure (mixComp G Φ) t =
      volume.withDensity (fun z : Phase => ENNReal.ofReal (q z)) := rfl
  rw [heq]
  exact ⟨hmass⟩

/-- The one-particle law `vlasovMeasure (F N) t` is the convex combination of
`vlasovMeasure g t` and the transported component law. -/
lemma vlasovMeasure_mixture_eq {α T : ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {F : ℕ → ℝ → Phase → ℝ} {G : Phase → ℝ}
    (hflat : FlatProfile α T g)
    (hchar : IsVlasovCharacteristicFamily α T g Φ) (hGcont : Continuous G)
    (hnonneg : ∀ t ∈ profileTimeInterval T, ∀ z : Phase, 0 ≤ g t z)
    (hGpos : ∀ z : Phase, 0 ≤ G z)
    (hF : ∀ (N : ℕ) (t : ℝ) (z : Phase), t ∈ profileTimeInterval T →
      F N t z = (1 - mixWeight N) * g t z + mixWeight N * mixComp G Φ t z) :
    ∀ (N : ℕ) {t : ℝ}, t ∈ profileTimeInterval T →
      vlasovMeasure (F N) t =
        ENNReal.ofReal (1 - mixWeight N) • vlasovMeasure g t +
          ENNReal.ofReal (mixWeight N) • vlasovMeasure (mixComp G Φ) t := by
  intro N t ht
  have ha0 : 0 ≤ 1 - mixWeight N := one_sub_mixWeight_nonneg N
  have hb0 : 0 ≤ mixWeight N := mixWeight_nonneg N
  let A : Phase → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (1 - mixWeight N) * ENNReal.ofReal (g t z)
  let B : Phase → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (mixWeight N) * ENNReal.ofReal (mixComp G Φ t z)
  have hgt : Measurable (g t) := (hflat.schwartz.contDiff t ht).continuous.measurable
  have hht : Measurable (fun z : Phase => mixComp G Φ t z) :=
    mixComp_measurable hchar hGcont ht
  have hAmeas : Measurable A :=
    measurable_const.mul (ENNReal.measurable_ofReal.comp hgt)
  have hBmeas : Measurable B :=
    measurable_const.mul (ENNReal.measurable_ofReal.comp hht)
  have hfun : (fun z : Phase => ENNReal.ofReal (F N t z)) = A + B := by
    funext z
    rw [hF N t z ht]
    have hg0 := hnonneg t ht z
    have hh0 : 0 ≤ mixComp G Φ t z := hGpos (Φ 0 t z)
    rw [ENNReal.ofReal_add (mul_nonneg ha0 hg0) (mul_nonneg hb0 hh0),
      ENNReal.ofReal_mul ha0, ENNReal.ofReal_mul hb0]
    rfl
  have hAeq : A = ENNReal.ofReal (1 - mixWeight N) •
      (fun z : Phase => ENNReal.ofReal (g t z)) := by
    funext z; simp [A, Pi.smul_apply, smul_eq_mul]
  have hBeq : B = ENNReal.ofReal (mixWeight N) •
      (fun z : Phase => ENNReal.ofReal (mixComp G Φ t z)) := by
    funext z; simp [B, Pi.smul_apply, smul_eq_mul]
  have hfirst : (volume : Measure Phase).withDensity A =
      ENNReal.ofReal (1 - mixWeight N) • vlasovMeasure g t := by
    rw [hAeq]
    exact withDensity_smul (μ := (volume : Measure Phase)) _
      (ENNReal.measurable_ofReal.comp hgt)
  have hsecond : (volume : Measure Phase).withDensity B =
      ENNReal.ofReal (mixWeight N) • vlasovMeasure (mixComp G Φ) t := by
    rw [hBeq]
    exact withDensity_smul (μ := (volume : Measure Phase)) _
      (ENNReal.measurable_ofReal.comp hht)
  unfold vlasovMeasure
  rw [hfun, withDensity_add_left hAmeas B, hfirst, hsecond]
  rfl

/-- Integrals against the mixture law decompose into the convex combination
of the integrals against `g` and against the transported component. -/
lemma integral_vlasovMeasure_mixture {α T : ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {F : ℕ → ℝ → Phase → ℝ} {G : Phase → ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hflat : FlatProfile α T g)
    (hchar : IsVlasovCharacteristicFamily α T g Φ) (hGcont : Continuous G)
    (hnonneg : ∀ t ∈ profileTimeInterval T, ∀ z : Phase, 0 ≤ g t z)
    (hGpos : ∀ z : Phase, 0 ≤ G z)
    (hF : ∀ (N : ℕ) (t : ℝ) (z : Phase), t ∈ profileTimeInterval T →
      F N t z = (1 - mixWeight N) * g t z + mixWeight N * mixComp G Φ t z)
    (N : ℕ) {t : ℝ} (ht : t ∈ profileTimeInterval T) (φ : Phase → E)
    (hintg : Integrable φ (vlasovMeasure g t))
    (hinth : Integrable φ (vlasovMeasure (mixComp G Φ) t)) :
    ∫ z, φ z ∂(vlasovMeasure (F N) t) =
      (1 - mixWeight N) • ∫ z, φ z ∂(vlasovMeasure g t) +
        mixWeight N • ∫ z, φ z ∂(vlasovMeasure (mixComp G Φ) t) := by
  rw [vlasovMeasure_mixture_eq hflat hchar hGcont hnonneg hGpos hF N ht]
  have h40 : Integrable φ (ENNReal.ofReal (1 - mixWeight N) • vlasovMeasure g t) :=
    hintg.smul_measure ENNReal.ofReal_ne_top
  have h41 : Integrable φ
      (ENNReal.ofReal (mixWeight N) • vlasovMeasure (mixComp G Φ) t) :=
    hinth.smul_measure ENNReal.ofReal_ne_top
  rw [integral_add_measure h40 h41, integral_smul_measure, integral_smul_measure]
  rw [ENNReal.toReal_ofReal (one_sub_mixWeight_nonneg N),
    ENNReal.toReal_ofReal (mixWeight_nonneg N)]

/-- A bounded function has integral at most its sup against a probability
measure. -/
lemma norm_integral_le_of_norm_le_prob {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {φ : Ω → E} (hint : Integrable φ μ) {B : ℝ} (hbound : ∀ z, ‖φ z‖ ≤ B) :
    ‖∫ z, φ z ∂μ‖ ≤ B := by
  calc ‖∫ z, φ z ∂μ‖ ≤ ∫ z, ‖φ z‖ ∂μ := norm_integral_le_integral_norm φ
    _ ≤ ∫ _ : Ω, B ∂μ := integral_mono hint.norm (integrable_const B) hbound
    _ = B := by
        rw [integral_const]
        simp [Measure.real, measure_univ]

/-- Centring mean-shift: for a function bounded by `B`, the mean under the
mixture law differs from the mean under `g` by at most `2 η_N B`. -/
lemma integral_mixture_sub_norm_le {α T : ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {F : ℕ → ℝ → Phase → ℝ} {G : Phase → ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hflat : FlatProfile α T g)
    (hchar : IsVlasovCharacteristicFamily α T g Φ) (hGcont : Continuous G)
    (hnonneg : ∀ t ∈ profileTimeInterval T, ∀ z : Phase, 0 ≤ g t z)
    (hGpos : ∀ z : Phase, 0 ≤ G z)
    (hF : ∀ (N : ℕ) (t : ℝ) (z : Phase), t ∈ profileTimeInterval T →
      F N t z = (1 - mixWeight N) * g t z + mixWeight N * mixComp G Φ t z)
    (N : ℕ) {t : ℝ} (ht : t ∈ profileTimeInterval T)
    (hprob_g : IsProbabilityMeasure (vlasovMeasure g t))
    (hprob_h : IsProbabilityMeasure (vlasovMeasure (mixComp G Φ) t))
    (φ : Phase → E) (hintg : Integrable φ (vlasovMeasure g t))
    (hinth : Integrable φ (vlasovMeasure (mixComp G Φ) t))
    {B : ℝ} (hbound : ∀ z, ‖φ z‖ ≤ B) :
    ‖∫ z, φ z ∂(vlasovMeasure (F N) t) - ∫ z, φ z ∂(vlasovMeasure g t)‖ ≤
      2 * mixWeight N * B := by
  let Ig : E := ∫ z, φ z ∂(vlasovMeasure g t)
  let Ih : E := ∫ z, φ z ∂(vlasovMeasure (mixComp G Φ) t)
  have hEq : ∫ z, φ z ∂(vlasovMeasure (F N) t) - Ig =
      mixWeight N • (Ih - Ig) := by
    rw [integral_vlasovMeasure_mixture hflat hchar hGcont hnonneg hGpos hF N ht φ hintg hinth]
    dsimp [Ig, Ih]
    rw [sub_smul, one_smul, smul_sub]
    abel
  have hIg : ‖Ig‖ ≤ B := norm_integral_le_of_norm_le_prob hintg hbound
  have hIh : ‖Ih‖ ≤ B := norm_integral_le_of_norm_le_prob hinth hbound
  have hη0 : 0 ≤ mixWeight N := mixWeight_nonneg N
  calc ‖∫ z, φ z ∂(vlasovMeasure (F N) t) - ∫ z, φ z ∂(vlasovMeasure g t)‖
      = ‖mixWeight N • (Ih - Ig)‖ := by rw [hEq]
    _ = mixWeight N * ‖Ih - Ig‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hη0]
    _ ≤ mixWeight N * (‖Ih‖ + ‖Ig‖) := by
        gcongr
        exact norm_sub_le _ _
    _ ≤ mixWeight N * (B + B) := by
        gcongr
    _ = 2 * mixWeight N * B := by ring

/-! ## Transport of the mixture law along the characteristic flow -/

/-- The mixture density is transported by `Φ`: `F_N(s,z) = F_N(t, Φ_{t,s} z)`. -/
lemma mixture_density_transport {α T : ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {F : ℕ → ℝ → Phase → ℝ} {G : Phase → ℝ}
    (hflat : FlatProfile α T g) (hframe : IsVlasovFrame α T g Φ)
    (hF : ∀ (N : ℕ) (t : ℝ) (z : Phase), t ∈ profileTimeInterval T →
      F N t z = (1 - mixWeight N) * g t z + mixWeight N * mixComp G Φ t z)
    (N : ℕ) {s t : ℝ} (hs : s ∈ profileTimeInterval T)
    (ht : t ∈ profileTimeInterval T) (z : Phase) :
    F N s z = F N t (Φ t s z) := by
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hflat.hT]⟩
  have hchar := hframe.characteristics
  have hback : ∀ {u : ℝ}, u ∈ profileTimeInterval T → ∀ w : Phase,
      g u w = g 0 (Φ 0 u w) := by
    intro u hu w
    have h := RieszChaos.ProofsB.m2_flat_density_identity hflat hframe hu (Φ 0 u w)
    have hinv : Φ u 0 (Φ 0 u w) = w := by
      rw [hchar.composition u hu 0 h0 u hu w, hchar.identity u hu w]
    simpa [hinv] using h.symm
  have hcomp : Φ 0 t (Φ t s z) = Φ 0 s z :=
    hchar.composition 0 h0 t ht s hs z
  have hgs : g s z = g 0 (Φ 0 s z) := hback hs z
  have hgt : g t (Φ t s z) = g 0 (Φ 0 s z) := by
    rw [hback ht (Φ t s z), hcomp]
  have hh : mixComp G Φ s z = mixComp G Φ t (Φ t s z) := by
    simp [mixComp, hcomp]
  rw [hF N s z hs, hF N t (Φ t s z) ht, hgs, hgt, hh]

/-- The characteristic flow `Φ_{t,s}` transports the mixture law
`vlasovMeasure (F N)` from time `s` to time `t`. -/
lemma mixture_measurePreserving {α T : ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {F : ℕ → ℝ → Phase → ℝ} {G : Phase → ℝ}
    (hα : IsRieszExponent α) (hflat : FlatProfile α T g)
    (hframe : IsVlasovFrame α T g Φ)
    (hclamped : CoulombCutoff.IsTimeDepFlow
      (CoulombCutoff.vlasovField (flowClampedRieszField α T g)) Φ)
    (hGcont : Continuous G)
    (hF : ∀ (N : ℕ) (t : ℝ) (z : Phase), t ∈ profileTimeInterval T →
      F N t z = (1 - mixWeight N) * g t z + mixWeight N * mixComp G Φ t z)
    (N : ℕ) {s t : ℝ} (hs : s ∈ profileTimeInterval T)
    (ht : t ∈ profileTimeInterval T) :
    MeasurePreserving (fun z => Φ t s z) (vlasovMeasure (F N) s) (vlasovMeasure (F N) t) := by
  have hvol := FlatM4.pr_flow_measurePreserving hα hflat hclamped t s
  have hpt : Measurable (fun w : Phase => ENNReal.ofReal (F N t w)) :=
    ENNReal.measurable_ofReal.comp
      (mixture_F_measurable hflat hframe.characteristics hGcont hF N ht)
  exact FlatM4.pr_mp_withDensity (g := fun z => Φ t s z) hvol hpt
    (fun z => mixture_density_transport hflat hframe hF N hs ht z)

/-- Change of variables along the characteristic flow for the mixture law. -/
lemma mixture_integral_comp_flow_ts {α T : ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {F : ℕ → ℝ → Phase → ℝ} {G : Phase → ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hα : IsRieszExponent α) (hflat : FlatProfile α T g)
    (hframe : IsVlasovFrame α T g Φ)
    (hclamped : CoulombCutoff.IsTimeDepFlow
      (CoulombCutoff.vlasovField (flowClampedRieszField α T g)) Φ)
    (hGcont : Continuous G)
    (hF : ∀ (N : ℕ) (t : ℝ) (z : Phase), t ∈ profileTimeInterval T →
      F N t z = (1 - mixWeight N) * g t z + mixWeight N * mixComp G Φ t z)
    (N : ℕ) {s t : ℝ} (hs : s ∈ profileTimeInterval T)
    (ht : t ∈ profileTimeInterval T) {φ : Phase → E}
    (hφ : AEStronglyMeasurable φ (vlasovMeasure (F N) t)) :
    ∫ z, φ (Φ t s z) ∂(vlasovMeasure (F N) s) =
      ∫ y, φ y ∂(vlasovMeasure (F N) t) := by
  have hmp := mixture_measurePreserving hα hflat hframe hclamped hGcont
    hF N hs ht
  rw [← hmp.map_eq]
  exact (integral_map hmp.measurable.aemeasurable (by rwa [hmp.map_eq])).symm

/-! ## The flat-profile field integral identity -/

/-- For a flat profile `g`, the kernel mean against `g_t dz` is the Riesz
field. -/
lemma flat_be_E_eq {α T : ℝ} {g : ℝ → Phase → ℝ}
    (hflat : FlatProfile α T g) {t : ℝ} (ht : t ∈ profileTimeInterval T)
    (x : Pos) :
    ∫ y : Phase, rieszKernel α (x - y.1) ∂(vlasovMeasure g t) = rieszField α g t x := by
  rw [RieszChaos.ProofsB.m2_flat_vlasov_integral hflat ht]
  exact RieszChaos.ProofsB.m2_flat_riesz_fubini hflat ht x

/-- The field integral along an independent path is a time integral of the
flat-profile kernel mean. -/
lemma flat_predictionFieldIntegral_eq_time_integral {α T : ℝ}
    {g : ℝ → Phase → ℝ} {flow : IndependentVlasovFlow α T g}
    (hflat : FlatProfile α T g)
    (row : ScalesRow) (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) {s u : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hu : u ∈ Set.Icc (0 : ℝ) (signH row N)) (z : Phase) :
    predictionFieldIntegral α T g flow.Φ s u z =
      ∫ r in (0 : ℝ)..u,
        ∫ y : Phase, rieszKernel α
          (position (independentPath flow.Φ s r z) - position y)
          ∂(vlasovMeasure g (s + r)) := by
  have hh1 : signH row N ≤ 1 := signH_le_one (row := row) hrow hN
  apply intervalIntegral.integral_congr
  intro r hr
  rw [Set.uIcc_of_le hu.1] at hr
  have hr1 : r ≤ 1 := le_trans (le_trans hr.2 hu.2) hh1
  have hsu : s + r ∈ profileTimeInterval T :=
    s_add_mem_profileTimeInterval hs ⟨hr.1, hr1⟩
  dsimp only
  rw [profileRieszField_eq_of_mem (p := (s + r, position (independentPath flow.Φ s r z))) hsu]
  rw [← flat_be_E_eq hflat hsu (position (independentPath flow.Φ s r z))]
  rfl

end RieszChaos.ProofsB.MixAdapters
