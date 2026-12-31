module

public import RieszChaos.ProofsB.S3.MixGoodBasic
public import RieszChaos.ProofsB.ShellVisits

/-!
# The mixture law and its characteristic frame

The law `F N` of `CutMixture` is the convex combination of the profile law
`g` and the transport of the fixed density `G` by the flat-profile
characteristic flow.  Because the flow preserves Lebesgue measure and the
profile law is its own frame, `F N` is transported by the same flow.  This
file records the measure identity, the resulting `MixLawFrame`, and the
change-of-variables identity for integration against `vlasovMeasure (F N)`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProductSpace ENNReal BigOperators

namespace RieszChaos.ProofsB

open RieszChaos

lemma mixEta_nonneg (N : ℕ) : 0 ≤ mixEta N := by
  unfold mixEta
  exact le_min (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg N) _)

/-- The `G`-component density at time `t` along the backward flow. -/
noncomputable def mixGComp (Φ : ℝ → ℝ → Phase → Phase) (G : Phase → ℝ) :
    ℝ → Phase → ℝ :=
  fun t z => G (Φ 0 t z)

/-- The characteristic flow of the clamped flat-profile field preserves
Lebesgue volume. -/
lemma mix_volumePreserving {α T : ℝ} {g : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hflat : FlatProfile α T g)
    {Φ : ℝ → ℝ → Phase → Phase}
    (hclamped : CoulombCutoff.IsTimeDepFlow
      (CoulombCutoff.vlasovField (flowClampedRieszField α T g)) Φ)
    (t s : ℝ) : MeasurePreserving (Φ t s) (volume : Measure Phase) volume := by
  have hFG : FlatM4.pr_G α T g = flowClampedRieszField α T g := by
    funext t x
    rfl
  have hφ : CoulombCutoff.IsTimeDepFlow
      (CoulombCutoff.vlasovField (FlatM4.pr_G α T g)) Φ := by
    simpa only [← hFG] using hclamped
  exact FlatM4.pr_flow_measurePreserving hα hflat hφ t s

lemma mix_flow_backward_continuous {α T : ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame α T g Φ)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    Continuous (fun z : Phase => Φ 0 t z) := by
  have hc : ContinuousOn (fun p : ℝ × Phase => Φ 0 p.1 p.2)
      (profileTimeInterval T ×ˢ (univ : Set Phase)) :=
    hframe.characteristics.contDiffOn_backward.continuousOn
  have hmaps : MapsTo (fun z : Phase => ((t, z) : ℝ × Phase)) univ
      (profileTimeInterval T ×ˢ (univ : Set Phase)) :=
    fun z _ => ⟨ht, mem_univ _⟩
  exact continuousOn_univ.mp (hc.comp (continuous_const.prodMk continuous_id).continuousOn hmaps)

lemma mix_Gcomp_measurable {α T : ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame α T g Φ)
    {G : Phase → ℝ} (hGcont : Continuous G) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) :
    Measurable (fun z : Phase => ENNReal.ofReal (G (Φ 0 t z))) :=
  (hGcont.comp (mix_flow_backward_continuous hframe ht)).measurable.ennreal_ofReal

/-- The mixture density as a linear combination of measures. -/
lemma mix_vlasovMeasure_F_eq_add {α T : ℝ} {g : ℝ → Phase → ℝ} {G : Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {F : ℕ → ℝ → Phase → ℝ}
    (hflat : FlatProfile α T g) (hG : MixGData T g Φ F G)
    (hframe : IsVlasovFrame α T g Φ) (N : ℕ) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) :
    vlasovMeasure (F N) t =
      ENNReal.ofReal (1 - mixEta N) • vlasovMeasure g t +
        ENNReal.ofReal (mixEta N) • vlasovMeasure (mixGComp Φ G) t := by
  let c : ℝ := 1 - mixEta N
  let d : ℝ := mixEta N
  have hc0 : 0 ≤ c := le_of_lt (one_sub_mixEta_pos N)
  have hd0 : 0 ≤ d := mixEta_nonneg N
  let fg : Phase → ℝ≥0∞ := fun z => ENNReal.ofReal (g t z)
  let fG : Phase → ℝ≥0∞ := fun z => ENNReal.ofReal (G (Φ 0 t z))
  have hpt : ∀ z : Phase, ENNReal.ofReal (F N t z) =
      ENNReal.ofReal c * fg z + ENNReal.ofReal d * fG z := by
    intro z
    change ENNReal.ofReal (F N t z) =
      ENNReal.ofReal c * ENNReal.ofReal (g t z) +
        ENNReal.ofReal d * ENNReal.ofReal (G (Φ 0 t z))
    rw [hG.F_eq N t z ht]
    have h1 : 0 ≤ c * g t z := mul_nonneg hc0 (hflat.nonnegative t ht z)
    have h2 : 0 ≤ d * G (Φ 0 t z) := mul_nonneg hd0 (hG.pos _).le
    rw [ENNReal.ofReal_add h1 h2, ENNReal.ofReal_mul hc0,
      ENNReal.ofReal_mul hd0]
  have hm_g : Measurable fg :=
    ((hflat.schwartz.contDiff t ht).continuous).measurable.ennreal_ofReal
  have hm_G : Measurable fG :=
    mix_Gcomp_measurable hframe hG.contDiff.continuous ht
  have hfirst : volume.withDensity
      (fun z : Phase => ENNReal.ofReal c * fg z) =
      ENNReal.ofReal c • vlasovMeasure g t := by
    have hsm := withDensity_smul (μ := (volume : Measure Phase))
      (r := ENNReal.ofReal c) (f := fg) hm_g
    have hfun : (fun z : Phase => ENNReal.ofReal c * fg z) =
        ENNReal.ofReal c • fg := by
      funext z
      rw [Pi.smul_apply, smul_eq_mul]
    rw [hfun]
    simpa [vlasovMeasure, fg] using hsm
  have hsecond : volume.withDensity
      (fun z : Phase => ENNReal.ofReal d * fG z) =
      ENNReal.ofReal d • vlasovMeasure (mixGComp Φ G) t := by
    have hsm := withDensity_smul (μ := (volume : Measure Phase))
      (r := ENNReal.ofReal d) (f := fG) hm_G
    have hfun : (fun z : Phase => ENNReal.ofReal d * fG z) =
        ENNReal.ofReal d • fG := by
      funext z
      rw [Pi.smul_apply, smul_eq_mul]
    rw [hfun]
    simpa [vlasovMeasure, fG, mixGComp] using hsm
  have hadd : volume.withDensity
      (fun z : Phase => ENNReal.ofReal c * fg z + ENNReal.ofReal d * fG z) =
      volume.withDensity (fun z : Phase => ENNReal.ofReal c * fg z) +
        volume.withDensity (fun z : Phase => ENNReal.ofReal d * fG z) := by
    have hz := withDensity_add_left (μ := (volume : Measure Phase))
      (f := fun z : Phase => ENNReal.ofReal c * fg z)
      (g := fun z : Phase => ENNReal.ofReal d * fG z)
      (hm_g.const_mul (ENNReal.ofReal c))
    have hfun : (fun z : Phase => ENNReal.ofReal c * fg z + ENNReal.ofReal d * fG z) =
        (fun z : Phase => ENNReal.ofReal c * fg z) +
          (fun z : Phase => ENNReal.ofReal d * fG z) := by
      funext z; rfl
    rw [hfun]
    exact hz
  calc vlasovMeasure (F N) t
      = volume.withDensity (fun z : Phase => ENNReal.ofReal (F N t z)) := rfl
    _ = volume.withDensity
          (fun z : Phase => ENNReal.ofReal c * fg z + ENNReal.ofReal d * fG z) := by
        congr 1; funext z; exact hpt z
    _ = volume.withDensity (fun z : Phase => ENNReal.ofReal c * fg z) +
          volume.withDensity (fun z : Phase => ENNReal.ofReal d * fG z) := hadd
    _ = ENNReal.ofReal c • vlasovMeasure g t +
          ENNReal.ofReal d • vlasovMeasure (mixGComp Φ G) t := by
        rw [hfirst, hsecond]

/-- `Measure.map` of a convex combination of measures. -/
lemma measurePreserving_smul_add {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → β} {μ₁ μ₂ : Measure α} {ν₁ ν₂ : Measure β}
    (hμν₁ : Measure.map f μ₁ = ν₁) (hμν₂ : Measure.map f μ₂ = ν₂)
    (hf : Measurable f) (a b : ℝ≥0∞) :
    Measure.map f (a • μ₁ + b • μ₂) = a • ν₁ + b • ν₂ := by
  rw [Measure.map_add _ _ hf]
  rw [Measure.map_smul _ hf.aemeasurable, Measure.map_smul _ hf.aemeasurable]
  rw [hμν₁, hμν₂]

/-- The law `F N` is a Vlasov frame along the characteristic flow of `g`. -/
structure MixLawFrame (α T : ℝ) (g : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (F : ℕ → ℝ → Phase → ℝ) (N : ℕ) : Prop where
  pushes_measure : ∀ t ∈ profileTimeInterval T,
    MeasurePreserving (Φ t 0) (vlasovMeasure (F N) 0) (vlasovMeasure (F N) t)
  pushes_measure_backward : ∀ t ∈ profileTimeInterval T,
    MeasurePreserving (Φ 0 t) (vlasovMeasure (F N) t) (vlasovMeasure (F N) 0)

lemma mixFrame_of_mixGData {α T : ℝ} {g : ℝ → Phase → ℝ} {G : Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {F : ℕ → ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hT : 0 < T) (hflat : FlatProfile α T g)
    (hG : MixGData T g Φ F G) (hframe : IsVlasovFrame α T g Φ)
    (hclamped : CoulombCutoff.IsTimeDepFlow
      (CoulombCutoff.vlasovField (flowClampedRieszField α T g)) Φ) (N : ℕ) :
    MixLawFrame α T g Φ F N := by
  let Gt : ℝ → Phase → ℝ := mixGComp Φ G
  have h0mem : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith⟩
  have hvol : ∀ t s : ℝ, MeasurePreserving (Φ t s) (volume : Measure Phase) volume :=
    fun t s => mix_volumePreserving hα hflat hclamped t s
  have hGprop_bwd : ∀ t ∈ profileTimeInterval T,
      MeasurePreserving (Φ 0 t) (vlasovMeasure Gt t) (vlasovMeasure Gt 0) := by
    intro t ht
    have hd := FlatM4.pr_mp_withDensity
      (g := Φ 0 t) (hvol 0 t)
      (p := fun w : Phase => G w)
      (q := fun z : Phase => G (Φ 0 t z))
      ((hG.contDiff.continuous).measurable.ennreal_ofReal)
      (fun z => rfl)
    -- target measure is `vlasovMeasure Gt 0 = density G` since `Φ 0 0 = id`
    have hGt0 : vlasovMeasure Gt 0 = vlasovMeasure (fun (_ : ℝ) (z : Phase) => G z) 0 := by
      unfold vlasovMeasure
      congr 1
      funext z
      change ENNReal.ofReal (G (Φ 0 0 z)) = ENNReal.ofReal (G z)
      rw [hframe.characteristics.identity 0 h0mem z]
    rw [hGt0]
    simpa [vlasovMeasure, Gt, mixGComp, Function.comp_def] using hd
  have hGprop_fwd : ∀ t ∈ profileTimeInterval T,
      MeasurePreserving (Φ t 0) (vlasovMeasure Gt 0) (vlasovMeasure Gt t) := by
    intro t ht
    have hGt0 : vlasovMeasure Gt 0 = vlasovMeasure (fun (_ : ℝ) (z : Phase) => G z) 0 := by
      unfold vlasovMeasure
      congr 1
      funext z
      change ENNReal.ofReal (G (Φ 0 0 z)) = ENNReal.ofReal (G z)
      rw [hframe.characteristics.identity 0 h0mem z]
    rw [hGt0]
    have hd := FlatM4.pr_mp_withDensity
      (g := Φ t 0) (hvol t 0)
      (p := fun w : Phase => G (Φ 0 t w))
      (q := fun z : Phase => G z)
      ((hG.contDiff.continuous.comp (mix_flow_backward_continuous hframe ht)).measurable.ennreal_ofReal)
      (fun z => ?_)
    · simpa [vlasovMeasure, Gt, mixGComp, Function.comp_def] using hd
    · have hcomp := hframe.characteristics.composition 0 h0mem t ht 0 h0mem z
      rw [hcomp, hframe.characteristics.identity 0 h0mem z]
  refine ⟨?_, ?_⟩
  · intro t ht
    have hgmp : MeasurePreserving (Φ t 0) (vlasovMeasure g 0) (vlasovMeasure g t) :=
      hframe.pushes_measure t ht
    have hGmp : MeasurePreserving (Φ t 0) (vlasovMeasure Gt 0) (vlasovMeasure Gt t) :=
      hGprop_fwd t ht
    have hEq0 := mix_vlasovMeasure_F_eq_add hflat hG hframe N h0mem
    have hEqt := mix_vlasovMeasure_F_eq_add hflat hG hframe N ht
    rw [hEq0, hEqt]
    have hmap := measurePreserving_smul_add (μ₁ := vlasovMeasure g 0)
      (μ₂ := vlasovMeasure Gt 0)
      (hμν₁ := hgmp.map_eq) (hμν₂ := hGmp.map_eq)
      (hf := hgmp.measurable) (ENNReal.ofReal (1 - mixEta N)) (ENNReal.ofReal (mixEta N))
    refine ⟨hgmp.measurable, ?_⟩
    simpa [Gt] using hmap
  · intro t ht
    have hgmp : MeasurePreserving (Φ 0 t) (vlasovMeasure g t) (vlasovMeasure g 0) :=
      hframe.pushes_measure_backward t ht
    have hGmp : MeasurePreserving (Φ 0 t) (vlasovMeasure Gt t) (vlasovMeasure Gt 0) :=
      hGprop_bwd t ht
    have hEq0 := mix_vlasovMeasure_F_eq_add hflat hG hframe N h0mem
    have hEqt := mix_vlasovMeasure_F_eq_add hflat hG hframe N ht
    rw [hEqt, hEq0]
    have hmap := measurePreserving_smul_add (μ₁ := vlasovMeasure g t)
      (μ₂ := vlasovMeasure Gt t)
      (hμν₁ := hgmp.map_eq) (hμν₂ := hGmp.map_eq)
      (hf := hgmp.measurable) (ENNReal.ofReal (1 - mixEta N)) (ENNReal.ofReal (mixEta N))
    refine ⟨hgmp.measurable, ?_⟩
    simpa [Gt] using hmap

/-- Change of variables between two times for the mixture law. -/
lemma mix_measurePreserving_flow_ts {α T : ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {F : ℕ → ℝ → Phase → ℝ} {N : ℕ}
    (hframe : IsVlasovFrame α T g Φ) (hMixFrame : MixLawFrame α T g Φ F N)
    (hT : 0 < T) {s t : ℝ} (hs : s ∈ profileTimeInterval T)
    (ht : t ∈ profileTimeInterval T) :
    MeasurePreserving (fun z => Φ t s z)
      (vlasovMeasure (F N) s) (vlasovMeasure (F N) t) := by
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith⟩
  have hcomp : MeasurePreserving (fun z => Φ t 0 (Φ 0 s z))
      (vlasovMeasure (F N) s) (vlasovMeasure (F N) t) :=
    (hMixFrame.pushes_measure t ht).comp (hMixFrame.pushes_measure_backward s hs)
  have hcont : Continuous (fun z : Phase => Φ t s z) := by
    have h1 : Continuous (fun z : Phase => Φ 0 s z) :=
      mix_flow_backward_continuous hframe hs
    have h2 : Continuous (fun z : Phase => Φ t 0 z) := by
      have hc : ContinuousOn (fun p : ℝ × Phase => Φ p.1 0 p.2)
          (profileTimeInterval T ×ˢ (univ : Set Phase)) :=
        hframe.characteristics.contDiffOn.continuousOn
      have hmaps : MapsTo (fun z : Phase => ((t, z) : ℝ × Phase)) univ
          (profileTimeInterval T ×ˢ (univ : Set Phase)) :=
        fun z _ => ⟨ht, mem_univ _⟩
      exact continuousOn_univ.mp (hc.comp (continuous_const.prodMk continuous_id).continuousOn hmaps)
    have heq : (fun z : Phase => Φ t 0 (Φ 0 s z)) = fun z => Φ t s z := by
      funext z
      exact hframe.characteristics.composition t ht 0 h0 s hs z
    rw [← heq]
    exact h2.comp h1
  refine hcomp.congr hcont.measurable ?_
  filter_upwards with z
  exact hframe.characteristics.composition t ht 0 h0 s hs z

lemma mix_integral_comp_flow_ts {α T : ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {F : ℕ → ℝ → Phase → ℝ} {N : ℕ}
    (hframe : IsVlasovFrame α T g Φ) (hMixFrame : MixLawFrame α T g Φ F N)
    (hT : 0 < T) {s t : ℝ} (hs : s ∈ profileTimeInterval T)
    (ht : t ∈ profileTimeInterval T) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {h : Phase → E}
    (hh : AEStronglyMeasurable h (vlasovMeasure (F N) t)) :
    ∫ z, h (Φ t s z) ∂(vlasovMeasure (F N) s) =
      ∫ y, h y ∂(vlasovMeasure (F N) t) := by
  have hmp := mix_measurePreserving_flow_ts hframe hMixFrame hT hs ht
  rw [← hmp.map_eq]
  exact (integral_map hmp.measurable.aemeasurable (by rwa [hmp.map_eq])).symm

end RieszChaos.ProofsB
