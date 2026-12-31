module

public import RieszChaos.ProofsB.S3.MixGoodBasic
public import RieszChaos.ProofsB.S3.MixGoodFrame
public import RieszChaos.ProofsB.S3.MixGoodVisit
public import RieszChaos.ProofsB.S3.MixGoodLawAux
public import RieszChaos.ProofsB.S3.MixGoodFieldLip
public import RieszChaos.ProofsB.S3.MixGoodLawDefs
public import RieszChaos.ProofsB.S3.MixGoodLawDecay
public import RieszChaos.ProofsB.S3.MixGoodLawMeasure

/-!
# Bundled data of a `CutMixture` regime and its law estimates
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProductSpace ENNReal BigOperators

namespace RieszChaos.ProofsB

open RieszChaos
open RieszChaos.ProofsB.MixAdapters

/-- Bundled hypotheses for the mixture regime of a `CutTrial`. -/
structure MixSetup (α T : ℝ) (g : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (F : ℕ → ℝ → Phase → ℝ) (G : Phase → ℝ) : Prop where
  hα : IsRieszExponent α
  flat : FlatProfile α T g
  Gdata : MixGData T g Φ F G
  frame : IsVlasovFrame α T g Φ
  clamped : CoulombCutoff.IsTimeDepFlow
    (CoulombCutoff.vlasovField (flowClampedRieszField α T g)) Φ
  probF : ∀ N : ℕ, 1 ≤ N → ∀ t ∈ profileTimeInterval T,
    IsProbabilityMeasure (vlasovMeasure (F N) t)

theorem mixSetup_of_cutTrial (D : CutTrial)
    (hMix : CutMixture D.α D.T D.g D.flow.Φ D.F)
    {G : Phase → ℝ} (hG : MixGData D.T D.g D.flow.Φ D.F G) :
    MixSetup D.α D.T D.g D.flow.Φ D.F G where
  hα := D.hα
  flat := mixFlatProfile D.hT hMix
  Gdata := hG
  frame := D.frame
  clamped := D.clamped
  probF := D.prob

/-- `G` has weighted decay in `(1+‖z‖)`. -/
lemma mix_G_abs_decay {α T : ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {F : ℕ → ℝ → Phase → ℝ} {G : Phase → ℝ}
    (hS : MixSetup α T g Φ F G) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : Phase, (1 + ‖w‖) ^ k * |G w| ≤ C := by
  obtain ⟨C, hC⟩ := hS.Gdata.schwartz 0 k
  refine ⟨max C 0, le_max_right _ _, fun w => ?_⟩
  have h := hC w
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
  exact le_trans h (le_max_left _ _)

/-- `F N` is measurable at every time. -/
lemma mix_F_measurable_lemmas {α T : ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {F : ℕ → ℝ → Phase → ℝ} {G : Phase → ℝ}
    (hS : MixSetup α T g Φ F G) (N : ℕ) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) :
    Measurable (F N t) := by
  have hF : ∀ (N : ℕ) (t : ℝ) (z : Phase), t ∈ profileTimeInterval T →
      F N t z = (1 - mixWeight N) * g t z + mixWeight N * mixComp G Φ t z := by
    intro N t z ht
    have h := hS.Gdata.F_eq N t z ht
    simpa [mixWeight, mixEta, mixComp] using h
  exact mixture_F_measurable hS.flat hS.frame.characteristics
    hS.Gdata.contDiff.continuous hF N ht

lemma mix_F_nonneg_lemmas {α T : ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {F : ℕ → ℝ → Phase → ℝ} {G : Phase → ℝ}
    (hS : MixSetup α T g Φ F G) (N : ℕ) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) (z : Phase) : 0 ≤ F N t z := by
  have hF : ∀ (N : ℕ) (t : ℝ) (z : Phase), t ∈ profileTimeInterval T →
      F N t z = (1 - mixWeight N) * g t z + mixWeight N * mixComp G Φ t z := by
    intro N t z ht
    have h := hS.Gdata.F_eq N t z ht
    simpa [mixWeight, mixEta, mixComp] using h
  exact mixture_F_nonneg hS.flat.nonnegative (fun z => (hS.Gdata.pos z).le) hF N ht z

/-- Weighted decay of `F N` uniform in `N ≥ 1`. -/
lemma mix_F_decay_lemmas {α T : ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {F : ℕ → ℝ → Phase → ℝ} {G : Phase → ℝ}
    (hS : MixSetup α T g Φ F G) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
      ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
        (1 + ‖z‖) ^ k * |F N t z| ≤ C := by
  obtain ⟨Cf, hCf0, hCf⟩ :=
    mix_flow_forward_growth hS.hα hS.flat hS.clamped
  have hF : ∀ (N : ℕ) (t : ℝ) (z : Phase), t ∈ profileTimeInterval T →
      F N t z = (1 - mixWeight N) * g t z + mixWeight N * mixComp G Φ t z := by
    intro N t z ht
    have h := hS.Gdata.F_eq N t z ht
    simpa [mixWeight, mixEta, mixComp] using h
  exact mixture_F_decay hS.flat hS.frame.characteristics (mix_G_abs_decay hS)
    ⟨Cf, hCf0, hCf⟩ hS.flat.nonnegative (fun z => (hS.Gdata.pos z).le) hF k

lemma mix_F_continuous_lemmas {α T : ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {F : ℕ → ℝ → Phase → ℝ} {G : Phase → ℝ}
    (hS : MixSetup α T g Φ F G) (N : ℕ) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) : Continuous (F N t) := by
  have hg : Continuous (g t) :=
    (hS.flat.schwartz.contDiff t ht).continuous
  have hG : Continuous (fun z : Phase => G (Φ 0 t z)) :=
    hS.Gdata.contDiff.continuous.comp (mix_flow_backward_continuous hS.frame ht)
  have hEq : F N t = fun z : Phase =>
      (1 - mixEta N) * g t z + mixEta N * G (Φ 0 t z) := by
    funext z
    exact hS.Gdata.F_eq N t z ht
  rw [hEq]
  exact (continuous_const.mul hg).add (continuous_const.mul hG)

lemma mix_F_phase_bound_lemmas {α T : ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {F : ℕ → ℝ → Phase → ℝ} {G : Phase → ℝ}
    (hS : MixSetup α T g Φ F G) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ N : ℕ, 1 ≤ N →
      ∀ t ∈ profileTimeInterval T, ∀ z : Phase, F N t z ≤ M := by
  obtain ⟨C, hC0, hC⟩ := mix_F_decay_lemmas hS 0
  refine ⟨C, hC0, fun N hN t ht z => ?_⟩
  have h := hC N hN t ht z
  have hnn := mix_F_nonneg_lemmas hS N ht z
  simpa [pow_zero, one_mul, abs_of_nonneg hnn] using h

lemma mix_F_integrable_lemmas {α T : ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {F : ℕ → ℝ → Phase → ℝ} {G : Phase → ℝ}
    (hS : MixSetup α T g Φ F G) (N : ℕ) (hN : 1 ≤ N) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) :
    Integrable (F N t) (volume : Measure Phase) := by
  obtain ⟨C, hC0, hC⟩ := mix_F_decay_lemmas hS 8
  have hI : Integrable (fun z : Phase => (1 + ‖z‖) ^ (-(8 : ℝ)))
      (volume : Measure Phase) := one_add_norm_phase_integrable_neg_eight
  refine (hI.const_mul C).mono' ((mix_F_measurable_lemmas hS N ht).aestronglyMeasurable) ?_
  filter_upwards with z
  have h := hC N hN t ht z
  have hnn := mix_F_nonneg_lemmas hS N ht z
  rw [abs_of_nonneg hnn] at h
  have hz : 0 < 1 + ‖z‖ := by positivity
  have hdiv : F N t z ≤ C / (1 + ‖z‖) ^ 8 := by
    rw [le_div_iff₀ (pow_pos hz 8)]
    simpa [mul_comm] using h
  calc ‖F N t z‖ = F N t z := by rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    _ ≤ C / (1 + ‖z‖) ^ 8 := hdiv
    _ = C * (1 + ‖z‖) ^ (-(8 : ℝ)) := by
        rw [show (-(8 : ℝ)) = -((8 : ℕ) : ℝ) by norm_num,
          Real.rpow_neg hz.le, Real.rpow_natCast]
        ring

lemma mix_F_mass_one_lemmas {α T : ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {F : ℕ → ℝ → Phase → ℝ} {G : Phase → ℝ}
    (hS : MixSetup α T g Φ F G) (N : ℕ) (hN : 1 ≤ N) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) : (∫ z : Phase, F N t z) = 1 := by
  haveI hprob : IsProbabilityMeasure (vlasovMeasure (F N) t) := hS.probF N hN t ht
  have hmass : vlasovMeasure (F N) t Set.univ = 1 :=
    (hprob.measure_univ : vlasovMeasure (F N) t Set.univ = 1)
  have hint := mix_F_integrable_lemmas hS N hN ht
  have hnn : 0 ≤ᵐ[volume] F N t :=
    Filter.Eventually.of_forall fun z => mix_F_nonneg_lemmas hS N ht z
  unfold vlasovMeasure at hmass
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at hmass
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn] at hmass
  exact ENNReal.ofReal_eq_one.mp hmass

lemma mix_F_spatialDensity_lemmas {α T : ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {F : ℕ → ℝ → Phase → ℝ} {G : Phase → ℝ}
    (hS : MixSetup α T g Φ F G) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ N : ℕ, 1 ≤ N →
      ∀ t ∈ profileTimeInterval T, ∀ x : Pos,
        |spatialDensity (F N) t x| ≤ R := by
  obtain ⟨Cf, hCf0, hCf⟩ :=
    mix_flow_forward_growth hS.hα hS.flat hS.clamped
  have hF : ∀ (N : ℕ) (t : ℝ) (z : Phase), t ∈ profileTimeInterval T →
      F N t z = (1 - mixWeight N) * g t z + mixWeight N * mixComp G Φ t z := by
    intro N t z ht
    have h := hS.Gdata.F_eq N t z ht
    simpa [mixWeight, mixEta, mixComp] using h
  exact mixture_F_spatialDensity_bound hS.flat hS.frame.characteristics
    (mix_G_abs_decay hS) hS.Gdata.contDiff.continuous ⟨Cf, hCf0, hCf⟩
    hS.flat.nonnegative (fun z => (hS.Gdata.pos z).le) hF

lemma mix_F_spatialDensity_integrable_lemmas {α T : ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {F : ℕ → ℝ → Phase → ℝ} {G : Phase → ℝ}
    (hS : MixSetup α T g Φ F G) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ N : ℕ, 1 ≤ N →
      ∀ t ∈ profileTimeInterval T, ∀ x : Pos,
        |spatialDensity (F N) t x| ≤ R := mix_F_spatialDensity_lemmas hS

/-- Velocity decay of `F N` uniform in `N`. -/
lemma mix_F_velocity_decay_lemmas {α T : ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {F : ℕ → ℝ → Phase → ℝ} {G : Phase → ℝ}
    (hS : MixSetup α T g Φ F G) :
    ∃ M0 : ℝ, 0 ≤ M0 ∧ ∀ N : ℕ, 1 ≤ N →
      ∀ t ∈ profileTimeInterval T, ∀ x v : Pos,
        F N t (x, v) ≤ M0 * (1 + ‖v‖ ^ 2) ^ (-4 : ℝ) := by
  obtain ⟨C, hC0, hC⟩ := mix_F_decay_lemmas hS 8
  refine ⟨C, hC0, fun N hN t ht x v => ?_⟩
  have h := hC N hN t ht (x, v)
  have hnn := mix_F_nonneg_lemmas hS N ht (x, v)
  rw [abs_of_nonneg hnn] at h
  have hxz : 0 < 1 + ‖((x, v) : Phase)‖ := by positivity
  have hv : ‖v‖ ≤ ‖((x, v) : Phase)‖ := by
    rw [Prod.norm_def]; exact le_max_right _ _
  have hle : 1 + ‖v‖ ≤ 1 + ‖((x, v) : Phase)‖ := by linarith
  have hpow : (1 + ‖((x, v) : Phase)‖) ^ (-(8 : ℝ)) ≤
      (1 + ‖v‖) ^ (-(8 : ℝ)) := by
    have hposv : 0 < 1 + ‖v‖ := by positivity
    exact Real.rpow_le_rpow_of_nonpos hposv hle (by norm_num)
  have hstep : (1 + ‖v‖) ^ (-(8 : ℝ)) ≤ (1 + ‖v‖ ^ 2) ^ (-4 : ℝ) := by
    have h1 : 1 + ‖v‖ ^ 2 ≤ (1 + ‖v‖) ^ 2 := by
      have hv0 : 0 ≤ ‖v‖ := norm_nonneg v
      calc 1 + ‖v‖ ^ 2 ≤ 1 + 2 * ‖v‖ + ‖v‖ ^ 2 := by linarith
        _ = (1 + ‖v‖) ^ 2 := by ring
    have h2 := Real.rpow_le_rpow_of_nonpos (by positivity : (0 : ℝ) < 1 + ‖v‖ ^ 2)
      h1 (by norm_num : (-(4 : ℝ)) ≤ 0)
    have h3 : ((1 + ‖v‖) ^ 2) ^ (-4 : ℝ) = (1 + ‖v‖) ^ (-(8 : ℝ)) := by
      rw [← Real.rpow_natCast (1 + ‖v‖) 2, ← Real.rpow_mul (by positivity)]
      norm_num
    simpa [h3] using h2
  have hFle : F N t (x, v) ≤ C * (1 + ‖((x, v) : Phase)‖) ^ (-(8 : ℝ)) := by
    have hCpow : C * (1 + ‖((x, v) : Phase)‖) ^ (-(8 : ℝ)) =
        C * ((1 + ‖((x, v) : Phase)‖) ^ 8)⁻¹ := by
      rw [show (-(8 : ℝ)) = -((8 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg hxz.le, Real.rpow_natCast]
    rw [hCpow]
    calc F N t (x, v) ≤ C / (1 + ‖((x, v) : Phase)‖) ^ 8 := by
          rw [le_div_iff₀ (pow_pos hxz 8)]
          simpa [mul_comm] using h
      _ = C * ((1 + ‖((x, v) : Phase)‖) ^ 8)⁻¹ := by rw [div_eq_mul_inv]
  calc F N t (x, v)
      ≤ C * (1 + ‖((x, v) : Phase)‖) ^ (-(8 : ℝ)) := hFle
    _ ≤ C * (1 + ‖v‖) ^ (-(8 : ℝ)) := by gcongr
    _ ≤ C * (1 + ‖v‖ ^ 2) ^ (-4 : ℝ) := by gcongr

/-- Slice integrability of `F N` in velocity. -/
lemma mix_F_slice_integrable_lemmas {α T : ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {F : ℕ → ℝ → Phase → ℝ} {G : Phase → ℝ}
    (hS : MixSetup α T g Φ F G) (N : ℕ) (hN : 1 ≤ N) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) (x : Pos) :
    Integrable (fun v : Pos => F N t (x, v)) (volume : Measure Pos) := by
  obtain ⟨M0, hM00, hM0⟩ := mix_F_velocity_decay_lemmas hS
  have hmaj : Integrable (fun v : Pos => M0 * (1 + ‖v‖ ^ 2) ^ (-4 : ℝ))
      (volume : Measure Pos) := by
    have h := s2_integrable_vel_majorant
    exact h.const_mul M0
  have hmeas : Measurable (fun v : Pos => F N t (x, v)) :=
    (mix_F_measurable_lemmas hS N ht).comp
      (measurable_const.prodMk measurable_id)
  refine hmaj.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards with v
  have hnn := mix_F_nonneg_lemmas hS N ht (x, v)
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  exact hM0 N hN t ht x v

/-- The law `vlasovMeasure (F N)` is transported by the profile flow. -/
lemma mix_F_push_lemmas {α T : ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {F : ℕ → ℝ → Phase → ℝ} {G : Phase → ℝ}
    (hS : MixSetup α T g Φ F G) (N : ℕ) :
    ∀ t ∈ profileTimeInterval T,
      MeasurePreserving (Φ t 0) (vlasovMeasure (F N) 0) (vlasovMeasure (F N) t) := by
  have hF : ∀ (N : ℕ) (t : ℝ) (z : Phase), t ∈ profileTimeInterval T →
      F N t z = (1 - mixWeight N) * g t z + mixWeight N * mixComp G Φ t z := by
    intro N t z ht
    have h := hS.Gdata.F_eq N t z ht
    simpa [mixWeight, mixEta, mixComp] using h
  intro t ht
  exact mixture_measurePreserving hS.hα hS.flat hS.frame hS.clamped
    hS.Gdata.contDiff.continuous hF N (by
      have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hS.flat.hT]⟩
      exact h0) ht

/-- Uniform short-time visit bound for the mixture law `F N`. -/
lemma mix_F_visit_lemmas {α T : ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {F : ℕ → ℝ → Phase → ℝ} {G : Phase → ℝ}
    (hS : MixSetup α T g Φ F G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ u₀ : ℝ, 0 < u₀ ∧ u₀ ≤ 1 ∧
      ∀ N : ℕ, 1 ≤ N →
      ∀ r ∈ profileTimeInterval T, ∀ r' ∈ profileTimeInterval T,
        |r' - r| ≤ u₀ →
        ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ z' : Phase,
          (vlasovMeasure (F N) 0).real {z : Phase |
              ‖position (Φ r 0 z) - position (Φ r 0 z')‖ ≤ a ∧
              ‖position (Φ r' 0 z) - position (Φ r' 0 z')‖ ≤ a} ≤
            C * visitBound a |r' - r| := by
  obtain ⟨R, hR0, hR⟩ := mix_F_spatialDensity_lemmas hS
  obtain ⟨M, hM0, hM⟩ := mix_F_phase_bound_lemmas hS
  obtain ⟨L, hL0, hLip⟩ := mix_s2_field_lipschitz hS.hα hS.flat hS.frame
  have hTaylor := mix_trajectory_position_taylor hS.frame hL0 hLip
  let C : ℝ := max (R * mixVolUnit) (M * (64 * mixVolUnit ^ 2))
  have hC0 : 0 ≤ C := by
    dsimp [C]
    apply le_trans (mul_nonneg hR0 ENNReal.toReal_nonneg)
    exact le_max_left _ _
  refine ⟨C, hC0, (L + 1)⁻¹, by positivity, ?_, ?_⟩
  · rw [inv_le_one₀ (by linarith [hL0])]; linarith
  intro N hN r hr r' hr' hsmall a ha ha1 z'
  have h := mix_visit_bound_short_real hS.frame (mix_F_push_lemmas hS N)
    (fun t ht z => mix_F_nonneg_lemmas hS N ht z)
    (fun t ht => mix_F_measurable_lemmas hS N ht)
    (fun t ht x => mix_F_slice_integrable_lemmas hS N hN ht x)
    R hR0 (fun t ht x => hR N hN t ht x) M hM0
    (fun t ht z => hM N hN t ht z) hL0 hTaylor r hr r' hr' hsmall a ha ha1 z'
  simpa [C] using h

/-- Convert a phase-space `(1+‖z‖)^{-8}` bound to product decay in position
and velocity. -/
lemma mix_phase_weight_product {x v : Pos} :
    (1 + ‖((x, v) : Phase)‖) ^ (-(8 : ℝ)) ≤
      (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) := by
  let A : ℝ := 1 + ‖((x, v) : Phase)‖
  let X : ℝ := 1 + ‖x‖ ^ 2
  let V : ℝ := 1 + ‖v‖ ^ 2
  have hA : 0 < A := by dsimp [A]; positivity
  have hX : 0 < X := by dsimp [X]; positivity
  have hV : 0 < V := by dsimp [V]; positivity
  have hx : ‖x‖ ≤ max ‖x‖ ‖v‖ := le_max_left _ _
  have hv : ‖v‖ ≤ max ‖x‖ ‖v‖ := le_max_right _ _
  have hXle : X ≤ A ^ 2 := by
    have h1 : X ≤ (1 + ‖x‖) ^ 2 := by
      dsimp [X]
      have hx0 : 0 ≤ ‖x‖ := norm_nonneg x
      calc 1 + ‖x‖ ^ 2 ≤ 1 + 2 * ‖x‖ + ‖x‖ ^ 2 := by linarith
        _ = (1 + ‖x‖) ^ 2 := by ring
    have h2 : 1 + ‖x‖ ≤ A := by
      dsimp [A]
      linarith [hx]
    exact h1.trans (pow_le_pow_left₀ (by positivity) h2 2)
  have hVle : V ≤ A ^ 2 := by
    have h1 : V ≤ (1 + ‖v‖) ^ 2 := by
      dsimp [V]
      have hv0 : 0 ≤ ‖v‖ := norm_nonneg v
      calc 1 + ‖v‖ ^ 2 ≤ 1 + 2 * ‖v‖ + ‖v‖ ^ 2 := by linarith
        _ = (1 + ‖v‖) ^ 2 := by ring
    have h2 : 1 + ‖v‖ ≤ A := by
      dsimp [A]
      linarith [hv]
    exact h1.trans (pow_le_pow_left₀ (by positivity) h2 2)
  have hXV : X ^ 2 * V ^ 2 ≤ A ^ 8 := by
    have hX2 : X ^ 2 ≤ A ^ 4 := by
      calc X ^ 2 ≤ (A ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) hXle 2
        _ = A ^ 4 := by ring
    have hV2 : V ^ 2 ≤ A ^ 4 := by
      calc V ^ 2 ≤ (A ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) hVle 2
        _ = A ^ 4 := by ring
    calc X ^ 2 * V ^ 2 ≤ A ^ 4 * A ^ 4 :=
          mul_le_mul hX2 hV2 (by positivity) (by positivity)
      _ = A ^ 8 := by ring
  have hAeq : A ^ (-(8 : ℝ)) = (A ^ 8)⁻¹ := by
    rw [show (-(8 : ℝ)) = -((8 : ℕ) : ℝ) by norm_num, Real.rpow_neg hA.le,
      Real.rpow_natCast]
  have hXeq : X ^ (-2 : ℝ) = (X ^ 2)⁻¹ := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hX.le,
      Real.rpow_natCast]
  have hVeq : V ^ (-2 : ℝ) = (V ^ 2)⁻¹ := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hV.le,
      Real.rpow_natCast]
  rw [show (1 + ‖((x, v) : Phase)‖) = A from rfl,
    show (1 + ‖x‖ ^ 2) = X from rfl, show (1 + ‖v‖ ^ 2) = V from rfl,
    hAeq, hXeq, hVeq]
  rw [← mul_inv]
  exact inv_anti₀ (by positivity : 0 < X ^ 2 * V ^ 2) hXV

lemma mix_lawframe_lemmas {α T : ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {F : ℕ → ℝ → Phase → ℝ} {G : Phase → ℝ}
    (hS : MixSetup α T g Φ F G) (N : ℕ) :
    MixLawFrame α T g Φ F N :=
  mixFrame_of_mixGData hS.hα hS.flat.hT hS.flat hS.Gdata hS.frame hS.clamped N

/-- Product decay in position and velocity for a flat profile. -/
lemma mix_flat_product_decay {α T : ℝ} {g : ℝ → Phase → ℝ}
    (hflat : FlatProfile α T g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ x v : Pos,
      g t (x, v) ≤
        C * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) := by
  obtain ⟨C, hC0, hC⟩ := flat_profile_weighted_decay hflat 8
  refine ⟨C, hC0, fun t ht x v => ?_⟩
  have h := hC t ht (x, v)
  have hnn := hflat.nonnegative t ht (x, v)
  have hz : 0 < 1 + ‖((x, v) : Phase)‖ := by positivity
  have hFle : g t (x, v) ≤ C * (1 + ‖((x, v) : Phase)‖) ^ (-(8 : ℝ)) := by
    have hCpow : C * (1 + ‖((x, v) : Phase)‖) ^ (-(8 : ℝ)) =
        C * ((1 + ‖((x, v) : Phase)‖) ^ 8)⁻¹ := by
      rw [show (-(8 : ℝ)) = -((8 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg hz.le, Real.rpow_natCast]
    rw [hCpow]
    calc g t (x, v) ≤ C / (1 + ‖((x, v) : Phase)‖) ^ 8 := by
          rw [le_div_iff₀ (pow_pos hz 8)]
          simpa [mul_comm] using h
      _ = C * ((1 + ‖((x, v) : Phase)‖) ^ 8)⁻¹ := by rw [div_eq_mul_inv]
  have hprod := mix_phase_weight_product (x := x) (v := v)
  calc g t (x, v)
      ≤ C * (1 + ‖((x, v) : Phase)‖) ^ (-(8 : ℝ)) := hFle
    _ ≤ C * ((1 + ‖x‖ ^ 2) ^ (-2 : ℝ) * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ)) := by gcongr
    _ = C * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) := by ring

end RieszChaos.ProofsB
