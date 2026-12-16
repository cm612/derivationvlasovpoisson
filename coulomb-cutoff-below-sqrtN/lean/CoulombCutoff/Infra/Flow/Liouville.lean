module

public import CoulombCutoff.Infra.Flow.Trotter
public import CoulombCutoff.Infra.Flow.Dependence
public import CoulombCutoff.Infra.Flow.TimeDependent
public import CoulombCutoff.Infra.Flow.Existence
public import CoulombCutoff.Setting.ParticleSystem
public import CoulombCutoff.Setting.CutoffKernel
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Liouville's theorem for Lipschitz Hamiltonian-type fields

Infrastructure I2, nodes A.I2.3, A.I2.4 (PLAN §3). Realises rev4 R4.2.2 ("the vector field of
`eq:particles` has zero divergence, hence `F_N` is constant along the flow") and the push-forward
`φ_{t,s}` of `μ_s` to `μ_t` used in R4.4.1, R4.4.3, R4.4.17a (A.I4.3).
Lean form: no differentiation of the flow. (1) A pointwise limit of measure preserving maps with
measure preserving inverses, converging to a map with continuous inverse, is measure preserving
(Haar measure on a finite-dimensional space: lower semicontinuity on open sets by Fatou, then
outer regularity). (2) Lie--Trotter (A.I2.2) gives it for the two-parameter flow of
`(x, v) ↦ (v, G(t, x))`. (3) The particle system on `Config N` is of this form, after the
identification `Config N ≃ Pos^N × Pos^N`.

Main declarations: `measurePreserving_of_tendsto`, `vlasovFlow_measurePreserving`,
`particleFlow_measurePreserving`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Filter

/-- Fatou step of A.I2.3: a pointwise limit `g` of measurable maps `f n` that preserve the
measure of open sets does not increase the measure of preimages of open sets. -/
theorem measure_preimage_le_of_tendsto {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X)
    (f : ℕ → X → X) (g : X → X) (hfm : ∀ n, Measurable (f n))
    (hf : ∀ n {U : Set X}, IsOpen U → μ (f n ⁻¹' U) = μ U) (hg : Continuous g)
    (hlim : ∀ x, Tendsto (fun n => f n x) atTop (nhds (g x))) {U : Set X} (hU : IsOpen U) :
    μ (g ⁻¹' U) ≤ μ U := by
  have hmeas : ∀ n, Measurable ((f n ⁻¹' U).indicator (1 : X → ENNReal)) := fun n =>
    measurable_one.indicator (hfm n hU.measurableSet)
  calc μ (g ⁻¹' U) = ∫⁻ x, (g ⁻¹' U).indicator (1 : X → ENNReal) x ∂μ :=
        (lintegral_indicator_one (hU.preimage hg).measurableSet).symm
    _ ≤ ∫⁻ x, liminf (fun n => (f n ⁻¹' U).indicator (1 : X → ENNReal) x) atTop ∂μ := by
        refine lintegral_mono fun x => ?_
        by_cases hx : g x ∈ U
        · have hev : ∀ᶠ n in atTop, f n x ∈ U := (hlim x).eventually (hU.mem_nhds hx)
          have : (g ⁻¹' U).indicator (1 : X → ENNReal) x = 1 := by simp [hx]
          rw [this]
          refine le_liminf_of_le (by isBoundedDefault) ?_
          filter_upwards [hev] with n hn
          simp [hn]
        · have : (g ⁻¹' U).indicator (1 : X → ENNReal) x = 0 := by simp [hx]
          rw [this]; exact zero_le
    _ ≤ liminf (fun n => ∫⁻ x, (f n ⁻¹' U).indicator (1 : X → ENNReal) x ∂μ) atTop :=
        lintegral_liminf_le hmeas
    _ = μ U := by
        have : ∀ n, ∫⁻ x, (f n ⁻¹' U).indicator (1 : X → ENNReal) x ∂μ = μ U := fun n => by
          rw [lintegral_indicator_one (hfm n hU.measurableSet)]
          exact hf n hU
        simp_rw [this]
        exact liminf_const _

/-- A.I2.3 (I2): pointwise limit of measure preserving maps `f n` with inverses `f' n`, where the
limits `g, g'` of `f n, f' n` are mutually inverse, is measure preserving for a Haar measure on a
finite-dimensional real normed space. -/
theorem measurePreserving_of_tendsto {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X)
    [μ.IsAddHaarMeasure] (f f' : ℕ → X → X) (g g' : X → X)
    (hf : ∀ n, MeasurePreserving (f n) μ μ)
    (hinv : ∀ n x, f' n (f n x) = x ∧ f n (f' n x) = x)
    (hg : Continuous g) (hg' : Continuous g') (hginv : ∀ x, g' (g x) = x ∧ g (g' x) = x)
    (hlim : ∀ x, Tendsto (fun n => f n x) atTop (nhds (g x)))
    (hlim' : ∀ x, Tendsto (fun n => f' n x) atTop (nhds (g' x))) :
    MeasurePreserving g μ μ := by
  have hfm : ∀ n, Measurable (f n) := fun n => (hf n).measurable
  have hf'm : ∀ n, Measurable (f' n) := by
    intro n
    have hinj : Function.Injective (f n) := fun a b h => by
      simpa [(hinv n a).1, (hinv n b).1] using congrArg (f' n) h
    have hemb : MeasurableEmbedding (f n) := (hfm n).measurableEmbedding hinj
    intro U hU
    have : f' n ⁻¹' U = f n '' U := by
      ext y; constructor
      · intro hy; exact ⟨f' n y, hy, (hinv n y).2⟩
      · rintro ⟨x, hx, rfl⟩; simpa [(hinv n x).1] using hx
    rw [this]; exact hemb.measurableSet_image.2 hU
  have hf'o : ∀ n {U : Set X}, IsOpen U → μ (f' n ⁻¹' U) = μ U := by
    intro n U hU
    have hinj : Function.Injective (f n) := fun a b h => by
      simpa [(hinv n a).1, (hinv n b).1] using congrArg (f' n) h
    have hemb : MeasurableEmbedding (f n) := (hfm n).measurableEmbedding hinj
    have : f' n ⁻¹' U = f n '' U := by
      ext y; constructor
      · intro hy; exact ⟨f' n y, hy, (hinv n y).2⟩
      · rintro ⟨x, hx, rfl⟩; simpa [(hinv n x).1] using hx
    rw [this]
    have h := (hf n).measure_preimage (hemb.measurableSet_image.2 hU.measurableSet).nullMeasurableSet
    rw [hinj.preimage_image] at h
    exact h.symm
  have h1 : ∀ {U : Set X}, IsOpen U → μ (g ⁻¹' U) ≤ μ U := fun hU =>
    measure_preimage_le_of_tendsto μ f g hfm
      (fun n {U} hU => (hf n).measure_preimage hU.measurableSet.nullMeasurableSet) hg hlim hU
  have h2 : ∀ {U : Set X}, IsOpen U → μ (g' ⁻¹' U) ≤ μ U := fun hU =>
    measure_preimage_le_of_tendsto μ f' g' hf'm hf'o hg' hlim' hU
  have hopen : ∀ {V : Set X}, IsOpen V → μ (g ⁻¹' V) = μ V := by
    intro V hV
    refine le_antisymm (h1 hV) ?_
    have := h2 (hV.preimage hg)
    have e : g' ⁻¹' (g ⁻¹' V) = V := by
      ext y; simp [(hginv y).2]
    rwa [e] at this
  refine ⟨hg.measurable, ?_⟩
  refine Measure.ext_of_generateFrom_of_iUnion {U : Set X | IsOpen U} (fun n : ℕ => Metric.ball (0 : X) n)
    (BorelSpace.measurable_eq) isPiSystem_isOpen ?_ (fun n => Metric.isOpen_ball) ?_ ?_
  · refine Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ?_
    obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
    exact ⟨n, by simpa using hn⟩
  · intro n
    rw [Measure.map_apply hg.measurable Metric.isOpen_ball.measurableSet, hopen Metric.isOpen_ball]
    exact (Metric.isBounded_ball.measure_lt_top).ne
  · intro U hU
    rw [Measure.map_apply hg.measurable hU.measurableSet, hopen hU]

section Ham

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- The Trotter iterates are measure preserving (compositions of the shears of A.I2.1). -/
theorem measurePreserving_trotterIter {G : ℝ → E → E} (hGm : ∀ t, Measurable (G t))
    (t₀ h : ℝ) (n : ℕ) :
    MeasurePreserving (trotterIter G t₀ h n) (volume : Measure (E × E)) volume := by
  induction n with
  | zero => exact MeasurePreserving.id _
  | succ k ih =>
    exact ((measurePreserving_vShear h (hGm _)).comp (measurePreserving_xShear h)).comp ih

/-- A.I2.4 (R4.2.2, Liouville for Hamiltonian-type fields): the two-parameter flow
`φ_{t,s}` of `(x, v) ↦ (v, G(t, x))` on `E × E`, `G` jointly continuous and uniformly Lipschitz
in `x`, preserves Lebesgue measure. Proved by the Lie--Trotter limit (A.I2.2) and A.I2.3,
without differentiating the flow. -/
theorem hamFlow_measurePreserving {K : NNReal} {G : ℝ → E → E}
    (hcont : Continuous (fun p : ℝ × E => G p.1 p.2)) (hG : ∀ t, LipschitzWith K (G t))
    {φ : ℝ → ℝ → E × E → E × E} (hφ : IsTimeDepFlow (hamField G) φ) (t s : ℝ) :
    MeasurePreserving (φ t s) (volume : Measure (E × E)) volume := by
  have hFL : ∀ t, LipschitzWith (max 1 K) (hamField G t) := lipschitzWith_hamField hG
  have hFc : Continuous (Function.uncurry (hamField G)) := continuous_hamField hcont
  have hcomp := timedepFlow_comp hFc hFL hφ
  have hlip := timedepFlow_lipschitz_in_initial hFL hφ
  have hGm : ∀ r, Measurable (G r) := fun r => (hG r).continuous.measurable
  have hcg : ∀ a b, Continuous (φ a b) := fun a b =>
    (LipschitzWith.of_dist_le_mul (K := (⟨Real.exp (↑(max 1 K) * |a - b|), (Real.exp_pos _).le⟩ : NNReal))
      fun x y => by
        rw [dist_eq_norm, dist_eq_norm]
        exact hlip a b x y).continuous
  have : (volume : Measure (E × E)).IsAddHaarMeasure :=
    inferInstanceAs ((volume : Measure E).prod (volume : Measure E)).IsAddHaarMeasure
  refine measurePreserving_of_tendsto (volume : Measure (E × E))
    (fun n => trotterIter G s ((t - s) / (n + 1)) (n + 1))
    (fun n => trotterIterInv G s ((t - s) / (n + 1)) (n + 1)) (φ t s) (φ s t)
    (fun n => measurePreserving_trotterIter hGm _ _ _)
    (fun n x => ⟨trotterIterInv_trotterIter _ _ _ _ _, trotterIter_trotterIterInv _ _ _ _ _⟩)
    (hcg t s) (hcg s t) (fun x => ⟨?_, ?_⟩) (fun x => ?_) (fun x => ?_)
  · have := hcomp s t s x
    rw [hφ.self] at this
    exact this.symm
  · have := hcomp t s t x
    rw [hφ.self] at this
    exact this.symm
  · have h := (trotter_tendstoUniformlyOn hcont hG hφ s (t - s) ‖x‖).tendsto_at
      (by simp : x ∈ Metric.closedBall (0 : E × E) ‖x‖)
    rwa [show s + (t - s) = t by ring] at h
  · have h := (trotterInv_tendstoUniformlyOn hcont hG hφ s (t - s) ‖x‖).tendsto_at
      (by simp : x ∈ Metric.closedBall (0 : E × E) ‖x‖)
    rwa [show s + (t - s) = t by ring] at h

end Ham

/-- A.I2.4 (R4.2.2, Liouville for the Vlasov-type field): the characteristics `φ_{t,s}` of
`(x, v) ↦ (v, G(t, x))` on `Phase` preserve Lebesgue measure (`E = Pos` of
`hamFlow_measurePreserving`). -/
theorem vlasovFlow_measurePreserving {K : NNReal} {G : ℝ → Pos → Pos}
    (hcont : Continuous (fun p : ℝ × Pos => G p.1 p.2)) (hG : ∀ t, LipschitzWith K (G t))
    {φ : ℝ → ℝ → Phase → Phase} (hφ : IsTimeDepFlow (vlasovField G) φ) (t s : ℝ) :
    MeasurePreserving (φ t s) (volume : Measure Phase) volume :=
  hamFlow_measurePreserving hcont hG hφ t s

section Particles

/-- The position-only force `X ↦ (i ↦ (1/N) ∑_{j≠i} K_ε(X_i - X_j))` on `Fin N → Pos`. -/
noncomputable def particleForceX {N : ℕ} (Kε : Pos → Pos) (X : Fin N → Pos) : Fin N → Pos :=
  fun i => particleForce Kε (fun j => (X j, 0)) i

/-- The continuous linear map `Config N → (Fin N → Pos) × (Fin N → Pos)` splitting positions
and velocities (underlies `MeasurableEquiv.arrowProdEquivProdArrow`). -/
noncomputable def splitCLM (N : ℕ) : Config N →L[ℝ] (Fin N → Pos) × (Fin N → Pos) :=
  (ContinuousLinearMap.pi fun i => (ContinuousLinearMap.fst ℝ Pos Pos).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => Phase) i)).prod
    (ContinuousLinearMap.pi fun i => (ContinuousLinearMap.snd ℝ Pos Pos).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => Phase) i))

theorem splitCLM_apply {N : ℕ} (Z : Config N) :
    splitCLM N Z = MeasurableEquiv.arrowProdEquivProdArrow Pos Pos (Fin N) Z := rfl

theorem particleForceX_lipschitz {N : ℕ} {ω ε C₀ : ℝ} {Kε : Pos → Pos} (hε : 0 < ε)
    (hC₀ : 0 ≤ C₀) (hK : IsCutoffKernel ω ε C₀ Kε) (X X' : Fin N → Pos) :
    ‖particleForceX Kε X - particleForceX Kε X'‖ ≤ (1 + 2 * C₀ * (ε ^ 3)⁻¹) * ‖X - X'‖ := by
  have h := particleField_sub_le hε hC₀ hK (fun j => (X j, 0)) (fun j => (X' j, 0))
  have hc : 0 ≤ 1 + 2 * C₀ * (ε ^ 3)⁻¹ := by positivity
  refine le_trans ?_ (h.trans ?_)
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
    refine le_trans ?_ (norm_le_pi_norm (particleField Kε (fun j => (X j, 0)) -
      particleField Kε (fun j => (X' j, 0))) i)
    exact norm_snd_le (particleField Kε (fun j => (X j, 0)) i - particleField Kε (fun j => (X' j, 0)) i)
  · gcongr
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
    refine le_trans ?_ (norm_le_pi_norm (X - X') i)
    simp [Prod.norm_def]

/-- A.I2.4 (R4.2.2, Liouville for the particle system): for a cutoff kernel with `ε > 0`, each
time-`t` map of the particle flow preserves Lebesgue measure on `Config N`. Route: conjugate by
`Config N ≃ Pos^N × Pos^N`, where `particleField` becomes `hamField` of the autonomous force
`particleForceX`, and apply `hamFlow_measurePreserving`. -/
theorem particleFlow_measurePreserving {N : ℕ} {ω ε C₀ : ℝ} {Kε : Pos → Pos} (hε : 0 < ε)
    (hC₀ : 0 ≤ C₀) (hK : IsCutoffKernel ω ε C₀ Kε) {Φ : ℝ → Config N → Config N}
    (hΦ : IsParticleFlow Kε Φ) (t : ℝ) :
    MeasurePreserving (Φ t) (volume : Measure (Config N)) volume := by
  set e := MeasurableEquiv.arrowProdEquivProdArrow Pos Pos (Fin N) with he
  have hmp : MeasurePreserving e (volume : Measure (Config N))
      (volume : Measure ((Fin N → Pos) × (Fin N → Pos))) :=
    measurePreserving_arrowProdEquivProdArrow Pos Pos (Fin N) (fun _ => volume) (fun _ => volume)
  set G : ℝ → (Fin N → Pos) → (Fin N → Pos) := fun _ => particleForceX Kε with hGdef
  set L : NNReal := Real.toNNReal (1 + 2 * C₀ * (ε ^ 3)⁻¹) with hL
  have hGL : ∀ r, LipschitzWith L (G r) := fun r =>
    LipschitzWith.of_dist_le_mul fun X X' => by
      rw [dist_eq_norm, dist_eq_norm, hL, Real.coe_toNNReal _ (by positivity)]
      exact particleForceX_lipschitz hε hC₀ hK X X'
  have hcont : Continuous (fun p : ℝ × (Fin N → Pos) => G p.1 p.2) :=
    (hGL 0).continuous.comp continuous_snd
  set Ψ : ℝ → ℝ → (Fin N → Pos) × (Fin N → Pos) → (Fin N → Pos) × (Fin N → Pos) :=
    fun a b x => e (Φ (a - b) (e.symm x)) with hΨ
  have hfl : IsTimeDepFlow (hamField G) Ψ := by
    refine ⟨fun a x => ?_, fun b x a => ?_⟩
    · simp [hΨ, hΦ.zero]
    · have h1 := ((hΦ.deriv (e.symm x) (a - b)).comp_sub_const a b)
      have h2 := (splitCLM N).hasFDerivAt.comp_hasDerivAt a h1
      convert h2 using 1
      · rfl
      show hamField G a (e (Φ (a - b) (e.symm x))) = _
      generalize Φ (a - b) (e.symm x) = Z
      refine Prod.ext ?_ ?_
      · rfl
      · funext i; rfl
  have hM := hamFlow_measurePreserving hcont hGL hfl t 0
  have hmp' : MeasurePreserving e.symm (volume : Measure ((Fin N → Pos) × (Fin N → Pos)))
      (volume : Measure (Config N)) := hmp.symm e
  have := (hmp'.comp hM).comp hmp
  convert this using 1
  funext Z
  simp [hΨ]

end Particles

end CoulombCutoff
