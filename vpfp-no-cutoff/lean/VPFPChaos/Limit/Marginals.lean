module

public import VPFPChaos.Setting.Sanity
public import VPFPChaos.Infra.Girsanov.Entropy
public import Mathlib.MeasureTheory.Function.Floor
public import VPFPChaos.Infra.Dynkin.Glue
public import VPFPChaos.Infra.Dynkin.Hitting
public import VPFPChaos.Infra.Girsanov.Paths
public import VPFPChaos.Infra.Dynkin.Formula
public import VPFPChaos.Infra.Dynkin.Surviving
public import VPFPChaos.Limit.Backward

/-!
# One-particle marginals are probability solutions

The wrapped time-`t` marginal `margAt` of the one-particle law is a probability measure, starts at
the initial datum, and has narrowly continuous time dependence. This file proves these three
facts (the first part of `onePath_marginals_weak`).
-/

open CoulombCutoff MeasureTheory Filter Topology Set
open scoped NNReal ENNReal

@[expose] public section

namespace VPFPChaos

/-- The wrapped marginal of the one-particle law at time `t`. -/
noncomputable def margAt (I : Interaction) (T : ℝ≥0) (fIn : Phase → ℝ) (E : ℝ → Pos → Pos)
    (W : Measure C(ℝ≥0, Pos)) (t : ℝ) : Measure Phase :=
  ((onePathLaw I T fIn E W).map fun γ => γ (Set.projIcc (0 : ℝ) (T : ℝ) T.2 t)).map
    (fun z => (I.geom.wrap z.1, z.2))

/-- The torus wrapping of positions (componentwise fractional part) is measurable. -/
theorem measurable_wrapTorus :
    Measurable (fun x : Pos => (WithLp.toLp 2 (fun i : Fin 3 => Int.fract (x i)) : Pos)) := by
  have h1 : Measurable (fun x : Pos => fun i : Fin 3 => Int.fract (x i)) :=
    Measurable.of_eval fun i => Measurable.fract (EuclideanSpace.proj i).continuous.measurable
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).measurable.comp h1

/-- The position wrapping map is measurable. -/
theorem measurable_wrap (G : Geometry) : Measurable G.wrap := by
  cases G with
  | whole => exact measurable_id
  | torus => exact measurable_wrapTorus

/-- The phase-space wrapping `(x, v) ↦ (wrap x, v)` is measurable. -/
theorem measurable_wrapPhase_marg (G : Geometry) :
    Measurable (fun z : Phase => (G.wrap z.1, z.2)) :=
  ((measurable_wrap G).comp measurable_fst).prodMk measurable_snd

/-- On the domain `Ω`, wrapping the position does nothing. -/
theorem wrap_eq_of_mem_domain (G : Geometry) {z : Phase} (hz : z ∈ G.domain) :
    (G.wrap z.1, z.2) = z := by
  cases G with
  | whole => rfl
  | torus =>
    have hcell : ∀ i : Fin 3, 0 ≤ z.1 i ∧ z.1 i < 1 := fun i => hz.1 i
    refine Prod.ext ?_ rfl
    ext i
    simp only [Geometry.wrap, PiLp.toLp_apply]
    exact Int.fract_eq_self.2 (hcell i)

/-- The initial density gives a probability measure. -/
theorem isProbabilityMeasure_initialMeasure {G : Geometry} {α Mα Λ : ℝ} {fIn : Phase → ℝ}
    (hI : IsInitialDensity G α Mα Λ fIn) : IsProbabilityMeasure (initialMeasure fIn) := by
  obtain ⟨-, -, -, -, hmass, -⟩ := hI
  refine ⟨?_⟩
  unfold initialMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact hmass

/-- The wrapped marginal is a probability measure. -/
theorem isProbabilityMeasure_margAt (I : Interaction) (T : ℝ≥0) (fIn : Phase → ℝ)
    (E : ℝ → Pos → Pos) (W : Measure C(ℝ≥0, Pos)) [IsProbabilityMeasure (initialMeasure fIn)]
    [IsProbabilityMeasure W] (t : ℝ) : IsProbabilityMeasure (margAt I T fIn E W t) := by
  have hL := onePathLaw_isProbabilityMeasure I T fIn E W
  have hev : Measurable (fun γ : C(Set.Icc (0 : ℝ) (T : ℝ), Phase) =>
      γ (Set.projIcc (0 : ℝ) (T : ℝ) T.2 t)) := ContinuousMap.measurable_eval _
  unfold margAt
  rw [Measure.isProbabilityMeasure_map_iff (measurable_wrapPhase_marg I.geom).aemeasurable,
    Measure.isProbabilityMeasure_map_iff hev.aemeasurable]
  exact hL

/-- Periodic phase functions are unchanged by the wrapping of positions. -/
theorem phase_wrap_eq (G : Geometry) {φ : Phase → ℝ} (hφ : IsPeriodicPhase G φ) (z : Phase) :
    φ (G.wrap z.1, z.2) = φ z := by
  cases G with
  | whole => rfl
  | torus =>
    let y : Pos := WithLp.toLp 2 (fun i : Fin 3 => -(⌊z.1 i⌋ : ℝ))
    have hy : y ∈ Geometry.periods Geometry.torus := fun i => ⟨-⌊z.1 i⌋, by simp [y]⟩
    have hper := hφ z y hy
    have hw : (Geometry.torus.wrap z.1, z.2) = (z.1 + y, z.2) := by
      refine Prod.ext ?_ rfl
      ext i
      simp only [Geometry.wrap, PiLp.toLp_apply, PiLp.add_apply, y]
      unfold Int.fract
      ring
    rw [hw, hper]

/-- Integrals against the wrapped marginal are integrals along the one-particle path. -/
theorem integral_margAt_eq (I : Interaction) (T : ℝ≥0) (fIn : Phase → ℝ) (E : ℝ → Pos → Pos)
    (W : Measure C(ℝ≥0, Pos)) [IsProbabilityMeasure (initialMeasure fIn)]
    [IsProbabilityMeasure W] {φ : Phase → ℝ} (hφc : Continuous φ) (hφp : IsPeriodicPhase I.geom φ)
    (t : ℝ) :
    ∫ z, φ z ∂(margAt I T fIn E W t) =
      ∫ γ, φ (γ (Set.projIcc (0 : ℝ) (T : ℝ) T.2 t)) ∂(onePathLaw I T fIn E W) := by
  have hL := onePathLaw_isProbabilityMeasure I T fIn E W
  have hev : Measurable (fun γ : C(Set.Icc (0 : ℝ) (T : ℝ), Phase) =>
      γ (Set.projIcc (0 : ℝ) (T : ℝ) T.2 t)) := ContinuousMap.measurable_eval _
  unfold margAt
  rw [integral_map (measurable_wrapPhase_marg I.geom).aemeasurable hφc.aestronglyMeasurable,
    integral_map hev.aemeasurable ?_]
  · congr 1
    funext γ
    exact phase_wrap_eq I.geom hφp _
  · exact (hφc.measurable.comp (measurable_wrapPhase_marg I.geom)).aestronglyMeasurable

/-- **Narrow continuity** of the wrapped marginals on `[0,T]`. -/
theorem margAt_continuousOn (I : Interaction) (T : ℝ≥0) (fIn : Phase → ℝ) (E : ℝ → Pos → Pos)
    (W : Measure C(ℝ≥0, Pos)) [IsProbabilityMeasure (initialMeasure fIn)]
    [IsProbabilityMeasure W] {φ : Phase → ℝ} (hφ : IsPhaseBCF I.geom φ) :
    ContinuousOn (fun t => ∫ z, φ z ∂(margAt I T fIn E W t)) (Icc (0 : ℝ) T) := by
  obtain ⟨hφc, ⟨C, hC⟩, hφp⟩ := hφ
  have hL := onePathLaw_isProbabilityMeasure I T fIn E W
  have hev : ∀ t : ℝ, Measurable (fun γ : C(Set.Icc (0 : ℝ) (T : ℝ), Phase) =>
      γ (Set.projIcc (0 : ℝ) (T : ℝ) T.2 t)) := fun t => ContinuousMap.measurable_eval _
  have hcont : ContinuousOn (fun t => ∫ γ, φ (γ (Set.projIcc (0 : ℝ) (T : ℝ) T.2 t))
      ∂(onePathLaw I T fIn E W)) (Icc (0 : ℝ) T) := by
    refine continuousOn_of_dominated (bound := fun _ => C) (fun t _ => ?_) (fun t _ => ?_)
      (integrable_const C) (ae_of_all _ fun γ => ?_)
    · exact (hφc.measurable.comp (hev t)).aestronglyMeasurable
    · exact ae_of_all _ fun γ => by
        simpa [Real.norm_eq_abs] using hC _
    · exact (hφc.comp (γ.continuous.comp continuous_projIcc)).continuousOn
  refine hcont.congr fun t _ => ?_
  exact integral_margAt_eq I T fIn E W hφc hφp t

/-- **Initial datum.** The wrapped marginal at time `0` is the initial measure. -/
theorem margAt_zero (I : Interaction) (T : ℝ≥0) {fIn : Phase → ℝ} {α Mα Λ : ℝ}
    (hI : IsInitialDensity I.geom α Mα Λ fIn) (E : ℝ → Pos → Pos) {ℓ : ℝ → ℝ}
    (hF : OneField (T : ℝ) E ℓ) {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W) :
    margAt I T fIn E W 0 = initialMeasure fIn := by
  have := isProbabilityMeasure_initialMeasure hI
  have := hW.isProbabilityMeasure
  have hae0 : ∀ᵐ p ∂((initialMeasure fIn).prod W), p.2 0 = 0 :=
    Measure.quasiMeasurePreserving_snd.ae (wiener_ae_zero hW)
  have h0 : Set.projIcc (0 : ℝ) (T : ℝ) T.2 0 = Girsanov.zeroPt T := Set.projIcc_left _
  have hgen : ((fun γ : C(Set.Icc (0 : ℝ) (T : ℝ), Phase) => γ (Set.projIcc (0 : ℝ) (T : ℝ) T.2 0))
      ∘ (fun p : Phase × C(ℝ≥0, Pos) => onePath I T E p.1 p.2)) =ᵐ[(initialMeasure fIn).prod W]
      Prod.fst := by
    filter_upwards [hae0] with p hp
    show onePath I T E p.1 p.2 (Set.projIcc (0 : ℝ) (T : ℝ) T.2 0) = p.1
    rw [h0]
    exact Girsanov.onePath_zeroPt I hF p.1 hp
  have hid : (fun z : Phase => (I.geom.wrap z.1, z.2)) =ᵐ[initialMeasure fIn] id := by
    have hdomF : ∀ z : Phase, z ∉ I.geom.domain → fIn z = 0 := fun z hz => hI.2.2.2.1 z hz
    unfold initialMeasure
    have hmeas : Measurable (fun z : Phase => ENNReal.ofReal (fIn z)) :=
      ENNReal.measurable_ofReal.comp hI.1
    rw [Filter.EventuallyEq, ae_withDensity_iff (f := fun z : Phase => ENNReal.ofReal (fIn z)) hmeas]
    refine ae_of_all _ fun z hz => ?_
    have hzd : z ∈ I.geom.domain := by
      by_contra h
      apply hz
      simp [hdomF z h]
    exact wrap_eq_of_mem_domain I.geom hzd
  have hev : Measurable (fun γ : C(Set.Icc (0 : ℝ) (T : ℝ), Phase) =>
      γ (Set.projIcc (0 : ℝ) (T : ℝ) T.2 0)) := ContinuousMap.measurable_eval _
  have hF' := onePath_aemeasurable I T fIn E W hW ℓ hF
  unfold margAt onePathLaw
  rw [AEMeasurable.map_map_of_aemeasurable hev.aemeasurable hF', Measure.map_congr hgen,
    Measure.map_fst_prod, measure_univ, one_smul, Measure.map_congr hid, Measure.map_id]


/-! ### Causality of the one-particle path -/

/-- The one-particle hypotheses on `[0,T]` restrict to `[0,s]` for `0 ≤ s ≤ T`. -/
theorem oneField_of_le {T s : ℝ} {E : ℝ → Pos → Pos} {ℓ : ℝ → ℝ} (hF : OneField T E ℓ)
    (hs0 : 0 ≤ s) (hs : s ≤ T) : OneField s E ℓ where
  cont := hF.cont.mono (prod_mono (Icc_subset_Icc le_rfl hs) subset_rfl)
  ℓint := hF.ℓint.mono_set (by
    rw [uIcc_of_le hs0, uIcc_of_le (hs0.trans hs)]
    exact Icc_subset_Icc le_rfl hs)
  ℓnn := fun t ht => hF.ℓnn t ⟨ht.1, ht.2.trans hs⟩
  lip := fun t ht => hF.lip t ⟨ht.1, ht.2.trans hs⟩

/-- Restricting the right endpoint of the integral form of the one-particle equation. -/
theorem oneEq_mono {E : ℝ → Pos → Pos} {c : ℝ} {n : ℝ → Pos} {a b b' : ℝ} {γ : ℝ → Phase}
    (hγ : OneEq E c n a b γ) (hb : b' ≤ b) : OneEq E c n a b' γ := by
  obtain ⟨hc, hall⟩ := hγ
  exact ⟨hc.mono (Icc_subset_Icc le_rfl hb), fun t ht => hall t ⟨ht.1, ht.2.trans hb⟩⟩

/-- The one-particle equation only sees the noise on its own interval `[a,b]`. -/
theorem oneEq_congr_noise {E : ℝ → Pos → Pos} {c : ℝ} {n n' : ℝ → Pos} {a b : ℝ}
    {γ : ℝ → Phase} (h : ∀ t ∈ Icc a b, n t = n' t) (hγ : OneEq E c n a b γ) :
    OneEq E c n' a b γ := by
  obtain ⟨hc, hall⟩ := hγ
  refine ⟨hc, fun t ht => ?_⟩
  obtain ⟨h1, h2⟩ := hall t ht
  have ha : a ∈ Icc a b := ⟨le_rfl, ht.1.trans ht.2⟩
  refine ⟨h1, ?_⟩
  rw [h2, h t ht, h a ha]

/-- **Causality.** The one-particle path at time `t ≤ s` depends only on the noise on `[0,s]`. -/
theorem onePath_causal (I : Interaction) {T : ℝ≥0} {E : ℝ → Pos → Pos} {ℓ : ℝ → ℝ}
    (hF : OneField (T : ℝ) E ℓ) {w w' : C(ℝ≥0, Pos)} (hw0 : w 0 = 0) (hw0' : w' 0 = 0)
    (z0 : Phase) {s : ℝ≥0} (hs : s ≤ T)
    (hwr : ∀ r ∈ Icc (0 : ℝ) s, noiseAt w r = noiseAt w' r)
    (t : Icc (0 : ℝ) (T : ℝ)) (hts : (t : ℝ) ≤ s) :
    onePath I T E z0 w t = onePath I T E z0 w' t := by
  obtain ⟨γ, hγ, -⟩ := onePath_exists_unique (I := I) hF hw0 z0
  obtain ⟨γ', hγ', -⟩ := onePath_exists_unique (I := I) hF hw0' z0
  have hγe := (isOneParticleSol_iff hF hw0 z0 γ).1 hγ
  have hγe' := (isOneParticleSol_iff hF hw0' z0 γ').1 hγ'
  have hsR : (s : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.2 hs
  have hs0 : (0 : ℝ) ≤ (s : ℝ) := NNReal.coe_nonneg s
  have hF' : OneField (s : ℝ) E ℓ := oneField_of_le hF hs0 hsR
  have h1 := oneEq_mono hγe.1 (E := E) (n := fun r => noiseAt w r) (b' := (s : ℝ)) hsR
  have h2 := oneEq_mono hγe'.1 (E := E) (n := fun r => noiseAt w' r) (b' := (s : ℝ)) hsR
  have h2' := oneEq_congr_noise (fun r hr => (hwr r hr).symm) h2
  have hγ0 : γ 0 = γ' 0 := by rw [hγe.2, hγe'.2]
  have key := oneEq_global_unique hF' hs0 h1 h2' hγ0
  rw [onePath_apply_eq hF hw0 hγe.1 hγe.2 t, onePath_apply_eq hF hw0' hγe'.1 hγe'.2 t]
  exact key (t : ℝ) ⟨t.2.1, hts⟩

/-! ### Stage 2: the stopped one-particle system -/

section Stopped

open VPFPChaos.Dynkin

/-- The unstopped history functional: the one-particle solution at the clamped time `t`, computed
from the initial phase and the (zero-shifted) noise of the sample. -/
noncomputable def oneHist (I : Interaction) (T : ℝ≥0) (E : ℝ → Pos → Pos) (t : ℝ≥0)
    (q : Samp Phase 1) : Fin 1 → Phase :=
  fun i => onePath I T E q.1 (Girsanov.shiftZero (q.2 i)) (Set.projIcc (0 : ℝ) (T : ℝ) T.2 (t : ℝ))

/-- The unstopped one-particle process at time `t`, driven by the noise paths of the sample. -/
noncomputable def oneProc (I : Interaction) (T : ℝ≥0) (E : ℝ → Pos → Pos) (t : ℝ≥0)
    (p : Samp Phase 1) : Fin 1 → Phase :=
  oneHist I T E t p

/-- The clamped time is `min t T`. -/
theorem projIcc_coe_eq (T t : ℝ≥0) :
    ((Set.projIcc (0 : ℝ) (T : ℝ) T.2 (t : ℝ) : Set.Icc (0 : ℝ) (T : ℝ)) : ℝ) =
      min (t : ℝ) (T : ℝ) := by
  show max (0 : ℝ) (min (T : ℝ) (t : ℝ)) = min (t : ℝ) (T : ℝ)
  rw [min_comm]
  exact max_eq_right (le_min t.2 T.2)

/-- The stopped history depends only on the stopped noise: the one-particle solution at the clamped
time `t` is unchanged when the noise path is stopped at `t`. -/
theorem oneHist_past (I : Interaction) {T : ℝ≥0} {E : ℝ → Pos → Pos} {ℓ : ℝ → ℝ}
    (hF : OneField (T : ℝ) E ℓ) (t : ℝ≥0) (p : Samp Phase 1) :
    oneProc I T E t p = fun i => onePath I T E p.1 (Girsanov.shiftZero (stopPath t (p.2 i)))
      (Set.projIcc (0 : ℝ) (T : ℝ) T.2 (t : ℝ)) := by
  funext i
  refine onePath_causal I hF (Girsanov.shiftZero_zero _) (Girsanov.shiftZero_zero _) p.1 (min_le_right t T) ?_ _ ?_
  · intro r hr
    have hrt : r.toNNReal ≤ t := by
      refine Real.toNNReal_le_iff_le_coe.2 ?_
      have h1 : (((min t T : ℝ≥0)) : ℝ) = min (t : ℝ) (T : ℝ) := NNReal.coe_min t T
      have h2 : min (t : ℝ) (T : ℝ) ≤ (t : ℝ) := min_le_left _ _
      rw [h1] at hr
      exact hr.2.trans h2
    simp [noiseAt, Girsanov.shiftZero, stopPath, hrt]
  · rw [projIcc_coe_eq, NNReal.coe_min]

/-- The history functional is jointly measurable in the sample. -/
theorem measurable_oneHist (I : Interaction) {T : ℝ≥0} {E : ℝ → Pos → Pos} {ℓ : ℝ → ℝ}
    (hF : OneField (T : ℝ) E ℓ) (t : ℝ≥0) : Measurable (oneHist I T E t) :=
  Measurable.of_eval fun i => (ContinuousMap.measurable_eval
      (Set.projIcc (0 : ℝ) (T : ℝ) T.2 (t : ℝ))).comp ((Girsanov.measurable_onePathS I hF).comp
    (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)))

/-- The unstopped one-particle process is adapted to the filtration. -/
theorem oneProc_adapted (I : Interaction) {T : ℝ≥0} {E : ℝ → Pos → Pos} {ℓ : ℝ → ℝ}
    (hF : OneField (T : ℝ) E ℓ) (t : ℝ≥0) : Measurable[filt t] (oneProc I T E t) := by
  have heq : oneProc I T E t = oneHist I T E t ∘ past t := funext fun p => by
    rw [oneHist_past I hF t p]
    rfl
  rw [heq]
  exact (measurable_oneHist I hF t).comp (comap_measurable (past t))

/-- The unstopped one-particle process is continuous in time. -/
theorem oneProc_cont (I : Interaction) (T : ℝ≥0) (E : ℝ → Pos → Pos) (p : Samp Phase 1) :
    Continuous fun t : ℝ≥0 => oneProc I T E t p := by
  refine continuous_pi fun i => ?_
  exact (onePath I T E p.1 (Girsanov.shiftZero (p.2 i))).continuous.comp
    (continuous_projIcc.comp NNReal.continuous_coe)

/-- The unstopped process is jointly measurable in time and sample. -/
theorem oneProc_joint (I : Interaction) {T : ℝ≥0} {E : ℝ → Pos → Pos} {ℓ : ℝ → ℝ}
    (hF : OneField (T : ℝ) E ℓ) :
    Measurable fun q : ℝ≥0 × Samp Phase 1 => oneProc I T E q.1 q.2 :=
  measurable_uncurry_of_continuous_of_measurable (fun p => oneProc_cont I T E p)
    (fun t => (oneProc_adapted I hF t).mono (filt_le t) le_rfl)

/-- The drift `E` at the clamped time, as a function of the time and the position. -/
noncomputable def oneDrift (T : ℝ≥0) (E : ℝ → Pos → Pos) (t : ℝ≥0) (x : Pos) : Pos :=
  E (Set.projIcc (0 : ℝ) (T : ℝ) T.2 (t : ℝ) : ℝ) x

/-- The drift is jointly continuous in the real time and the position. -/
theorem continuous_oneDrift {T : ℝ≥0} {E : ℝ → Pos → Pos} {ℓ : ℝ → ℝ}
    (hF : OneField (T : ℝ) E ℓ) :
    Continuous fun q : ℝ × Pos => E (Set.projIcc (0 : ℝ) (T : ℝ) T.2 q.1 : ℝ) q.2 :=
  hF.cont.comp_continuous
    (f := fun q : ℝ × Pos => ((Set.projIcc (0 : ℝ) (T : ℝ) T.2 q.1 : ℝ), q.2))
    ((continuous_subtypeVal.comp (continuous_projIcc.comp continuous_fst)).prodMk continuous_snd)
    (fun q => ⟨(Set.projIcc (0 : ℝ) (T : ℝ) T.2 q.1).2, Set.mem_univ _⟩)

/-- The closed set of velocities of norm at least `M` (for the single particle). -/
def hitSet (M : ℝ) : Set (Fin 1 → Phase) := {z | M ≤ ‖(z 0).2‖}

/-- The set `hitSet M` is closed. -/
theorem isClosed_hitSet (M : ℝ) : IsClosed (hitSet M) :=
  isClosed_le continuous_const (continuous_snd.comp (continuous_apply 0)).norm

/-- The first time the velocity of the unstopped process reaches `M`. -/
theorem isStopTime_hit (I : Interaction) {T : ℝ≥0} {E : ℝ → Pos → Pos} {ℓ : ℝ → ℝ}
    (hF : OneField (T : ℝ) E ℓ) (M : ℝ) :
    IsStopTime (fun p : Samp Phase 1 => ⨅ (t : ℝ≥0) (_ : oneProc I T E t p ∈ hitSet M),
      (t : ℝ≥0∞)) :=
  isStopTime_hitting (oneProc I T E) (fun t => oneProc_adapted I hF t)
    (fun p => oneProc_cont I T E p) (fun _ => hitSet M) (fun _ => isClosed_hitSet M)
    (fun _ => measurable_const)

/-- The hitting time clamped at the horizon `T`. -/
theorem isStopTime_clamp {U : Type*} [MeasurableSpace U] {N : ℕ} {hit : Samp U N → ℝ≥0∞}
    (hstop : IsStopTime hit) (T : ℝ≥0) :
    IsStopTime (fun p => min (hit p) (T : ℝ≥0∞)) := by
  intro t
  by_cases ht : (T : ℝ≥0∞) ≤ (t : ℝ≥0∞)
  · have hset : {p | min (hit p) (T : ℝ≥0∞) ≤ (t : ℝ≥0∞)} = Set.univ := by
      ext p
      exact ⟨fun _ => trivial, fun _ => min_le_right _ _ |>.trans ht⟩
    rw [hset]
    exact MeasurableSet.univ
  · have hset : {p | min (hit p) (T : ℝ≥0∞) ≤ (t : ℝ≥0∞)} = {p | hit p ≤ (t : ℝ≥0∞)} := by
      ext p
      simp only [Set.mem_ofPred_eq, min_le_iff]
      exact ⟨fun h => h.resolve_right ht, fun h => Or.inl h⟩
    rw [hset]
    exact hstop t

end Stopped



/-! ### The stopping time and the stopped one-particle system -/

section StoppedOne

open VPFPChaos.Dynkin Classical

/-- The stopping time of the stopped system: the first time the velocity reaches `M`, capped at the
horizon `T`. -/
noncomputable def oneStop (I : Interaction) (T : ℝ≥0) (E : ℝ → Pos → Pos) (M : ℝ)
    (p : Samp Phase 1) : ℝ≥0∞ :=
  min (⨅ (t : ℝ≥0) (_ : oneProc I T E t p ∈ hitSet M), (t : ℝ≥0∞)) (T : ℝ≥0∞)

/-- The stopping time `oneStop` is a stopping time. -/
theorem isStopTime_oneStop (I : Interaction) {T : ℝ≥0} {E : ℝ → Pos → Pos} {ℓ : ℝ → ℝ}
    (hF : OneField (T : ℝ) E ℓ) (M : ℝ) : IsStopTime (oneStop I T E M) :=
  isStopTime_clamp (isStopTime_hit I hF M) T

/-- The stopping time is at most the horizon. -/
theorem oneStop_le (I : Interaction) (T : ℝ≥0) (E : ℝ → Pos → Pos) (M : ℝ) (p : Samp Phase 1) :
    oneStop I T E M p ≤ (T : ℝ≥0∞) :=
  min_le_right _ _

/-- Before the stopping time the velocity of the unstopped process is at most `M`. -/
theorem norm_oneProc_le (I : Interaction) (T : ℝ≥0) (E : ℝ → Pos → Pos) (M : ℝ)
    (p : Samp Phase 1) (s : ℝ≥0) (hs : (s : ℝ≥0∞) < oneStop I T E M p) (i : Fin 1) :
    ‖(oneProc I T E s p i).2‖ ≤ M := by
  obtain rfl : i = 0 := Subsingleton.elim _ _
  have hlt : (s : ℝ≥0∞) < ⨅ (t : ℝ≥0) (_ : oneProc I T E t p ∈ hitSet M), (t : ℝ≥0∞) :=
    lt_of_lt_of_le hs (min_le_left _ _)
  by_contra hc
  have hc' : M < ‖(oneProc I T E s p 0).2‖ := not_le.1 hc
  have hmem : oneProc I T E s p ∈ hitSet M := hc'.le
  have hle := iInf₂_le (f := fun (t : ℝ≥0) (_ : oneProc I T E t p ∈ hitSet M) => (t : ℝ≥0∞)) s hmem
  exact absurd hlt (not_lt.2 hle)

/-- The one-particle solution in real time, for the noise of a sample. -/
theorem oneProc_sol (I : Interaction) {T : ℝ≥0} {E : ℝ → Pos → Pos} {ℓ : ℝ → ℝ}
    (hF : OneField (T : ℝ) E ℓ) (p : Samp Phase 1) (i : Fin 1) :
    ∃ γ : ℝ → Phase, OneEq E (Real.sqrt (2 * I.σ))
        (fun r => noiseAt (Girsanov.shiftZero (p.2 i)) r) 0 (T : ℝ) γ ∧ γ 0 = p.1 ∧
      ∀ τ : ℝ≥0, (τ : ℝ) ≤ T → oneProc I T E τ p i = γ τ := by
  obtain ⟨γ, hγ, -⟩ := onePath_exists_unique (I := I) hF (Girsanov.shiftZero_zero (p.2 i)) p.1
  have hγe := (isOneParticleSol_iff hF (Girsanov.shiftZero_zero (p.2 i)) p.1 γ).1 hγ
  refine ⟨γ, hγe.1, hγe.2, fun τ hτ => ?_⟩
  show onePath I T E p.1 (Girsanov.shiftZero (p.2 i))
    (Set.projIcc (0 : ℝ) (T : ℝ) T.2 (τ : ℝ)) = γ τ
  rw [onePath_apply_eq hF (Girsanov.shiftZero_zero (p.2 i)) hγe.1 hγe.2]
  congr 1
  rw [projIcc_coe_eq, min_eq_left hτ]

/-- The stopped time's clamp stays inside the horizon. -/
theorem stopT_le_horizon (I : Interaction) (T : ℝ≥0) (E : ℝ → Pos → Pos) (M : ℝ) (p : Samp Phase 1)
    (t : ℝ≥0) : (stopT (oneStop I T E M p) t : ℝ) ≤ T := by
  have hm : min (t : ℝ≥0∞) (oneStop I T E M p) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.coe_ne_top ((min_le_right _ _).trans (oneStop_le I T E M p))
  have h : stopT (oneStop I T E M p) t ≤ T :=
    (toNNReal_le_iff_coe' hm T).2 ((min_le_right _ _).trans (oneStop_le I T E M p))
  exact_mod_cast h

/-- Position identity of the stopped one-particle system (holds for every sample). -/
theorem oneStop_position (I : Interaction) {T : ℝ≥0} {E : ℝ → Pos → Pos} {ℓ : ℝ → ℝ}
    (hF : OneField (T : ℝ) E ℓ) (M : ℝ) (p : Samp Phase 1) (t : ℝ≥0) (i : Fin 1) :
    (oneProc I T E (stopT (oneStop I T E M p) t) p i).1 =
      (oneProc I T E (stopT (oneStop I T E M p) 0) p i).1 + ∫ u in (0 : ℝ)..(t : ℝ),
        (if live (oneStop I T E M p) u then (oneProc I T E (stopT (oneStop I T E M p) u.toNNReal) p i).2
          else 0) := by
  set ζ := oneStop I T E M p with hζ
  rw [stopT_zero']
  have hcongr : ∀ u : ℝ, (if live ζ u then (oneProc I T E (stopT ζ u.toNNReal) p i).2 else 0) =
      (if live ζ u then (oneProc I T E u.toNNReal p i).2 else 0) :=
    fun u => live_stopT_congr u (fun s => (oneProc I T E s p i).2)
  rw [intervalIntegral.integral_congr (fun u _ => hcongr u)]
  have hg : Continuous fun u : ℝ => (oneProc I T E u.toNNReal p i).2 :=
    continuous_snd.comp (continuous_apply i |>.comp ((oneProc_cont I T E p).comp continuous_real_toNNReal))
  rw [live_integral_stopT (ζ' := ζ) t hg]
  obtain ⟨γ, hγ, hγ0, hγτ⟩ := oneProc_sol I hF p i
  have hτT : (stopT ζ t : ℝ) ≤ T := stopT_le_horizon I T E M p t
  have h0 : oneProc I T E 0 p i = γ 0 := by simpa using hγτ 0 (by simp)
  rw [h0, hγτ (stopT ζ t) hτT]
  have hint : ∫ u in (0 : ℝ)..((stopT ζ t : ℝ≥0) : ℝ), (oneProc I T E u.toNNReal p i).2 =
      ∫ u in (0 : ℝ)..((stopT ζ t : ℝ≥0) : ℝ), (γ u).2 := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ (stopT ζ t : ℝ))] at hu
    have hu0 : (0 : ℝ) ≤ u := hu.1
    have hT : (u.toNNReal : ℝ) ≤ T := by
      rw [Real.coe_toNNReal u hu0]
      exact hu.2.trans hτT
    simp only [hγτ u.toNNReal hT, Real.coe_toNNReal u hu0]
  rw [hint]
  have hOE := (hγ.2 (stopT ζ t : ℝ) ⟨(stopT ζ t).2, hτT⟩).1
  rw [hOE]

end StoppedOne



/-! ### Velocity identity of the stopped one-particle system -/

section StoppedVel

open VPFPChaos.Dynkin Classical

/-- The noise increment of the shifted path, read at the stopped time. -/
theorem noise_shift_stop (p : Samp Phase 1) (i : Fin 1) (τ : ℝ≥0) :
    noiseAt (Girsanov.shiftZero (p.2 i)) (τ : ℝ) = p.2 i τ - p.2 i 0 := by
  simp [noiseAt, Girsanov.shiftZero]

/-- The noise increment of the shifted path at time `0` vanishes. -/
theorem noise_shift_zero (p : Samp Phase 1) (i : Fin 1) :
    noiseAt (Girsanov.shiftZero (p.2 i)) 0 = 0 := by
  simp [noiseAt, Girsanov.shiftZero]

/-- Velocity identity of the stopped one-particle system (holds for every sample). -/
theorem oneStop_velocity (I : Interaction) {T : ℝ≥0} {E : ℝ → Pos → Pos} {ℓ : ℝ → ℝ}
    (hF : OneField (T : ℝ) E ℓ) (M : ℝ) (p : Samp Phase 1) (t : ℝ≥0) (i : Fin 1) :
    (oneProc I T E (stopT (oneStop I T E M p) t) p i).2 =
      (oneProc I T E (stopT (oneStop I T E M p) 0) p i).2 +
      (∫ u in (0 : ℝ)..(t : ℝ), (if live (oneStop I T E M p) u then
        oneDrift T E u.toNNReal ((oneProc I T E u.toNNReal p i).1) else 0)) +
      Real.sqrt (2 * I.σ) • (p.2 (Fin.castLE (le_refl 1) i) (stopT (oneStop I T E M p) t) -
        p.2 (Fin.castLE (le_refl 1) i) 0) := by
  have hc : Fin.castLE (le_refl 1) i = i := Subsingleton.elim _ _
  rw [hc, stopT_zero']
  set ζ := oneStop I T E M p with hζ
  have hg : Continuous fun u : ℝ => oneDrift T E u.toNNReal ((oneProc I T E u.toNNReal p i).1) :=
    (continuous_oneDrift hF).comp ((NNReal.continuous_coe.comp continuous_real_toNNReal).prodMk
      (continuous_fst.comp ((continuous_apply i).comp
        ((oneProc_cont I T E p).comp continuous_real_toNNReal))))
  rw [live_integral_stopT (ζ' := ζ) t hg]
  obtain ⟨γ, hγ, hγ0, hγτ⟩ := oneProc_sol I hF p i
  have hτT : (stopT ζ t : ℝ) ≤ T := stopT_le_horizon I T E M p t
  have h0 : oneProc I T E 0 p i = γ 0 := by simpa using hγτ 0 (by simp)
  rw [h0, hγτ (stopT ζ t) hτT]
  have hint : ∫ u in (0 : ℝ)..((stopT ζ t : ℝ≥0) : ℝ),
      oneDrift T E u.toNNReal ((oneProc I T E u.toNNReal p i).1) =
      ∫ u in (0 : ℝ)..((stopT ζ t : ℝ≥0) : ℝ), E u (γ u).1 := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ (stopT ζ t : ℝ))] at hu
    have hu0 : (0 : ℝ) ≤ u := hu.1
    have hT : (u.toNNReal : ℝ) ≤ T := by
      rw [Real.coe_toNNReal u hu0]
      exact hu.2.trans hτT
    have hpc : ((Set.projIcc (0 : ℝ) (T : ℝ) T.2 u : Set.Icc (0 : ℝ) (T : ℝ)) : ℝ) = u :=
      congrArg Subtype.val (Set.projIcc_of_mem T.2 ⟨hu0, hu.2.trans hτT⟩)
    simp only [oneDrift, Real.coe_toNNReal u hu0, hpc, hγτ u.toNNReal hT]
  rw [hint]
  have hOE := (hγ.2 (stopT ζ t : ℝ) ⟨(stopT ζ t).2, hτT⟩).2
  beta_reduce at hOE
  rw [hOE, noise_shift_stop p i (stopT ζ t), noise_shift_zero p i, sub_zero]

end StoppedVel



/-! ### The stopped one-particle system is a `StoppedSys` -/

section StoppedSysOne

open VPFPChaos.Dynkin Classical

/-- The drift is continuous in the position, at a fixed time. -/
theorem continuous_oneDrift_fix {T : ℝ≥0} {E : ℝ → Pos → Pos} {ℓ : ℝ → ℝ}
    (hF : OneField (T : ℝ) E ℓ) (t : ℝ≥0) : Continuous (oneDrift T E t) :=
  (continuous_oneDrift hF).comp (continuous_const.prodMk continuous_id)

/-- **The stopped one-particle system** (blueprint `DYNKIN` input for `N = k = 1`): the unstopped
path frozen at `ζ_M ∧ T`, with drift `E` at the clamped time, velocity bounded by `M` before the
stopping time, and drift bounded by `max Mb 0`. -/
theorem stoppedSys_one (I : Interaction) {T : ℝ≥0} {E : ℝ → Pos → Pos} {ℓ : ℝ → ℝ}
    (hF : OneField (T : ℝ) E ℓ) {Mb : ℝ} (hb : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos, ‖E t x‖ ≤ Mb)
    {ν : Measure Phase} {W : Measure C(ℝ≥0, Pos)} {M : ℝ} (hM0 : 0 ≤ M) :
    StoppedSys (le_refl 1) I.σ ν W (oneStop I T E M)
      (fun t p => oneProc I T E (stopT (oneStop I T E M p) t) p)
      (fun t p i => oneDrift T E t ((oneProc I T E t p i).1)) (max Mb 0) M := by
  refine
    { C_nonneg := le_max_right _ _
      M_nonneg := hM0
      stop := isStopTime_oneStop I hF M
      adapted := ?_
      cont := ?_
      frozen := ?_
      b_meas := ?_
      b_adapted := ?_
      b_cont := ?_
      b_bdd := ?_
      v_bdd := ?_
      position := ?_
      velocity := ?_ }
  · intro t
    have hSA : MeasureTheory.StronglyAdapted (sampFilt Phase 1) (fun s p => oneProc I T E s p) :=
      fun s => (oneProc_adapted I hF s).stronglyMeasurable
    have hSP := hSA.isStronglyProgressive_of_continuous (fun p => oneProc_cont I T E p)
    have hτ := isStoppingTime_stopT' (isStopTime_oneStop I hF M) t
    have hle : ∀ p, ((stopT (oneStop I T E M p) t : ℝ≥0) : WithTop ℝ≥0) ≤
        ((t : ℝ≥0) : WithTop ℝ≥0) :=
      fun p => WithTop.coe_le_coe.2 (stopT_le' _ t)
    have hSM := MeasureTheory.stronglyMeasurable_stoppedValue_of_le hSP hτ hle
    exact hSM.measurable
  · intro p
    exact (oneProc_cont I T E p).comp (stopT_continuous' _)
  · intro p t ht
    have hne : oneStop I T E M p ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.coe_ne_top (oneStop_le I T E M p)
    show oneProc I T E (stopT (oneStop I T E M p) t) p =
      oneProc I T E (stopT (oneStop I T E M p) (oneStop I T E M p).toNNReal) p
    rw [stopT_eq_of_le' ht, stopT_eq_of_le' (ENNReal.coe_toNNReal hne).symm.le]
  · refine Measurable.of_eval fun i => ?_
    exact (continuous_oneDrift hF).measurable.comp
      ((NNReal.continuous_coe.measurable.comp measurable_fst).prodMk
        (measurable_fst.comp ((measurable_pi_apply i).comp (oneProc_joint I hF))))
  · intro t
    refine measurable_fn_fin fun i => ?_
    exact (continuous_oneDrift_fix hF t).measurable.comp
      (measurable_fst.comp ((measurable_pi_apply i).comp (oneProc_adapted I hF t)))
  · intro p s _
    refine continuousAt_pi.2 fun i => ?_
    exact ((continuous_oneDrift hF).comp ((NNReal.continuous_coe).prodMk
      (continuous_fst.comp ((continuous_apply i).comp (oneProc_cont I T E p))))).continuousAt
  · intro p s i _
    exact (hb _ (Set.projIcc (0 : ℝ) (T : ℝ) T.2 (s : ℝ)).2 _).trans (le_max_left _ _)
  · intro p s i hs
    show ‖(oneProc I T E (stopT (oneStop I T E M p) s) p i).2‖ ≤ M
    rw [stopT_of_lt' hs]
    exact norm_oneProc_le I T E M p s hs i
  · exact ae_of_all _ fun p t i => oneStop_position I hF M p t i
  · exact ae_of_all _ fun p t i => oneStop_velocity I hF M p t i

end StoppedSysOne



/-! ### Stage 3: the one-particle test function and its generator -/

section Dynkin3

open VPFPChaos.Dynkin Classical

/-- The one-particle generator `v·∇ₓφ + b·∇ᵥφ + σΔᵥφ` at a phase point with drift `b`. -/
noncomputable def pdeGen (σ : ℝ) (φ : Phase → ℝ) (z : Phase) (b : Pos) : ℝ :=
  inner ℝ z.2 (gradient (fun x => φ (x, z.2)) z.1)
    + inner ℝ b (gradient (fun v => φ (z.1, v)) z.2)
    + σ * Laplacian.laplacian (fun v => φ (z.1, v)) z.2

/-- The Dynkin generator of `φ ∘ (z ↦ z 0)` is the one-particle generator. -/
theorem genK_one (σ : ℝ) (φ : Phase → ℝ) (z : Fin 1 → Phase) (β : Fin 1 → Pos) :
    genK σ (fun z : Fin 1 → Phase => φ (z 0)) z β = pdeGen σ φ (z 0) (β 0) := by
  simp [genK, pdeGen, Fin.sum_univ_one, Function.update_self]

/-- The one-particle generator vanishes when the velocity is outside the support radius. -/
theorem pdeGen_eq_zero (σ : ℝ) (φ : Phase → ℝ) {R : ℝ}
    (hR : ∀ z : Phase, R < ‖z.2‖ → φ z = 0) (z : Phase) (b : Pos) (hz : R < ‖z.2‖) :
    pdeGen σ φ z b = 0 := by
  have h1 : (fun x => φ (x, z.2)) = fun _ => 0 := funext fun x => hR _ hz
  have h2 : (fun v => φ (z.1, v)) =ᶠ[nhds z.2] fun _ => 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with v hv
    exact hR _ hv
  unfold pdeGen
  rw [h1, h2.gradient_eq, (InnerProductSpace.laplacian_congr_nhds h2).self_of_nhds]
  simp

/-- The unit coordinate isometry `(Fin 1 → Phase) ≃ₗᵢ Phase`, evaluating at the index `0`. -/
def phaseUnit : (Fin 1 → Phase) ≃ₗᵢ[ℝ] Phase where
  toFun := fun z => z 0
  invFun := fun v _ => v
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl
  left_inv := fun z => funext fun i => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rfl
  right_inv := fun _ => rfl
  norm_map' := fun z => le_antisymm (norm_le_pi_norm z 0)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => by
      obtain rfl : i = 0 := Subsingleton.elim _ _
      exact le_rfl)

/-- The one-particle test function is `C^3` with bounded derivatives. -/
theorem isC3b_phase {G : Geometry} {φ : Phase → ℝ} (hφ : IsPhaseTest G φ) :
    ∃ K : ℝ, IsC3b (fun z : Fin 1 → Phase => φ (z 0)) K := by
  have hsm := phaseSmooth_of_test hφ
  obtain ⟨hC, hk⟩ := hsm
  let e : (Fin 1 → Phase) ≃ₗᵢ[ℝ] Phase := phaseUnit
  have he : (fun z : Fin 1 → Phase => φ (z 0)) = φ ∘ e := rfl
  rw [he]
  obtain ⟨C0, h0⟩ := hk 0
  obtain ⟨C1, h1⟩ := hk 1
  obtain ⟨C2, h2⟩ := hk 2
  obtain ⟨C3, h3⟩ := hk 3
  refine ⟨max (max C0 C1) (max C2 C3), ?_⟩
  refine
    { contDiff := (hC.of_le (by simp)).comp e.toContinuousLinearEquiv.contDiff
      bound0 := fun z => ?_
      bound1 := fun z => ?_
      bound2 := fun z => ?_
      bound3 := fun z => ?_ }
  · have hz := h0 (e z)
    rw [norm_iteratedFDeriv_zero] at hz
    rw [← Real.norm_eq_abs]
    exact hz.trans ((le_max_left C0 C1).trans (le_max_left _ _))
  · rw [← norm_iteratedFDeriv_one, LinearIsometryEquiv.norm_iteratedFDeriv_comp_right]
    exact (h1 (e z)).trans ((le_max_right C0 C1).trans (le_max_left _ _))
  · rw [LinearIsometryEquiv.norm_iteratedFDeriv_comp_right]
    exact (h2 (e z)).trans ((le_max_left C2 C3).trans (le_max_right _ _))
  · rw [LinearIsometryEquiv.norm_iteratedFDeriv_comp_right]
    exact (h3 (e z)).trans ((le_max_right C2 C3).trans (le_max_right _ _))

/-- Uniform bound on the one-particle generator for a drift bounded by `C`: it vanishes outside the
velocity radius `R`, and is bounded by `K (R + C + 3|σ|)` inside it. -/
theorem genK_one_bound {φ : Phase → ℝ} {K : ℝ}
    (hψ : IsC3b (fun z : Fin 1 → Phase => φ (z 0)) K) (σ : ℝ) {R C : ℝ}
    (hR : ∀ z : Phase, R < ‖z.2‖ → φ z = 0) (hR0 : 0 ≤ R) (hC0 : 0 ≤ C)
    (z : Fin 1 → Phase) (β : Fin 1 → Pos) (hβ : ‖β 0‖ ≤ C) :
    |genK σ (fun z : Fin 1 → Phase => φ (z 0)) z β| ≤ K * (R + C + 3 * |σ|) := by
  have hK : 0 ≤ K := (abs_nonneg _).trans (hψ.bound0 0)
  have hB : 0 ≤ K * (R + C + 3 * |σ|) := mul_nonneg hK (by positivity)
  by_cases hc : R < ‖(z 0).2‖
  · rw [genK_one, pdeGen_eq_zero σ φ hR (z 0) (β 0) hc]
    simpa using hB
  · have hz : ∀ i, ‖(z i).2‖ ≤ R := fun i => by
      obtain rfl : i = 0 := Subsingleton.elim _ _
      exact not_lt.1 hc
    have hβ' : ∀ i, ‖β i‖ ≤ C := fun i => by
      obtain rfl : i = 0 := Subsingleton.elim _ _
      exact hβ
    have := abs_genK_le hψ σ z β hz hβ'
    simpa using this

end Dynkin3



/-! ### Stage 3: the Dynkin identity for the stopped system -/

section DynkinOneStop

open VPFPChaos.Dynkin Classical

/-- **The Dynkin identity for the stopped one-particle system** (blueprint `DYNKIN` with `N = k = 1`,
`c = 0`, `G = 1`, `s = 0`): the change of the expectation of `φ` on the stopped path equals the
expected integral of the generator over the live time interval. -/
theorem dynkin_oneStop (I : Interaction) {T : ℝ≥0} {E : ℝ → Pos → Pos} {ℓ : ℝ → ℝ}
    (hF : OneField (T : ℝ) E ℓ) {Mb : ℝ} (hb : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos, ‖E t x‖ ≤ Mb)
    {ν : Measure Phase} [IsFiniteMeasure ν] {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W)
    {φ : Phase → ℝ} {K : ℝ} (hψ : IsC3b (fun z : Fin 1 → Phase => φ (z 0)) K)
    {M : ℝ} (hM0 : 0 ≤ M) (t : ℝ≥0) :
    ∫ p, φ (oneProc I T E (stopT (oneStop I T E M p) t) p 0) ∂(Pr ν W) -
        ∫ p, φ (oneProc I T E (stopT (oneStop I T E M p) 0) p 0) ∂(Pr ν W) =
      ∫ p, (∫ u in (0 : ℝ)..(t : ℝ), (if live (oneStop I T E M p) u then
        genK I.σ (fun z : Fin 1 → Phase => φ (z 0))
          (oneProc I T E (stopT (oneStop I T E M p) u.toNNReal) p)
          (fun i => oneDrift T E u.toNNReal ((oneProc I T E u.toNNReal p i).1)) else 0)) ∂(Pr ν W) := by
  have hS := stoppedSys_one I hF hb (ν := ν) (W := W) (M := M) hM0
  have hc : KillRate (oneStop I T E M) (fun _ _ => (0 : ℝ)) 0 (fun _ _ => (0 : ℝ)) :=
    { nonneg := fun _ _ => le_rfl
      bdd := fun _ _ => le_rfl
      meas := measurable_const
      A_def := fun _ _ => by simp
      A_adapted := fun _ => measurable_const }
  have hd := dynkin_killed (A := fun _ _ => (0 : ℝ)) (s := 0) (t := t) hW hS I.σ_pos.le hc hψ
    (by positivity) (G := fun _ => (1 : ℝ)) measurable_const (B := 1) (fun _ => by simp)
  simpa using hd

end DynkinOneStop



/-! ### Stage 3: eventual agreement as `M → ∞` -/

section Limit3

open VPFPChaos.Dynkin Classical

/-- For each sample the velocity of the unstopped path is bounded, uniformly in time. -/
theorem oneProc_vel_bound (I : Interaction) (T : ℝ≥0) (E : ℝ → Pos → Pos) (p : Samp Phase 1) :
    ∃ B : ℝ, ∀ t : ℝ≥0, ‖(oneProc I T E t p 0).2‖ ≤ B := by
  have hcont : ContinuousOn
      (fun s : Set.Icc (0 : ℝ) (T : ℝ) =>
        ‖(onePath I T E p.1 (Girsanov.shiftZero (p.2 0)) s).2‖) univ :=
    ((continuous_snd.comp (onePath I T E p.1 (Girsanov.shiftZero (p.2 0))).continuous).norm).continuousOn
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hcont
  refine ⟨B, fun t => ?_⟩
  have h := hB (Set.projIcc (0 : ℝ) (T : ℝ) T.2 (t : ℝ)) (Set.mem_univ _)
  rw [norm_norm] at h
  exact h

/-- The projected horizon: `stopT` at the horizon is the identity on `[0,T]`. -/
theorem stopT_horizon (T t : ℝ≥0) (ht : t ≤ T) : stopT (T : ℝ≥0∞) t = t := by
  unfold stopT
  rw [min_eq_left (ENNReal.coe_le_coe.2 ht)]
  simp

/-- Once the hitting time is beyond the horizon the stopping time equals `T`. -/
theorem oneStop_eq_horizon (I : Interaction) (T : ℝ≥0) (E : ℝ → Pos → Pos) (p : Samp Phase 1)
    {M : ℝ} (hM : ∀ t : ℝ≥0, ‖(oneProc I T E t p 0).2‖ < M) :
    oneStop I T E M p = (T : ℝ≥0∞) := by
  have htop : (⨅ (t : ℝ≥0) (_ : oneProc I T E t p ∈ hitSet M), (t : ℝ≥0∞)) = ⊤ := by
    have hnot : ∀ t : ℝ≥0, oneProc I T E t p ∉ hitSet M := fun t h => by
      have h' : M ≤ ‖(oneProc I T E t p 0).2‖ := h
      exact absurd (hM t) (not_lt.2 h')
    simp [hnot]
  unfold oneStop
  rw [htop]
  simp

/-- On the horizon-stopping event the stopped path is the unstopped path on `[0,t]`. -/
theorem oneStop_stopT_eq (I : Interaction) (T : ℝ≥0) (E : ℝ → Pos → Pos) (p : Samp Phase 1)
    {M : ℝ} (hM : oneStop I T E M p = (T : ℝ≥0∞)) {t : ℝ≥0} (ht : t ≤ T) :
    stopT (oneStop I T E M p) t = t := by
  rw [hM]
  exact stopT_horizon T t ht

end Limit3



/-! ### Stage 4 support: periodicity, measurability, and transfer to the sample measure -/

section Transfer

open VPFPChaos.Dynkin Classical

/-- Every point differs from its wrapped image by a period. -/
theorem sub_wrap_mem_periods_gen (G : Geometry) (x : Pos) : x - G.wrap x ∈ G.periods := by
  cases G with
  | whole => simp [Geometry.wrap, Geometry.periods]
  | torus => exact sub_wrap_mem_periods x

/-- A function periodic under translation by `y` has periodic gradient. -/
theorem gradient_add_of_periodic {f : Pos → ℝ} {y : Pos} (hf : ∀ x, f (x + y) = f x) (x : Pos) :
    gradient f (x + y) = gradient f x := by
  have hfun : (fun u => f (u + y)) = f := funext hf
  have h2 : fderiv ℝ f (x + y) = fderiv ℝ f x := by
    rw [← fderiv_comp_add_right, hfun]
  unfold gradient
  rw [h2]

/-- A function periodic under translation by `y` has periodic Laplacian. -/
theorem laplacian_add_of_periodic {f : Pos → ℝ} {y : Pos} (hf : ∀ x, f (x + y) = f x) (x : Pos) :
    Laplacian.laplacian f (x + y) = Laplacian.laplacian f x := by
  have hfun : (fun u => f (u + y)) = f := funext hf
  have key : ∀ (g : Pos → ℝ) (a x : Pos),
      Laplacian.laplacian (fun u => g (u + a)) x = Laplacian.laplacian g (x + a) := by
    intro g a x
    simp only [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
      iteratedFDeriv_comp_add_right']
  rw [← key f y x, hfun]

/-- The generator is invariant under translating the position by a period. -/
theorem pdeOp_add_period (I : Interaction) (E' : Pos → Pos)
    (hE : ∀ x, ∀ y ∈ I.geom.periods, E' (x + y) = E' x) {φ : Phase → ℝ}
    (hφ : IsPeriodicPhase I.geom φ) (x v y : Pos) (hy : y ∈ I.geom.periods) :
    pdeOp I E' φ (x + y, v) = pdeOp I E' φ (x, v) := by
  have hf : ∀ u, (fun u => φ (u, v)) (u + y) = (fun u => φ (u, v)) u := fun u => hφ (u, v) y hy
  have hk : ∀ u, φ (x + y, u) = φ (x, u) := fun u => hφ (x, u) y hy
  have hk' : (fun u => φ (x + y, u)) = fun u => φ (x, u) := funext hk
  dsimp only [pdeOp]
  rw [gradient_add_of_periodic (f := fun u => φ (u, v)) hf x, hE x y hy, hk']

/-- The generator is invariant under the torus wrapping of the position. -/
theorem pdeOp_wrap (I : Interaction) (E' : Pos → Pos)
    (hE : ∀ x, ∀ y ∈ I.geom.periods, E' (x + y) = E' x) {φ : Phase → ℝ}
    (hφ : IsPeriodicPhase I.geom φ) (z : Phase) :
    pdeOp I E' φ (I.geom.wrap z.1, z.2) = pdeOp I E' φ z := by
  obtain ⟨x, v⟩ := z
  have h := pdeOp_add_period I E' hE hφ (I.geom.wrap x) v (x - I.geom.wrap x)
    (sub_wrap_mem_periods_gen I.geom x)
  rw [show I.geom.wrap x + (x - I.geom.wrap x) = x by abel] at h
  exact h.symm

/-- The one-particle generator of a test function is measurable on the phase space. -/
theorem measurable_pdeOp (I : Interaction) {φ : Phase → ℝ} (hφ : IsPhaseTest I.geom φ)
    (E' : Pos → Pos) (hE : Measurable E') :
    Measurable (fun z : Phase => pdeOp I E' φ z) := by
  obtain ⟨K, hψ⟩ := isC3b_phase hφ
  let ζ : Phase → ℝ × Samp Phase 1 := fun z => (0, (z, fun _ => 0))
  have hζ : Measurable ζ := measurable_const.prodMk (measurable_id.prodMk measurable_const)
  have hq : Measurable fun q : ℝ × Samp Phase 1 => q.2.1 :=
    measurable_fst.comp measurable_snd
  have hgm := measurable_genK_joint hψ I.σ
    (g := fun q : ℝ × Samp Phase 1 => fun _ : Fin 1 => q.2.1)
    (h := fun q : ℝ × Samp Phase 1 => fun _ : Fin 1 => E' q.2.1.1)
    (measurable_fn_fin fun _ => hq)
    (measurable_fn_fin fun _ => hE.comp (measurable_fst.comp (measurable_fst.comp measurable_snd)))
  have hfun : (fun z : Phase => pdeOp I E' φ z) = fun z =>
      genK I.σ (fun z : Fin 1 → Phase => φ (z 0))
        ((fun q : ℝ × Samp Phase 1 => fun _ : Fin 1 => q.2.1) (ζ z))
        ((fun q : ℝ × Samp Phase 1 => fun _ : Fin 1 => E' q.2.1.1) (ζ z)) := by
    funext z
    rw [genK_one]
    rfl
  rw [hfun]
  exact hgm.comp hζ

/-- Integral of a wrap-invariant function against the wrapped one-particle marginal. -/
theorem integral_margAt_inv (I : Interaction) (T : ℝ≥0) (fIn : Phase → ℝ) (E : ℝ → Pos → Pos)
    (W : Measure C(ℝ≥0, Pos)) [IsProbabilityMeasure (initialMeasure fIn)]
    [IsProbabilityMeasure W] {g : Phase → ℝ} (hg : Measurable g)
    (hgw : ∀ z : Phase, g (I.geom.wrap z.1, z.2) = g z) (t : ℝ) :
    ∫ z, g z ∂(margAt I T fIn E W t) =
      ∫ γ, g (γ (Set.projIcc (0 : ℝ) (T : ℝ) T.2 t)) ∂(onePathLaw I T fIn E W) := by
  have hev : Measurable (fun γ : C(Set.Icc (0 : ℝ) (T : ℝ), Phase) =>
      γ (Set.projIcc (0 : ℝ) (T : ℝ) T.2 t)) := ContinuousMap.measurable_eval _
  unfold margAt
  rw [integral_map (measurable_wrapPhase_marg I.geom).aemeasurable hg.aestronglyMeasurable,
    integral_map hev.aemeasurable ?_]
  · congr 1
    funext γ
    exact hgw _
  · exact (hg.comp (measurable_wrapPhase_marg I.geom)).aestronglyMeasurable

end Transfer



/-! ### Stage 4: the sample measure represents the wrapped marginal -/

section SampleTransfer

open VPFPChaos.Dynkin Classical

/-- **Transfer.** The one-particle marginal at time `t` is the law of the sample-driven process
at time `t`, evaluated at the first particle, for any measurable function of the phase. -/
theorem integral_onePathLaw_eq (I : Interaction) (T : ℝ≥0) (fIn : Phase → ℝ) (E : ℝ → Pos → Pos)
    {ℓ : ℝ → ℝ} (W : Measure C(ℝ≥0, Pos)) [IsProbabilityMeasure (initialMeasure fIn)]
    [IsProbabilityMeasure W] (hW : IsWienerMeasure W) (hF : OneField (T : ℝ) E ℓ)
    {g : Phase → ℝ} (hg : Measurable g) (t : ℝ≥0) :
    ∫ γ, g (γ (Set.projIcc (0 : ℝ) (T : ℝ) T.2 (t : ℝ))) ∂(onePathLaw I T fIn E W) =
      ∫ p : Samp Phase 1, g (oneProc I T E t p 0) ∂(Pr (N := 1) (initialMeasure fIn) W) := by
  have hW0 := wiener_ae_zero hW
  have hev : Measurable (fun γ : C(Set.Icc (0 : ℝ) (T : ℝ), Phase) =>
      γ (Set.projIcc (0 : ℝ) (T : ℝ) T.2 (t : ℝ))) := ContinuousMap.measurable_eval _
  have hSm := Girsanov.measurable_onePathS I hF
  have hae : AEMeasurable (fun p : Phase × C(ℝ≥0, Pos) => onePath I T E p.1 p.2)
      ((initialMeasure fIn).prod W) := onePath_aemeasurable_of T hF (initialMeasure fIn) W hW0
  have hΦ : Measurable (fun p : Samp Phase 1 => (p.1, p.2 0)) :=
    measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd)
  have hmap : (Pr (N := 1) (initialMeasure fIn) W).map (fun p : Samp Phase 1 => (p.1, p.2 0)) =
      (initialMeasure fIn).prod W := by
    have hpi := measurePreserving_piUnique (fun _ : Fin 1 => W)
    exact ((MeasurePreserving.id (initialMeasure fIn)).prod hpi).map_eq
  have hRHS1 : ∫ q, g (onePath I T E q.1 q.2 (Set.projIcc (0 : ℝ) (T : ℝ) T.2 (t : ℝ)))
      ∂((initialMeasure fIn).prod W) =
      ∫ q, g (onePath I T E q.1 (Girsanov.shiftZero q.2) (Set.projIcc (0 : ℝ) (T : ℝ) T.2 (t : ℝ)))
      ∂((initialMeasure fIn).prod W) := by
    refine integral_congr_ae ?_
    have hae2 : ∀ᵐ q ∂((initialMeasure fIn).prod W), q.2 0 = 0 :=
      (Measure.quasiMeasurePreserving_snd).ae hW0
    filter_upwards [hae2] with q hq
    rw [Girsanov.onePathS_of_zero I T E q.1 hq]
  have hRHS2 : ∫ q, g (onePath I T E q.1 (Girsanov.shiftZero q.2)
      (Set.projIcc (0 : ℝ) (T : ℝ) T.2 (t : ℝ))) ∂((initialMeasure fIn).prod W) =
      ∫ p : Samp Phase 1, g (oneProc I T E t p 0) ∂(Pr (N := 1) (initialMeasure fIn) W) := by
    rw [← hmap, integral_map hΦ.aemeasurable ?_]
    all_goals first
      | rfl
      | exact (hg.comp (hev.comp hSm)).aestronglyMeasurable
  unfold onePathLaw
  rw [integral_map hae ?_]
  all_goals first
    | exact hRHS1.trans hRHS2
    | exact (hg.comp hev).aestronglyMeasurable

/-- The one-particle marginal integral against the sample measure, for wrap-invariant `g`. -/
theorem integral_margAt_pr (I : Interaction) (T : ℝ≥0) (fIn : Phase → ℝ) (E : ℝ → Pos → Pos)
    {ℓ : ℝ → ℝ} (W : Measure C(ℝ≥0, Pos)) [IsProbabilityMeasure (initialMeasure fIn)]
    [IsProbabilityMeasure W] (hW : IsWienerMeasure W) (hF : OneField (T : ℝ) E ℓ)
    {g : Phase → ℝ} (hg : Measurable g)
    (hgw : ∀ z : Phase, g (I.geom.wrap z.1, z.2) = g z) (t : ℝ≥0) :
    ∫ z, g z ∂(margAt I T fIn E W (t : ℝ)) =
      ∫ p : Samp Phase 1, g (oneProc I T E t p 0) ∂(Pr (N := 1) (initialMeasure fIn) W) := by
  rw [integral_margAt_inv I T fIn E W hg hgw (t : ℝ)]
  exact integral_onePathLaw_eq I T fIn E W hW hF hg t

end SampleTransfer



/-! ### Stage 4: the limit `M → ∞` of the stopped observables -/

section LimitM

open VPFPChaos.Dynkin Classical Filter Topology

/-- The stopping time, clamped at the horizon, is measurable on the sample space. -/
theorem measurable_stopT_oneStop (I : Interaction) {T : ℝ≥0} {E : ℝ → Pos → Pos} {ℓ : ℝ → ℝ}
    (hF : OneField (T : ℝ) E ℓ) (M : ℝ) (s : ℝ≥0) :
    Measurable fun p : Samp Phase 1 => stopT (oneStop I T E M p) s := by
  have hζ : Measurable fun p : Samp Phase 1 => oneStop I T E M p :=
    measurable_stopTime' (isStopTime_oneStop I hF M)
  unfold stopT
  exact (measurable_const.min hζ).ennreal_toNNReal

/-- The observable `φ` of the stopped process at a fixed time `s ≤ T` converges, as `M → ∞`, to
its value on the unstopped process. -/
theorem tendsto_phi_stop (I : Interaction) {T : ℝ≥0} {E : ℝ → Pos → Pos} {ℓ : ℝ → ℝ}
    (hF : OneField (T : ℝ) E ℓ) {ν : Measure Phase} [IsFiniteMeasure ν]
    {W : Measure C(ℝ≥0, Pos)} [IsProbabilityMeasure W] {φ : Phase → ℝ} {K : ℝ}
    (hψ : IsC3b (fun z : Fin 1 → Phase => φ (z 0)) K) (s : ℝ≥0) (hs : (s : ℝ) ≤ T) :
    Tendsto (fun M : ℝ => ∫ p, φ (oneProc I T E (stopT (oneStop I T E M p) s) p 0)
        ∂(Pr (N := 1) ν W)) atTop
      (𝓝 (∫ p, φ (oneProc I T E s p 0) ∂(Pr (N := 1) ν W))) := by
  have hs' : s ≤ T := by exact_mod_cast hs
  have hψm : Measurable fun z : Fin 1 → Phase => φ (z 0) :=
    hψ.contDiff.continuous.measurable
  have hmeas : ∀ M : ℝ, Measurable fun p : Samp Phase 1 =>
      φ (oneProc I T E (stopT (oneStop I T E M p) s) p 0) := by
    intro M
    have hO : Measurable fun p : Samp Phase 1 => (stopT (oneStop I T E M p) s, p) :=
      (measurable_stopT_oneStop I hF M s).prodMk measurable_id
    exact hψm.comp ((oneProc_joint I hF).comp hO)
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => K)
    (Eventually.of_forall fun M => (hmeas M).aestronglyMeasurable)
    (Eventually.of_forall fun M => ae_of_all _ fun p => ?_) (integrable_const K)
    (ae_of_all _ fun p => ?_)
  · rw [Real.norm_eq_abs]
    exact hψ.bound0 _
  · obtain ⟨B, hB⟩ := oneProc_vel_bound I T E p
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop B] with M hM
    have hstop : oneStop I T E M p = (T : ℝ≥0∞) :=
      oneStop_eq_horizon I T E p (fun t => lt_of_le_of_lt (hB t) hM)
    rw [oneStop_stopT_eq I T E p hstop hs']

end LimitM



/-! ### Stage 4: the stopped time integrand and its measurability -/

section TimeInt

open VPFPChaos.Dynkin Classical Filter Topology

/-- The time integrand of the stopped Dynkin identity (live part of the generator). -/
noncomputable def stopInteg (I : Interaction) (T : ℝ≥0) (E : ℝ → Pos → Pos)
    (φ : Phase → ℝ) (M : ℝ) (p : Samp Phase 1) (u : ℝ) : ℝ :=
  if live (oneStop I T E M p) u then
    genK I.σ (fun z : Fin 1 → Phase => φ (z 0))
      (oneProc I T E (stopT (oneStop I T E M p) u.toNNReal) p)
      (fun i => oneDrift T E u.toNNReal ((oneProc I T E u.toNNReal p i).1))
  else 0

/-- Joint measurability in the time and the sample of the stopped time integrand. -/
theorem measurable_stopInteg (I : Interaction) {T : ℝ≥0} {E : ℝ → Pos → Pos} {ℓ : ℝ → ℝ}
    (hF : OneField (T : ℝ) E ℓ) {φ : Phase → ℝ} {K : ℝ}
    (hψ : IsC3b (fun z : Fin 1 → Phase => φ (z 0)) K) (M : ℝ) :
    Measurable fun q : ℝ × Samp Phase 1 => stopInteg I T E φ M q.2 q.1 := by
  have hζ : Measurable fun q : ℝ × Samp Phase 1 => oneStop I T E M q.2 :=
    (measurable_stopTime' (isStopTime_oneStop I hF M)).comp measurable_snd
  have hτ : Measurable fun q : ℝ × Samp Phase 1 => (q.1.toNNReal : ℝ≥0∞) :=
    (measurable_real_toNNReal.comp measurable_fst).coe_nnreal_ennreal
  have hst : Measurable fun q : ℝ × Samp Phase 1 => stopT (oneStop I T E M q.2) q.1.toNNReal := by
    unfold stopT
    exact ((hτ.min hζ)).ennreal_toNNReal
  have hO2 : Measurable fun q : ℝ × Samp Phase 1 => (q.1.toNNReal, q.2) :=
    (measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd
  have hJ : Measurable fun q : ℝ × Samp Phase 1 =>
      oneProc I T E (stopT (oneStop I T E M q.2) q.1.toNNReal) q.2 :=
    (oneProc_joint I hF).comp (hst.prodMk measurable_snd)
  have hJ0 : Measurable fun q : ℝ × Samp Phase 1 => oneProc I T E q.1.toNNReal q.2 :=
    (oneProc_joint I hF).comp hO2
  have hPosI : ∀ i : Fin 1, Measurable fun q : ℝ × Samp Phase 1 =>
      (oneProc I T E q.1.toNNReal q.2 i).1 :=
    fun i => measurable_fst.comp ((measurable_pi_apply i).comp hJ0)
  have hdrI : ∀ i : Fin 1, Measurable fun q : ℝ × Samp Phase 1 =>
      oneDrift T E q.1.toNNReal ((oneProc I T E q.1.toNNReal q.2 i).1) := fun i =>
    (continuous_oneDrift hF).measurable.comp
      ((NNReal.continuous_coe.measurable.comp (measurable_real_toNNReal.comp measurable_fst)).prodMk
        (hPosI i))
  have hgen := measurable_genK_joint hψ I.σ
    (g := fun q : ℝ × Samp Phase 1 => fun i : Fin 1 =>
      oneProc I T E (stopT (oneStop I T E M q.2) q.1.toNNReal) q.2 i)
    (h := fun q : ℝ × Samp Phase 1 => fun i : Fin 1 =>
      oneDrift T E q.1.toNNReal ((oneProc I T E q.1.toNNReal q.2 i).1))
    (measurable_fn_fin fun i => (measurable_pi_apply i).comp hJ)
    (measurable_fn_fin fun i => hdrI i)
  have hset : MeasurableSet {q : ℝ × Samp Phase 1 | live (oneStop I T E M q.2) q.1} :=
    measurableSet_lt (hτ.comp (measurable_fst.prodMk measurable_snd)) hζ
  exact Measurable.ite hset hgen measurable_const

/-- Measurability of the interval integral in the sample variable. -/
theorem measurable_intervalInt {β : Type*} [MeasurableSpace β] {f : ℝ × β → ℝ}
    (hf : Measurable f) (τ : ℝ≥0) :
    Measurable fun b : β => ∫ u in (0 : ℝ)..(τ : ℝ), f (u, b) := by
  simp only [intervalIntegral.integral_of_le (NNReal.coe_nonneg τ)]
  have hs : Measurable fun q : β × ℝ => f (q.2, q.1) := hf.comp measurable_swap
  exact (hs.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Set.Ioc 0 (τ : ℝ)))).measurable

end TimeInt



/-! ### Stage 4: the one-particle Dynkin identity, passed to the limit `M → ∞` -/

section Core

open VPFPChaos.Dynkin Classical Filter Topology

/-- The projection of a nonnegative time into `[0,T]` is the time itself. -/
theorem projIcc_toNNReal_eq {T : ℝ≥0} {u : ℝ} (hu : u ∈ Icc (0 : ℝ) T) :
    ((Set.projIcc (0 : ℝ) (T : ℝ) T.2 (u.toNNReal : ℝ) : Set.Icc (0 : ℝ) (T : ℝ)) : ℝ) = u := by
  rw [Real.coe_toNNReal u hu.1]
  show max (0 : ℝ) (min (T : ℝ) u) = u
  rw [min_eq_right hu.2, max_eq_right hu.1]

/-- **Core identity** (one particle, unstopped): the change of the expectation of `φ` along the
sample-driven process equals the expected integral of the generator `pdeOp`. -/
theorem core_identity (I : Interaction) {T : ℝ≥0} {E : ℝ → Pos → Pos} {ℓ : ℝ → ℝ}
    (hF : OneField (T : ℝ) E ℓ) {Mb : ℝ} (hb : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos, ‖E t x‖ ≤ Mb)
    {ν : Measure Phase} [IsFiniteMeasure ν] {W : Measure C(ℝ≥0, Pos)} [IsProbabilityMeasure W]
    (hW : IsWienerMeasure W) {φ : Phase → ℝ} (hφ : IsPhaseTest I.geom φ) (τ : ℝ≥0)
    (hτ : (τ : ℝ) ≤ T) :
    ∫ p, φ (oneProc I T E τ p 0) ∂(Pr (N := 1) ν W) -
        ∫ p, φ (oneProc I T E 0 p 0) ∂(Pr (N := 1) ν W) =
      ∫ p, (∫ u in (0 : ℝ)..(τ : ℝ), pdeOp I (E u) φ (oneProc I T E u.toNNReal p 0))
        ∂(Pr (N := 1) ν W) := by
  obtain ⟨K, hψ⟩ := isC3b_phase hφ
  obtain ⟨R0, hR0⟩ := hφ.2.2.1
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hψ.bound0 0)
  have hR : ∀ z : Phase, max R0 0 < ‖z.2‖ → φ z = 0 :=
    fun z hz => hR0 z (lt_of_le_of_lt (le_max_left _ _) hz)
  have hR0' : 0 ≤ max R0 0 := le_max_right _ _
  have hC0 : 0 ≤ max Mb 0 := le_max_right _ _
  have hdrift : ∀ (u : ℝ≥0) (x : Pos), ‖oneDrift T E u x‖ ≤ max Mb 0 := fun u x =>
    (hb _ (Set.projIcc (0 : ℝ) (T : ℝ) T.2 (u : ℝ)).2 x).trans (le_max_left _ _)
  have hbound : ∀ (M : ℝ) (p : Samp Phase 1) (u : ℝ),
      ‖stopInteg I T E φ M p u‖ ≤ K * (max R0 0 + max Mb 0 + 3 * |I.σ|) := by
    intro M p u
    unfold stopInteg
    split_ifs with hl
    · rw [Real.norm_eq_abs]
      exact genK_one_bound hψ I.σ hR hR0' hC0 _ _ (hdrift u.toNNReal _)
    · simp only [norm_zero]
      exact mul_nonneg hK0 (by positivity)
  have hmeasG : ∀ M : ℝ, Measurable fun p : Samp Phase 1 =>
      ∫ u in (0 : ℝ)..(τ : ℝ), stopInteg I T E φ M p u :=
    fun M => measurable_intervalInt
      (f := fun q : ℝ × Samp Phase 1 => stopInteg I T E φ M q.2 q.1)
      (measurable_stopInteg I hF hψ M) τ
  -- unstopped time integrand
  have hG_lim : Tendsto (fun M : ℝ => ∫ p, (∫ u in (0 : ℝ)..(τ : ℝ), stopInteg I T E φ M p u)
        ∂(Pr (N := 1) ν W)) atTop
      (𝓝 (∫ p, (∫ u in (0 : ℝ)..(τ : ℝ),
        genK I.σ (fun z : Fin 1 → Phase => φ (z 0)) (oneProc I T E u.toNNReal p)
          (fun i => oneDrift T E u.toNNReal ((oneProc I T E u.toNNReal p i).1)))
        ∂(Pr (N := 1) ν W))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun _ => K * (max R0 0 + max Mb 0 + 3 * |I.σ|) * |(τ : ℝ) - 0|)
      (Eventually.of_forall fun M => (hmeasG M).aestronglyMeasurable)
      (Eventually.of_forall fun M => ae_of_all _ fun p => ?_) (integrable_const _)
      (ae_of_all _ fun p => ?_)
    · exact intervalIntegral.norm_integral_le_of_norm_le_const_ae
        (ae_of_all _ fun u _ => hbound M p u)
    · obtain ⟨B, hB⟩ := oneProc_vel_bound I T E p
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop B] with M hM
      have hstop : oneStop I T E M p = (T : ℝ≥0∞) :=
        oneStop_eq_horizon I T E p (fun t => lt_of_le_of_lt (hB t) hM)
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [(Set.countable_singleton (T : ℝ)).ae_notMem volume] with u hu hmem
      rw [Set.uIoc_of_le (NNReal.coe_nonneg τ)] at hmem
      have hu0 : (0 : ℝ) ≤ u := hmem.1.le
      have huT : u < T := lt_of_le_of_ne ((hmem.2.trans hτ)) (fun h => hu (Set.mem_singleton_iff.2 h))
      have hle : u.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.2 huT.le
      have hlive : live (T : ℝ≥0∞) u := by
        unfold live
        exact ENNReal.coe_lt_coe.2 ((Real.toNNReal_lt_iff_lt_coe hu0).2 huT)
      unfold stopInteg
      rw [hstop, if_pos hlive, stopT_horizon T _ hle]
  -- stopped identities for each `M`
  have hEq : (fun M : ℝ => ∫ p, φ (oneProc I T E (stopT (oneStop I T E M p) τ) p 0)
        ∂(Pr (N := 1) ν W) - ∫ p, φ (oneProc I T E (stopT (oneStop I T E M p) 0) p 0)
        ∂(Pr (N := 1) ν W)) =ᶠ[atTop]
      (fun M : ℝ => ∫ p, (∫ u in (0 : ℝ)..(τ : ℝ), stopInteg I T E φ M p u)
        ∂(Pr (N := 1) ν W)) := by
    filter_upwards [eventually_ge_atTop 0] with M hM
    exact dynkin_oneStop I hF hb hW hψ hM τ
  have hLHS := Tendsto.congr' hEq
    (((tendsto_phi_stop I hF (ν := ν) (W := W) hψ τ hτ).sub
      (tendsto_phi_stop I hF (ν := ν) (W := W) hψ 0 (by simp))))
  have hfin := tendsto_nhds_unique hLHS hG_lim
  refine hfin.trans ?_
  congr 1
  funext p
  refine intervalIntegral.integral_congr ?_
  intro u hu
  rw [Set.uIcc_of_le (NNReal.coe_nonneg τ)] at hu
  have hu' : u ∈ Icc (0 : ℝ) T := ⟨hu.1, hu.2.trans hτ⟩
  have hd : ∀ x : Pos, oneDrift T E u.toNNReal x = E u x := fun x => by
    unfold oneDrift
    rw [projIcc_toNNReal_eq hu']
  simp only
  rw [genK_one]
  unfold pdeGen pdeOp
  rw [hd]

end Core



/-! ### Stage 4: unstopped time integrand, its bound and measurability, and the margAt identity -/

section Final

open VPFPChaos.Dynkin Classical Filter Topology

/-- Measurability of the position-slices of the field on the horizon. -/
theorem measurable_E_slice_marg {T : ℝ≥0} {E : ℝ → Pos → Pos} {ℓ : ℝ → ℝ} (hF : OneField (T : ℝ) E ℓ)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) T) : Measurable (E s) := by
  have hc : Continuous (fun x : Pos => E s x) :=
    ContinuousOn.comp_continuous (g := fun p : ℝ × Pos => E p.1 p.2) hF.cont
      (f := fun x : Pos => (s, x)) (continuous_const.prodMk continuous_id)
      (fun x => Set.mk_mem_prod hs (Set.mem_univ x))
  exact hc.measurable

/-- The unstopped time integrand of the one-particle identity. -/
noncomputable def unstopInteg (I : Interaction) (T : ℝ≥0) (E : ℝ → Pos → Pos)
    (φ : Phase → ℝ) (p : Samp Phase 1) (u : ℝ) : ℝ :=
  genK I.σ (fun z : Fin 1 → Phase => φ (z 0)) (oneProc I T E u.toNNReal p)
    (fun i => oneDrift T E u.toNNReal ((oneProc I T E u.toNNReal p i).1))

/-- The unstopped time integrand is jointly measurable. -/
theorem measurable_unstopInteg (I : Interaction) {T : ℝ≥0} {E : ℝ → Pos → Pos} {ℓ : ℝ → ℝ}
    (hF : OneField (T : ℝ) E ℓ) {φ : Phase → ℝ} {K : ℝ}
    (hψ : IsC3b (fun z : Fin 1 → Phase => φ (z 0)) K) :
    Measurable fun q : ℝ × Samp Phase 1 => unstopInteg I T E φ q.2 q.1 := by
  have hO2 : Measurable fun q : ℝ × Samp Phase 1 => (q.1.toNNReal, q.2) :=
    (measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd
  have hJ0 : Measurable fun q : ℝ × Samp Phase 1 => oneProc I T E q.1.toNNReal q.2 :=
    (oneProc_joint I hF).comp hO2
  have hPosI : ∀ i : Fin 1, Measurable fun q : ℝ × Samp Phase 1 =>
      (oneProc I T E q.1.toNNReal q.2 i).1 :=
    fun i => measurable_fst.comp ((measurable_pi_apply i).comp hJ0)
  have hdrI : ∀ i : Fin 1, Measurable fun q : ℝ × Samp Phase 1 =>
      oneDrift T E q.1.toNNReal ((oneProc I T E q.1.toNNReal q.2 i).1) := fun i =>
    (continuous_oneDrift hF).measurable.comp
      ((NNReal.continuous_coe.measurable.comp (measurable_real_toNNReal.comp measurable_fst)).prodMk
        (hPosI i))
  exact measurable_genK_joint hψ I.σ
    (g := fun q : ℝ × Samp Phase 1 => fun i : Fin 1 => oneProc I T E q.1.toNNReal q.2 i)
    (h := fun q : ℝ × Samp Phase 1 => fun i : Fin 1 =>
      oneDrift T E q.1.toNNReal ((oneProc I T E q.1.toNNReal q.2 i).1))
    (measurable_fn_fin fun i => (measurable_pi_apply i).comp hJ0)
    (measurable_fn_fin fun i => hdrI i)

/-- Uniform bound of the unstopped time integrand. -/
theorem unstopInteg_bound (I : Interaction) {T : ℝ≥0} {E : ℝ → Pos → Pos} {Mb : ℝ}
    (hb : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos, ‖E t x‖ ≤ Mb) {φ : Phase → ℝ} {K : ℝ}
    (hψ : IsC3b (fun z : Fin 1 → Phase => φ (z 0)) K) {R : ℝ}
    (hR : ∀ z : Phase, R < ‖z.2‖ → φ z = 0) (hR0 : 0 ≤ R) (p : Samp Phase 1) (u : ℝ) :
    ‖unstopInteg I T E φ p u‖ ≤ K * (R + max Mb 0 + 3 * |I.σ|) := by
  unfold unstopInteg
  rw [Real.norm_eq_abs]
  have hdrift : ∀ x : Pos, ‖oneDrift T E u.toNNReal x‖ ≤ max Mb 0 := fun x =>
    (hb _ (Set.projIcc (0 : ℝ) (T : ℝ) T.2 (u.toNNReal : ℝ)).2 x).trans (le_max_left _ _)
  exact genK_one_bound hψ I.σ hR hR0 (le_max_right _ _) _ _ (hdrift _)

end Final



/-! ### Stage 4: identification, Fubini, and the main theorem -/

section Assembly

open VPFPChaos.Dynkin Classical Filter Topology

/-- On the horizon the unstopped integrand is the generator `pdeOp` of the marginal. -/
theorem unstop_eq_pdeOp (I : Interaction) {T : ℝ≥0} {E : ℝ → Pos → Pos} (φ : Phase → ℝ)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) T) (p : Samp Phase 1) :
    unstopInteg I T E φ p u = pdeOp I (E u) φ (oneProc I T E u.toNNReal p 0) := by
  have hd : ∀ x : Pos, oneDrift T E u.toNNReal x = E u x := fun x => by
    unfold oneDrift
    rw [projIcc_toNNReal_eq hu]
  unfold unstopInteg
  simp only [genK_one, hd]
  rfl

/-- The marginal integral of the generator is the sample integral of the unstopped integrand. -/
theorem margAt_pdeOp_eq (I : Interaction) {T : ℝ≥0} {fIn : Phase → ℝ} {E : ℝ → Pos → Pos}
    {ℓ : ℝ → ℝ} (W : Measure C(ℝ≥0, Pos)) [IsProbabilityMeasure (initialMeasure fIn)]
    [IsProbabilityMeasure W] (hW : IsWienerMeasure W) (hF : OneField (T : ℝ) E ℓ)
    (hEper : ∀ t, ∀ y ∈ I.geom.periods, ∀ x : Pos, E t (x + y) = E t x) {φ : Phase → ℝ}
    (hφ : IsPhaseTest I.geom φ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) T) :
    ∫ z, pdeOp I (E s) φ z ∂(margAt I T fIn E W s) =
      ∫ p, unstopInteg I T E φ p s ∂(Pr (N := 1) (initialMeasure fIn) W) := by
  have key := integral_margAt_pr I T fIn E W hW hF
    (g := pdeOp I (E s) φ) (measurable_pdeOp I hφ (E s) (measurable_E_slice_marg hF hs))
    (fun z => pdeOp_wrap I (E s) (fun x y hy => hEper s y hy x) hφ.2.1 z) s.toNNReal
  rw [Real.coe_toNNReal s hs.1] at key
  rw [key]
  exact integral_congr_ae (ae_of_all _ fun p => (unstop_eq_pdeOp I φ hs p).symm)

/-- The unstopped integrand is integrable on the time-sample product. -/
theorem unstop_integrable (I : Interaction) {T : ℝ≥0} {E : ℝ → Pos → Pos} {ℓ : ℝ → ℝ}
    (hF : OneField (T : ℝ) E ℓ) {Mb : ℝ}
    (hb : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos, ‖E t x‖ ≤ Mb) {ν : Measure Phase} [IsFiniteMeasure ν]
    {W : Measure C(ℝ≥0, Pos)} [IsProbabilityMeasure W] {φ : Phase → ℝ}
    (hφ : IsPhaseTest I.geom φ) (τ : ℝ≥0) :
    Integrable (Function.uncurry fun (u : ℝ) (p : Samp Phase 1) => unstopInteg I T E φ p u)
      ((volume.restrict (Set.Ioc (0 : ℝ) (τ : ℝ))).prod (Pr (N := 1) ν W)) := by
  obtain ⟨K, hψ⟩ := isC3b_phase hφ
  obtain ⟨R0, hR0⟩ := hφ.2.2.1
  haveI : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) (τ : ℝ))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hR : ∀ z : Phase, max R0 0 < ‖z.2‖ → φ z = 0 :=
    fun z hz => hR0 z (lt_of_le_of_lt (le_max_left _ _) hz)
  refine Integrable.mono' (integrable_const (K * (max R0 0 + max Mb 0 + 3 * |I.σ|)))
    (measurable_unstopInteg I hF hψ).aestronglyMeasurable ?_
  exact ae_of_all _ fun q => unstopInteg_bound I hb hψ hR (le_max_right _ _) q.2 q.1

/-- Integrability in time of the generator marginal integral on `(0, τ]`. -/
theorem integrableOn_margAt_pdeOp (I : Interaction) {T : ℝ≥0} {fIn : Phase → ℝ}
    {E : ℝ → Pos → Pos} {ℓ : ℝ → ℝ} (W : Measure C(ℝ≥0, Pos))
    [IsProbabilityMeasure (initialMeasure fIn)] [IsProbabilityMeasure W]
    (hW : IsWienerMeasure W) (hF : OneField (T : ℝ) E ℓ) {Mb : ℝ}
    (hb : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos, ‖E t x‖ ≤ Mb)
    (hEper : ∀ t, ∀ y ∈ I.geom.periods, ∀ x : Pos, E t (x + y) = E t x) {φ : Phase → ℝ}
    (hφ : IsPhaseTest I.geom φ) (τ : ℝ≥0) (hτ : (τ : ℝ) ≤ T) :
    IntegrableOn (fun s : ℝ => ∫ z, pdeOp I (E s) φ z ∂(margAt I T fIn E W s))
      (Set.Ioc 0 (τ : ℝ)) := by
  have hG := (unstop_integrable I hF hb (ν := initialMeasure fIn) (W := W) hφ τ).integral_prod_left
  refine IntegrableOn.congr_fun hG ?_ measurableSet_Ioc
  intro s hs
  exact (margAt_pdeOp_eq I W hW hF hEper hφ ⟨hs.1.le, hs.2.trans hτ⟩).symm

/-- The weak form for a time `τ` of the grid `[0,T]`, with real time `(τ : ℝ)`. -/
theorem weak_form_tau (I : Interaction) {T : ℝ≥0} {fIn : Phase → ℝ} {α Mα Λ : ℝ}
    (hI : IsInitialDensity I.geom α Mα Λ fIn) {E : ℝ → Pos → Pos} {ℓ : ℝ → ℝ}
    (hF : OneField (T : ℝ) E ℓ) {Mb : ℝ} (hb : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos, ‖E t x‖ ≤ Mb)
    (hEper : ∀ t, ∀ y ∈ I.geom.periods, ∀ x : Pos, E t (x + y) = E t x)
    {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W) {φ : Phase → ℝ}
    (hφ : IsPhaseTest I.geom φ) (τ : ℝ≥0) (hτ : (τ : ℝ) ≤ T) :
    ∫ z, φ z ∂(margAt I T fIn E W (τ : ℝ)) =
      ∫ z, φ z ∂(initialMeasure fIn) +
        ∫ s in (0 : ℝ)..(τ : ℝ), ∫ z, pdeOp I (E s) φ z ∂(margAt I T fIn E W s) := by
  haveI : IsProbabilityMeasure (initialMeasure fIn) := isProbabilityMeasure_initialMeasure hI
  haveI : IsProbabilityMeasure W := hW.isProbabilityMeasure
  have hφm : Measurable φ := hφ.1.continuous.measurable
  have hφw : ∀ z : Phase, φ (I.geom.wrap z.1, z.2) = φ z :=
    fun z => phase_wrap_eq I.geom hφ.2.1 z
  have hA := integral_margAt_pr I T fIn E W hW hF hφm hφw τ
  have hB : ∫ z, φ z ∂(initialMeasure fIn) =
      ∫ p, φ (oneProc I T E 0 p 0) ∂(Pr (N := 1) (initialMeasure fIn) W) := by
    have h := integral_margAt_pr I T fIn E W hW hF hφm hφw 0
    rw [NNReal.coe_zero, margAt_zero I T hI E hF hW] at h
    exact h
  have hcore := core_identity I hF hb (ν := initialMeasure fIn) hW hφ τ hτ
  have hcore' : ∫ p, φ (oneProc I T E τ p 0) ∂(Pr (N := 1) (initialMeasure fIn) W) -
      ∫ p, φ (oneProc I T E 0 p 0) ∂(Pr (N := 1) (initialMeasure fIn) W) =
      ∫ p, (∫ u in (0 : ℝ)..(τ : ℝ), unstopInteg I T E φ p u)
        ∂(Pr (N := 1) (initialMeasure fIn) W) := by
    rw [hcore]
    congr 1
    funext p
    refine intervalIntegral.integral_congr ?_
    intro u hu
    rw [Set.uIcc_of_le (NNReal.coe_nonneg τ)] at hu
    exact (unstop_eq_pdeOp I φ ⟨hu.1, hu.2.trans hτ⟩ p).symm
  have hint := unstop_integrable I hF hb (ν := initialMeasure fIn) (W := W) hφ τ
  have hswap : ∫ p, (∫ u in (0 : ℝ)..(τ : ℝ), unstopInteg I T E φ p u)
        ∂(Pr (N := 1) (initialMeasure fIn) W) =
      ∫ u in (0 : ℝ)..(τ : ℝ), ∫ p, unstopInteg I T E φ p u
        ∂(Pr (N := 1) (initialMeasure fIn) W) := by
    simp only [intervalIntegral.integral_of_le (NNReal.coe_nonneg τ)]
    exact (integral_integral_swap hint).symm
  have hI2 : ∫ s in (0 : ℝ)..(τ : ℝ), ∫ z, pdeOp I (E s) φ z ∂(margAt I T fIn E W s) =
      ∫ s in (0 : ℝ)..(τ : ℝ), ∫ p, unstopInteg I T E φ p s
        ∂(Pr (N := 1) (initialMeasure fIn) W) := by
    refine intervalIntegral.integral_congr ?_
    intro s hs
    rw [Set.uIcc_of_le (NNReal.coe_nonneg τ)] at hs
    exact margAt_pdeOp_eq I W hW hF hEper hφ ⟨hs.1, hs.2.trans hτ⟩
  rw [hA, hB, hI2, ← hswap]
  linarith [hcore']

end Assembly

/-- **Weak form of the one-particle marginals** (blueprint `onePath_marginals_weak`). -/
theorem onePath_marginals_weak (I : Interaction) {T : ℝ≥0} {fIn : Phase → ℝ}
    (hfIn : ∃ α Mα Λ : ℝ, 0 < α ∧ IsInitialDensity I.geom α Mα Λ fIn) {E : ℝ → Pos → Pos} {ℓ : ℝ → ℝ}
    (hF : OneField T E ℓ) (hb : ∃ M, ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖E t x‖ ≤ M)
    (hEper : ∀ t, ∀ y ∈ I.geom.periods, ∀ x : Pos, E t (x + y) = E t x)
    {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W) :
    (∀ t ∈ Icc (0 : ℝ) T, IsProbabilityMeasure (margAt I T fIn E W t)) ∧
    margAt I T fIn E W 0 = initialMeasure fIn ∧
    (∀ φ, IsPhaseBCF I.geom φ → ContinuousOn (fun t => ∫ z, φ z ∂(margAt I T fIn E W t)) (Icc (0 : ℝ) T)) ∧
    (∀ φ, IsPhaseTest I.geom φ → ∀ t ∈ Icc (0 : ℝ) T,
      IntervalIntegrable (fun s => ∫ z, pdeOp I (E s) φ z ∂(margAt I T fIn E W s)) volume 0 t ∧
      ∫ z, φ z ∂(margAt I T fIn E W t) = ∫ z, φ z ∂(initialMeasure fIn)
        + ∫ s in (0 : ℝ)..t, ∫ z, pdeOp I (E s) φ z ∂(margAt I T fIn E W s)) := by
  obtain ⟨Mb, hMb⟩ := hb
  obtain ⟨α, Mα, Λ, -, hI⟩ := hfIn
  haveI : IsProbabilityMeasure (initialMeasure fIn) := isProbabilityMeasure_initialMeasure hI
  haveI : IsProbabilityMeasure W := hW.isProbabilityMeasure
  refine ⟨fun t _ => isProbabilityMeasure_margAt I T fIn E W t, margAt_zero I T hI E hF hW,
    fun φ hφ => margAt_continuousOn I T fIn E W hφ, fun φ hφ t ht => ⟨?_, ?_⟩⟩
  · have hτ : ((t.toNNReal : ℝ≥0) : ℝ) = t := Real.coe_toNNReal t ht.1
    have hint := integrableOn_margAt_pdeOp I (fIn := fIn) W hW hF hMb hEper hφ t.toNNReal
      (by rw [hτ]; exact ht.2)
    rw [hτ] at hint
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).2 hint
  · have hτ : ((t.toNNReal : ℝ≥0) : ℝ) = t := Real.coe_toNNReal t ht.1
    have h := weak_form_tau I hI hF hMb hEper hW hφ t.toNNReal (by rw [hτ]; exact ht.2)
    rwa [hτ] at h

end VPFPChaos
