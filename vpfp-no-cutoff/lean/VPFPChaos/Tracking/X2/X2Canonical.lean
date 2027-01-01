module

public import VPFPChaos.Tracking.S1.PosPathLaws
public import VPFPChaos.Tracking.X2.MartingaleApp

/-!
# X2: a measurable canonical solution

For fixed data we choose the measurable representative of Part C's `pathMap` and
extract a continuous path.  The resulting process is measurable at each fixed time,
has continuous paths for every sample, solves the SDE almost everywhere, and agrees
almost everywhere on `[0,T]` with every other solution.
-/

@[expose] public section

namespace VPFPChaos.Tracking.X2

open VPFPChaos VPFPChaos.Tracking VPFPChaos.Tracking.S1 CoulombCutoff MeasureTheory
  ProbabilityTheory Set Classical
open scoped NNReal ENNReal

/-- Measurable representative of the particle `pathMap`. -/
noncomputable def trkX2_canG (I : Interaction) {N : ℕ} (Tnn : ℝ≥0)
    (μ : Measure (Config N)) (hμ : IsProbabilityMeasure μ)
    (W : Measure C(ℝ≥0, Pos)) (hW : IsWienerMeasure W) :
    Config N × Noise N → Fin N → CemPath Tnn :=
  letI := hμ
  Classical.choose (pathMap_aemeasurable_of (I := I) (N := N) Tnn μ W hW)

lemma trkX2_canG_measurable (I : Interaction) {N : ℕ} (Tnn : ℝ≥0)
    (μ : Measure (Config N)) (hμ : IsProbabilityMeasure μ)
    (W : Measure C(ℝ≥0, Pos)) (hW : IsWienerMeasure W) :
    Measurable (trkX2_canG I Tnn μ hμ W hW) := by
  letI := hμ
  exact (Classical.choose_spec (pathMap_aemeasurable_of (I := I) (N := N) Tnn μ W hW)).1

lemma trkX2_canG_ae_pathMap (I : Interaction) {N : ℕ} (Tnn : ℝ≥0)
    (μ : Measure (Config N)) (hμ : IsProbabilityMeasure μ)
    (W : Measure C(ℝ≥0, Pos)) (hW : IsWienerMeasure W) :
    (fun p : Config N × Noise N => pathMap I Tnn p.1 p.2)
      =ᵐ[μ.prod (Measure.pi fun _ : Fin N => W)]
        trkX2_canG I Tnn μ hμ W hW := by
  letI := hμ
  exact (Classical.choose_spec (pathMap_aemeasurable_of (I := I) (N := N) Tnn μ W hW)).2

/-- The canonical continuous paths. -/
noncomputable def trkX2_canPath (I : Interaction) {N : ℕ} (T : ℝ) (hT : 0 < T)
    (μ : Measure (Config N)) (hμ : IsProbabilityMeasure μ)
    (W : Measure C(ℝ≥0, Pos)) (hW : IsWienerMeasure W)
    (ω : Config N × Noise N) : Fin N → Path T :=
  fun i => trkS1_cemToPath T hT.le
    (trkX2_canG I ⟨T, hT.le⟩ μ hμ W hW ω i)

/-- The canonical solution on `[0,T]`, extended by zero outside `[0,T]`. -/
noncomputable def trkX2_canZ (I : Interaction) {N : ℕ} (T : ℝ) (hT : 0 < T)
    (μ : Measure (Config N)) (hμ : IsProbabilityMeasure μ)
    (W : Measure C(ℝ≥0, Pos)) (hW : IsWienerMeasure W)
    (ω : Config N × Noise N) (t : ℝ) : Config N :=
  if ht : t ∈ Icc (0 : ℝ) T then
    fun i => (trkX2_canPath I T hT μ hμ W hW ω i) ⟨t, ht⟩
  else 0

lemma trkX2_canZ_measurable (I : Interaction) {N : ℕ} (T : ℝ) (hT : 0 < T)
    (μ : Measure (Config N)) (hμ : IsProbabilityMeasure μ)
    (W : Measure C(ℝ≥0, Pos)) (hW : IsWienerMeasure W)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    Measurable fun ω : Config N × Noise N => trkX2_canZ I T hT μ hμ W hW ω t := by
  have hfun : (fun ω : Config N × Noise N => trkX2_canZ I T hT μ hμ W hW ω t) =
      fun ω => fun i : Fin N =>
        (trkX2_canPath I T hT μ hμ W hW ω i) (⟨t, ht⟩ : Icc (0 : ℝ) T) := by
    funext ω
    simp only [trkX2_canZ, dif_pos ht]
  rw [hfun]
  refine measurable_pi_iff.mpr fun i => ?_
  unfold trkX2_canPath
  exact (ContinuousMap.measurable_eval (⟨t, ht⟩ : Icc (0 : ℝ) T)).comp
    ((trkS1_measurable_cemToPath T hT.le).comp
      ((measurable_pi_apply i).comp (trkX2_canG_measurable I ⟨T, hT.le⟩ μ hμ W hW)))

lemma trkX2_canZ_continuous (I : Interaction) {N : ℕ} (T : ℝ) (hT : 0 < T)
    (μ : Measure (Config N)) (hμ : IsProbabilityMeasure μ)
    (W : Measure C(ℝ≥0, Pos)) (hW : IsWienerMeasure W)
    (ω : Config N × Noise N) :
    ContinuousOn (fun t : ℝ => trkX2_canZ I T hT μ hμ W hW ω t) (Icc (0 : ℝ) T) := by
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous (fun x : Icc (0 : ℝ) T => trkX2_canZ I T hT μ hμ W hW ω (x : ℝ))
  have hfun : (fun x : Icc (0 : ℝ) T => trkX2_canZ I T hT μ hμ W hW ω (x : ℝ)) =
      fun x : Icc (0 : ℝ) T => fun i : Fin N =>
        (trkX2_canPath I T hT μ hμ W hW ω i) x := by
    funext x
    simp only [trkX2_canZ, dif_pos x.2]
  rw [hfun]
  exact continuous_pi fun i => (trkX2_canPath I T hT μ hμ W hW ω i).continuous

/-- `IsSol` is invariant under changing the path on `[0,T]`. -/
private lemma trkX2_isSol_congr {ν T : ℝ} {N : ℕ} {z0 : Config N} {w : Noise N}
    {Z Z' : ℝ → Config N} (hZ : IsSol ν T z0 w Z)
    (hcont : ContinuousOn Z' (Icc (0 : ℝ) T))
    (hpath : ∀ t ∈ Icc (0 : ℝ) T, Z' t = Z t) :
    IsSol ν T z0 w Z' := by
  refine ⟨hcont, ?_, ?_, ?_⟩
  · intro t ht i j hij hzero
    apply hZ.noCollision t ht i j hij
    rw [← congrFun (hpath t ht) i, ← congrFun (hpath t ht) j]
    exact hzero
  · intro t ht i
    have hsub : Set.uIcc (0 : ℝ) t ⊆ Icc (0 : ℝ) T := by
      intro s hs
      rw [Set.uIcc_of_le ht.1] at hs
      exact ⟨hs.1, hs.2.trans ht.2⟩
    have hint : (∫ s in (0 : ℝ)..t, (Z' s i).2) = ∫ s in (0 : ℝ)..t, (Z s i).2 :=
      intervalIntegral.integral_congr fun s hs => by
        rw [congrFun (hpath s (hsub hs)) i]
    rw [congrFun (hpath t ht) i, hZ.position t ht i, hint]
  · intro t ht i
    have hsub : Set.uIcc (0 : ℝ) t ⊆ Icc (0 : ℝ) T := by
      intro s hs
      rw [Set.uIcc_of_le ht.1] at hs
      exact ⟨hs.1, hs.2.trans ht.2⟩
    have hint : (∫ s in (0 : ℝ)..t, forceC N (Z' s) i)
        = ∫ s in (0 : ℝ)..t, forceC N (Z s) i := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      unfold forceC
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      rw [hpath s (hsub hs)]
    rw [congrFun (hpath t ht) i, hZ.velocity t ht i, hint]

/-- The canonical process agrees a.e. on `[0,T]` with any `Solves` trajectory. -/
theorem trkX2_canZ_ae_eq
    {T C0 m κ ν : ℝ} (hT : 0 < T) (hν : 0 < ν)
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hD : IsData T C0 m κ ν fIn W E γ) {N : ℕ} (hN : 1 ≤ N)
    (Z : Config N × Noise N → ℝ → Config N)
    (hZ : Solves T ν fIn W Z) :
    ∀ᵐ ω ∂(sampleLaw N fIn W),
      ∀ t ∈ Icc (0 : ℝ) T,
        trkX2_canZ (wholeI ν hν) T hT
          (Measure.pi fun _ : Fin N => initialMeasure fIn)
          (by
            haveI : IsProbabilityMeasure (initialMeasure fIn) :=
              trkS1_isProbabilityMeasure_initialMeasure fIn hD.mass
            infer_instance)
          W hD.wiener ω t = Z ω t := by
  let I := wholeI ν hν
  let μ : Measure (Config N) := Measure.pi fun _ : Fin N => initialMeasure fIn
  have hμ0 : IsProbabilityMeasure (initialMeasure fIn) :=
    trkS1_isProbabilityMeasure_initialMeasure fIn hD.mass
  letI : IsProbabilityMeasure (initialMeasure fIn) := hμ0
  let hμ : IsProbabilityMeasure μ := inferInstance
  have hcf := trkS1_pi_initialMeasure_collisionFree fIn N
  have hG := trkX2_canG_ae_pathMap I ⟨T, hT.le⟩ μ hμ W hD.wiener
  have hG' : (fun ω : Config N × Noise N =>
        trkX2_canG I ⟨T, hT.le⟩ μ hμ W hD.wiener ω)
      =ᵐ[μ.prod (Measure.pi fun _ : Fin N => W)]
        (fun p : Config N × Noise N => pathMap I ⟨T, hT.le⟩ p.1 p.2) := hG.symm
  have hsample : sampleLaw N fIn W = μ.prod (Measure.pi fun _ : Fin N => W) := by
    simp [sampleLaw, μ]
  rw [hsample]
  -- the statement's instance argument is definitionally `hμ`
  change ∀ᵐ ω ∂(μ.prod (Measure.pi fun _ : Fin N => W)),
      ∀ t ∈ Icc (0 : ℝ) T,
        trkX2_canZ I T hT μ hμ W hD.wiener ω t = Z ω t
  filter_upwards [hG', hZ, trkS1_ae_lifetime_pos T hT ν hν fIn W hD.wiener N hcf,
    trkS1_ae_noise_zero fIn W hD.wiener N] with ω hGω hSol hlt hw0
  have hpSol : IsParticleSol I ω.2 ω.1 ⟨T, hT.le⟩ (Z ω) :=
    (trkS1_isSol_iff_isParticleSol (N := N) ν hν hN ⟨T, hT.le⟩ ω.1 ω.2 (Z ω) hw0).mp hSol
  have hsol : IsParticleSol I ω.2 ω.1 ⟨T, hT.le⟩ (solOf I hlt) := solOf_spec I hlt
  have huniq := isParticleSol_unique I hpSol hsol
  intro t ht
  have hpm : pathMap I ⟨T, hT.le⟩ ω.1 ω.2 =
      fun i => (Sum.inl (⟨fun s : Icc (0 : ℝ) ((⟨T, hT.le⟩ : ℝ≥0) : ℝ) =>
          solOf I hlt (s : ℝ) i,
        continuousOn_pi.mp (solOf_spec I hlt).continuousOn i |>.domRestrict⟩ :
          C(Icc (0 : ℝ) ((⟨T, hT.le⟩ : ℝ≥0) : ℝ), Phase)) : CemPath ⟨T, hT.le⟩) := by
    unfold pathMap
    exact dite_eq_left hlt
  have hcan : trkX2_canZ I T hT μ hμ W hD.wiener ω t = solOf I hlt t := by
    unfold trkX2_canZ trkX2_canPath
    simp only [dif_pos ht]
    funext i
    have hGpi : trkX2_canG I ⟨T, hT.le⟩ μ hμ W hD.wiener ω i =
        pathMap I ⟨T, hT.le⟩ ω.1 ω.2 i := congrFun hGω i
    rw [hGpi, hpm]
    change solOf I hlt ((⟨t, ht⟩ : Icc (0 : ℝ)
      ((⟨T, hT.le⟩ : ℝ≥0) : ℝ)) : ℝ) i = solOf I hlt t i
    simp only [Subtype.coe_mk]
  rw [hcan]
  have ht' : t ∈ Icc (0 : ℝ) ((⟨T, hT.le⟩ : ℝ≥0) : ℝ) := by
    have hTcoe : ((⟨T, hT.le⟩ : ℝ≥0) : ℝ) = T := rfl
    rw [hTcoe]
    exact ht
  exact (huniq t ht').symm

/-- The canonical process is a solution. -/
theorem trkX2_canZ_solves
    {T C0 m κ ν : ℝ} (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ) (hν : 0 < ν)
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hD : IsData T C0 m κ ν fIn W E γ) {N : ℕ} (hN : 1 ≤ N) :
    Solves T ν fIn W (trkX2_canZ (wholeI ν hν) T hT
      (Measure.pi fun _ : Fin N => initialMeasure fIn)
      (by
        haveI : IsProbabilityMeasure (initialMeasure fIn) :=
          trkS1_isProbabilityMeasure_initialMeasure fIn hD.mass
        infer_instance)
      W hD.wiener) := by
  let I := wholeI ν hν
  let μ : Measure (Config N) := Measure.pi fun _ : Fin N => initialMeasure fIn
  have hμ0 : IsProbabilityMeasure (initialMeasure fIn) :=
    trkS1_isProbabilityMeasure_initialMeasure fIn hD.mass
  letI : IsProbabilityMeasure (initialMeasure fIn) := hμ0
  let hμ : IsProbabilityMeasure μ := inferInstance
  have hcf := trkS1_pi_initialMeasure_collisionFree fIn N
  obtain ⟨Z0, hZ0⟩ := trkS1_exists_pos T hT ν hν fIn W hD.wiener N hN hcf
  have hae := trkX2_canZ_ae_eq hT hν hD hN Z0 hZ0
  change Solves T ν fIn W (trkX2_canZ I T hT μ hμ W hD.wiener)
  filter_upwards [hZ0, hae] with ω hSol heq
  exact trkX2_isSol_congr hSol
    (trkX2_canZ_continuous I T hT μ hμ W hD.wiener ω) heq

end VPFPChaos.Tracking.X2
