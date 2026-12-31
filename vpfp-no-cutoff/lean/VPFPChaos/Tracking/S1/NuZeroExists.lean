module

public import VPFPChaos.Tracking.Statements
public import VPFPChaos.Tracking.S1.Basic
public import VPFPChaos.Tracking.S1.CollisionNull
public import VPFPChaos.Tracking.S1.NuZeroSol
public import VPFPChaos.Tracking.S1.Energy
public import VPFPChaos.Tracking.Interface.S1
public import VPFPChaos.Tracking.S1.PosExistence
public import VPFPChaos.Tracking.S1.PosPathLaws
import VPFPChaos.Infra.ODE.Measurability
import VPFPChaos.Infra.ODE.Uniqueness

/-!
# Block S1: existence and path laws at `ν = 0`

At zero diffusivity the noise term `√(2·0) • noiseAt w t` in `IsSol` vanishes, so the frozen
solution predicate is independent of the noise path.  The accepted `ν = 0` result
`trkS1_nuZeroSol` therefore gives a solution for every collision-free initial configuration,
and `CollisionNull` makes the initial configuration collision-free almost surely.

For the path laws at `ν = 0` we use the same measurable-selection strategy as for `ν > 0`,
with the interaction `wholeI 1 one_pos` and the zero noise path: any `ν = 0` solution has
`T < lifetime` by the escape theorem (`lifetime_exit`), and the fixed-noise path map is
almost everywhere measurable via the separated regularised solution sets.
-/

@[expose] public section

namespace VPFPChaos.Tracking.S1

open VPFPChaos
open VPFPChaos.Tracking
open VPFPChaos.Tracking.Interface
open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

/-- At `ν = 0`, the velocity equation has no noise term: `IsSol 0` is independent of the
noise path. -/
theorem trkS1_isSol_zero_noise_irrel {N : ℕ} {T : ℝ} {z0 : Config N}
    {w w' : Noise N} {Z : ℝ → Config N} :
    IsSol 0 T z0 w Z ↔ IsSol 0 T z0 w' Z := by
  have hvel : ∀ (w : Noise N) (i : Fin N) (t : ℝ),
      Real.sqrt (2 * (0 : ℝ)) • noiseAt (w i) t = 0 := by
    intro w i t
    simp
  constructor
  · intro h
    refine ⟨h.continuousOn, h.noCollision, h.position, fun t ht i => ?_⟩
    have hv := h.velocity t ht i
    simp only [hvel] at hv ⊢
    exact hv
  · intro h
    refine ⟨h.continuousOn, h.noCollision, h.position, fun t ht i => ?_⟩
    have hv := h.velocity t ht i
    simp only [hvel] at hv ⊢
    exact hv

/-- On the zero noise path, `IsSol 0` and `IsSol 1` have the same solutions. -/
theorem trkS1_isSol_zero_one_zeroNoise {N : ℕ} (T : ℝ) (z0 : Config N)
    (Z : ℝ → Config N) :
    IsSol 0 T z0 (trkS1_zeroNoise N) Z ↔
      IsSol 1 T z0 (trkS1_zeroNoise N) Z := by
  have hvel0 : ∀ (i : Fin N) (t : ℝ),
      Real.sqrt (2 * (0 : ℝ)) • noiseAt (trkS1_zeroNoise N i) t = 0 := by
    intro i t
    simp
  have hvel1 : ∀ (i : Fin N) (t : ℝ),
      Real.sqrt (2 * (1 : ℝ)) • noiseAt (trkS1_zeroNoise N i) t = 0 := by
    intro i t
    simp [trkS1_zeroNoise, noiseAt]
  constructor
  · intro h
    refine ⟨h.continuousOn, h.noCollision, h.position, fun t ht i => ?_⟩
    have hv := h.velocity t ht i
    simp only [hvel0] at hv
    simp only [hvel1]
    exact hv
  · intro h
    refine ⟨h.continuousOn, h.noCollision, h.position, fun t ht i => ?_⟩
    have hv := h.velocity t ht i
    simp only [hvel1] at hv
    simp only [hvel0]
    exact hv

/-- On the zero noise path, `IsSol 0` is the `wholeI 1` particle predicate. -/
theorem trkS1_isParticleSol_zeroNoise_iff {N : ℕ} (hN : 1 ≤ N) (T : ℝ≥0)
    (z0 : Config N) (Z : ℝ → Config N) :
    IsSol 0 (T : ℝ) z0 (trkS1_zeroNoise N) Z ↔
      IsParticleSol (wholeI 1 one_pos) (trkS1_zeroNoise N) z0 T Z := by
  have hw0 : ∀ i : Fin N, noiseAt (trkS1_zeroNoise N i) 0 = 0 := by
    intro i
    simp [trkS1_zeroNoise, noiseAt]
  exact (trkS1_isSol_zero_one_zeroNoise (T : ℝ) z0 Z).trans
    (trkS1_isSol_iff_isParticleSol 1 one_pos hN T z0 (trkS1_zeroNoise N) Z hw0)

/-- A particle solution on `[0,T]` forces `T < lifetime`: if `T` were the lifetime itself,
the escape theorem would produce a solution below `T` leaving the compact image of `Z`,
contradicting uniqueness. -/
theorem trkS1_lt_lifetime_of_isParticleSol {I : Interaction} {N : ℕ}
    {w : Fin N → C(ℝ≥0, Pos)} {z0 : Config N} {T : ℝ≥0} {Z : ℝ → Config N}
    (hZ : IsParticleSol I w z0 T Z) (hw0 : ∀ i, w i 0 = 0) :
    (T : ℝ≥0∞) < lifetime I w z0 := by
  by_contra hnot
  have hle : (T : ℝ≥0∞) ≤ lifetime I w z0 :=
    le_iSup₂ (f := fun (T'' : ℝ≥0) (_ : ∃ Z, IsParticleSol I w z0 T'' Z) =>
      (T'' : ℝ≥0∞)) T ⟨Z, hZ⟩
  have hEq : (T : ℝ≥0∞) = lifetime I w z0 := le_antisymm hle (not_lt.mp hnot)
  have hz0 : z0 ∈ collisionFree I.geom N := by
    have h0 := hZ.mem_collisionFree 0 ⟨le_rfl, T.2⟩
    rwa [hZ.start] at h0
  have hpos : (0 : ℝ≥0∞) < lifetime I w z0 :=
    lifetime_pos I z0 hz0 w hw0
  have hfin : lifetime I w z0 ≠ ⊤ := by
    rw [← hEq]
    exact ENNReal.coe_ne_top
  let K : Set (Config N) := Z '' Icc (0 : ℝ) (T : ℝ)
  have hK : IsCompact K := isCompact_Icc.image_of_continuousOn hZ.continuousOn
  have hKO : K ⊆ collisionFree I.geom N := by
    rintro x ⟨t, ht, rfl⟩
    exact hZ.mem_collisionFree t ht
  obtain ⟨T', _, hT'lt, hexit⟩ :=
    lifetime_exit I z0 w hw0 hfin hK hKO 0 hpos
  have hT'le : T' < T := by
    have hlt : (T' : ℝ≥0∞) < (T : ℝ≥0∞) := by
      rw [hEq]
      exact hT'lt
    exact_mod_cast hlt
  have hT'rest : IsParticleSol I w z0 T' Z :=
    isParticleSol_restrict (le_of_lt hT'le) hZ
  obtain ⟨t, ht, hnotK⟩ := hexit Z hT'rest
  apply hnotK
  exact ⟨t, ⟨ht.1, ht.2.trans (le_of_lt hT'le)⟩, rfl⟩

/-- For `ν = 0` and every collision-free initial configuration, `T < lifetime` of the
`wholeI 1` dynamics with zero noise. -/
theorem trkS1_lt_lifetime_zero_of_collisionFree {N : ℕ} (hN : 1 ≤ N) (T : ℝ≥0)
    {z0 : Config N} (hz0 : z0 ∈ collisionFree Geometry.whole N) :
    (T : ℝ≥0∞) < lifetime (wholeI 1 one_pos) (trkS1_zeroNoise N) z0 := by
  obtain ⟨Z0, hZ0⟩ := nuZeroSol_proof N hN (T : ℝ) T.2 z0 hz0
  have hpart : IsParticleSol (wholeI 1 one_pos) (trkS1_zeroNoise N) z0 T Z0 :=
    (trkS1_isParticleSol_zeroNoise_iff hN T z0 Z0).mp hZ0
  have hw0 : ∀ i : Fin N, (trkS1_zeroNoise N i) 0 = 0 := by
    intro i
    simp [trkS1_zeroNoise]
  exact trkS1_lt_lifetime_of_isParticleSol hpart hw0

/-- Almost every initial configuration belongs to some separated regularised solution set
for the `wholeI 1` dynamics with zero noise. -/
theorem trkS1_ae_sepSet_zero (fIn : Phase → ℝ) [IsProbabilityMeasure (initialMeasure fIn)]
    (N : ℕ) (hN : 1 ≤ N) (T : ℝ≥0) :
    ∀ᵐ z0 ∂(Measure.pi fun _ : Fin N => initialMeasure fIn),
      ∃ n : ℕ, (z0, trkS1_zeroNoise N) ∈
        SepSet (wholeI 1 one_pos) N T (sepRadius n) := by
  have hcf := trkS1_pi_initialMeasure_collisionFree fIn N
  have hcf' : ∀ᵐ z0 ∂(Measure.pi fun _ : Fin N => initialMeasure fIn),
      z0 ∈ collisionFree Geometry.whole N := by
    rw [ae_iff]
    change (Measure.pi fun _ : Fin N => initialMeasure fIn)
      (collisionFree Geometry.whole N)ᶜ = 0
    simpa using hcf
  have hw0 : ∀ i : Fin N, (trkS1_zeroNoise N i) 0 = 0 := by
    intro i
    simp [trkS1_zeroNoise]
  filter_upwards [hcf'] with z0 hz0
  have hlt := trkS1_lt_lifetime_zero_of_collisionFree hN T hz0
  exact exists_sepSet_of_lt (wholeI 1 one_pos) N T (z0, trkS1_zeroNoise N) hw0 hlt

/-- For a fixed zero-initialised noise path `w0`, the map `z0 ↦ pathMap I T z0 w0` is almost
everywhere measurable with respect to any probability measure on configurations, provided
almost every `z0` lies in some separated regularised solution set. -/
theorem trkS1_pathMap_fixed_aemeasurable (I : Interaction) {N : ℕ} (T : ℝ≥0)
    (μ : Measure (Config N)) [IsProbabilityMeasure μ]
    (w0 : Fin N → C(ℝ≥0, Pos)) (hw0 : ∀ i, w0 i 0 = 0)
    (hE : ∀ᵐ z0 ∂μ, ∃ n : ℕ, (z0, w0) ∈ SepSet I N T (sepRadius n)) :
    AEMeasurable (fun z0 : Config N => pathMap I T z0 w0) μ := by
  classical
  choose L hL using fun n : ℕ => forceReg_lipschitz (N := N) I (sepRadius_pos n)
  have hAm : ∀ n : ℕ, MeasurableSet {z0 : Config N | (z0, w0) ∈ SepSet I N T (sepRadius n)} :=
    fun n => (measurableSet_sepSet I N T (hL n)).preimage
      (measurable_id.prodMk measurable_const)
  have hgNm : ∀ n : ℕ, Measurable fun z0 : Config N =>
      fun i : Fin N => (Sum.inl (regComp I T (hL n) w0 z0 i) : CemPath T) := by
    intro n
    refine measurable_pi_iff.2 fun i => ?_
    exact measurable_inl.comp
      ((continuous_regComp I T (hL n) i).comp
        (continuous_id.prodMk continuous_const)).measurable
  have hex_unique : ∀ n (z0 : Config N), (z0, w0) ∈ SepSet I N T (sepRadius n) →
      (fun i => (Sum.inl (regComp I T (hL n) w0 z0 i) : CemPath T)) =
        pathMap I T z0 w0 := fun n z0 hz =>
    (pathMap_eq_regComp I N T (sepRadius_pos n) (hL n) (z0, w0) hw0 hz).symm
  let g : Config N → Fin N → CemPath T := fun z0 =>
    if h : ∃ n, (z0, w0) ∈ SepSet I N T (sepRadius n) then
      (fun i => (Sum.inl (regComp I T (hL (Classical.choose h)) w0 z0 i) : CemPath T))
    else fun _ => Sum.inr ()
  have hgA : ∀ n (z0 : Config N), (z0, w0) ∈ SepSet I N T (sepRadius n) →
      g z0 = fun i => (Sum.inl (regComp I T (hL n) w0 z0 i) : CemPath T) := by
    intro n z0 hz
    have hex : ∃ m, (z0, w0) ∈ SepSet I N T (sepRadius m) := ⟨n, hz⟩
    show (if h : ∃ m, (z0, w0) ∈ SepSet I N T (sepRadius m) then
        (fun i => (Sum.inl (regComp I T (hL (Classical.choose h)) w0 z0 i) : CemPath T))
      else fun _ => Sum.inr ()) = _
    rw [dite_eq_left hex]
    have h1 := hex_unique (Classical.choose hex) z0 (Classical.choose_spec hex)
    have h2 := hex_unique n z0 hz
    rw [h1, ← h2]
  have hgnone : ∀ z0 : Config N,
      ¬ (∃ n, (z0, w0) ∈ SepSet I N T (sepRadius n)) →
        g z0 = fun _ => Sum.inr () := by
    intro z0 hex
    show (if h : ∃ m, (z0, w0) ∈ SepSet I N T (sepRadius m) then
        (fun i => (Sum.inl (regComp I T (hL (Classical.choose h)) w0 z0 i) : CemPath T))
      else fun _ => Sum.inr ()) = _
    rw [dite_eq_right hex]
  have hgm : Measurable g := by
    intro B hB
    have hset : g ⁻¹' B =
        (⋃ n, {z0 : Config N | (z0, w0) ∈ SepSet I N T (sepRadius n)} ∩
          ((fun z0 : Config N => fun i : Fin N =>
            (Sum.inl (regComp I T (hL n) w0 z0 i) : CemPath T)) ⁻¹' B)) ∪
        ((⋃ n, {z0 : Config N | (z0, w0) ∈ SepSet I N T (sepRadius n)})ᶜ ∩
          {z0 : Config N | (fun _ : Fin N => (Sum.inr () : CemPath T)) ∈ B}) := by
      ext z0
      constructor
      · intro hzB
        have hzB' : g z0 ∈ B := hzB
        by_cases hz : ∃ n, (z0, w0) ∈ SepSet I N T (sepRadius n)
        · obtain ⟨n, hn⟩ := hz
          have hgn := hgA n z0 hn
          refine Set.mem_union_left _ (Set.mem_iUnion.2 ⟨n, hn, ?_⟩)
          show (fun i => (Sum.inl (regComp I T (hL n) w0 z0 i) : CemPath T)) ∈ B
          rw [← hgn]
          exact hzB'
        · refine Set.mem_union_right _ ⟨fun h => ?_, ?_⟩
          · obtain ⟨m, hm⟩ := Set.mem_iUnion.1 h
            exact hz ⟨m, hm⟩
          · show (fun _ : Fin N => (Sum.inr () : CemPath T)) ∈ B
            rw [← hgnone z0 hz]
            exact hzB'
      · intro hzB
        rcases hzB with hzB | hzB
        · obtain ⟨n, hmem⟩ := Set.mem_iUnion.1 hzB
          show g z0 ∈ B
          rw [hgA n z0 hmem.1]
          exact hmem.2
        · have hnot : ¬ (∃ n, (z0, w0) ∈ SepSet I N T (sepRadius n)) := by
            intro h
            have hmem : z0 ∈ (⋃ n,
                {z0 : Config N | (z0, w0) ∈ SepSet I N T (sepRadius n)}) :=
              Set.mem_iUnion.2 (show ∃ n, z0 ∈
                {z0 : Config N | (z0, w0) ∈ SepSet I N T (sepRadius n)} from h)
            exact hzB.1 hmem
          show g z0 ∈ B
          rw [hgnone z0 hnot]
          exact hzB.2
    rw [hset]
    exact (MeasurableSet.iUnion fun n => (hAm n).inter (hgNm n hB)).union
      (((MeasurableSet.iUnion fun n => hAm n).compl).inter (MeasurableSet.const _))
  refine ⟨g, hgm, ?_⟩
  filter_upwards [hE] with z0 hz
  obtain ⟨n, hn⟩ := hz
  rw [hgA n z0 hn]
  exact (hex_unique n z0 hn).symm

/-- A deterministic `ν = 0` solution selected from `trkS1_nuZeroSol` for collision-free
initial configurations (and the constant zero path otherwise). -/
noncomputable def trkS1_nuZeroSolOf (N : ℕ) (hN : 1 ≤ N) (T : ℝ) (hT : 0 ≤ T)
    (z0 : Config N) : ℝ → Config N := by
  classical
  exact if hz : z0 ∈ collisionFree Geometry.whole N then
    Classical.choose (nuZeroSol_proof N hN T hT z0 hz)
  else fun _ => 0

/-- Existence of `ν = 0` solutions for almost every sample. -/
theorem trkS1_exists_zero (T : ℝ) (hT : 0 < T) (fIn : Phase → ℝ)
    [IsProbabilityMeasure (initialMeasure fIn)]
    (W : Measure C(ℝ≥0, Pos)) (N : ℕ) (hN : 1 ≤ N)
    (hcf : (Measure.pi fun _ : Fin N => initialMeasure fIn)
      (collisionFree Geometry.whole N)ᶜ = 0) :
    ∃ Z : Config N × Noise N → ℝ → Config N, Solves T 0 fIn W Z := by
  refine ⟨fun p => trkS1_nuZeroSolOf N hN T hT.le p.1, ?_⟩
  have hcf' : ∀ᵐ z0 ∂(Measure.pi fun _ : Fin N => initialMeasure fIn),
      z0 ∈ collisionFree Geometry.whole N := by
    rw [ae_iff]
    change (Measure.pi fun _ : Fin N => initialMeasure fIn)
      (collisionFree Geometry.whole N)ᶜ = 0
    simpa using hcf
  have hpull : ∀ᵐ p ∂(sampleLaw N fIn W), p.1 ∈ collisionFree Geometry.whole N := by
    have h := (Measure.quasiMeasurePreserving_fst
      (μ := Measure.pi fun _ : Fin N => initialMeasure fIn)
      (ν := Measure.pi fun _ : Fin N => W)).ae hcf'
    simpa [sampleLaw] using h
  filter_upwards [hpull] with p hp
  have hsol0 : IsSol 0 T p.1 (trkS1_zeroNoise N)
      (trkS1_nuZeroSolOf N hN T hT.le p.1) := by
    unfold trkS1_nuZeroSolOf
    rw [dite_eq_left hp]
    exact Classical.choose_spec (nuZeroSol_proof N hN T hT.le p.1 hp)
  exact (trkS1_isSol_zero_noise_irrel
    (w := trkS1_zeroNoise N) (w' := p.2)).mp hsol0

/-- For `ν = 0`, every solution `Z` of `eq:sde` on `[0,T]` and every `k ≤ N` has path laws
`ArePathLaws`.  The particle paths are selected from the fixed-zero-noise `pathMap` of
`wholeI 1`, which is a.e. measurable by `trkS1_pathMap_fixed_aemeasurable` and agrees with
`Z` a.e. by uniqueness; the reference path comes from `S1.PathMeasurable`. -/
theorem trkS1_arePathLaws_zero (T C₀ m κ : ℝ) (hT : 0 < T)
    (_hm : 3 < m) (_hκ : 0 < κ)
    (fIn : Phase → ℝ) [IsProbabilityMeasure (initialMeasure fIn)]
    (W : Measure C(ℝ≥0, Pos)) (E : ℝ → Pos → Pos)
    (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase)
    (hD : IsData T C₀ m κ 0 fIn W E γ) (N : ℕ) (hN : 1 ≤ N)
    (hcf : (Measure.pi fun _ : Fin N => initialMeasure fIn)
      (collisionFree Geometry.whole N)ᶜ = 0)
    (Z : Config N × Noise N → ℝ → Config N) (hZ : Solves T 0 fIn W Z)
    (k : ℕ) (hk : k ≤ N) :
    ∃ μk μ₁, ArePathLaws T fIn W Z γ k hk μk μ₁ := by
  let I := wholeI 1 one_pos
  let Tnn : ℝ≥0 := ⟨T, hT.le⟩
  let w0 : Noise N := trkS1_zeroNoise N
  have hw0 : ∀ i : Fin N, w0 i 0 = 0 := by
    intro i
    simp [w0, trkS1_zeroNoise]
  have hE := trkS1_ae_sepSet_zero fIn N hN Tnn
  have hmeas0 : AEMeasurable (fun z0 : Config N => pathMap I Tnn z0 w0)
      (Measure.pi fun _ : Fin N => initialMeasure fIn) :=
    trkS1_pathMap_fixed_aemeasurable I Tnn
      (Measure.pi fun _ : Fin N => initialMeasure fIn) w0 hw0 hE
  have hmeas : AEMeasurable (fun p : Config N × Noise N => pathMap I Tnn p.1 w0)
      (sampleLaw N fIn W) := by
    have h := hmeas0.comp_fst (ν := Measure.pi fun _ : Fin N => W)
    simpa [sampleLaw] using h
  let Gfun : Config N × Noise N → Fin N → CemPath Tnn :=
    fun p => pathMap I Tnn p.1 w0
  let G : Config N × Noise N → Fin k → Path T :=
    fun p i => trkS1_cemToPath T hT.le (Gfun p (Fin.castLE hk i))
  have hpost : Measurable fun q : Fin N → CemPath Tnn =>
      fun i : Fin k => trkS1_cemToPath T hT.le (q (Fin.castLE hk i)) := by
    refine measurable_pi_iff.2 fun i => ?_
    exact (trkS1_measurable_cemToPath T hT.le).comp
      (measurable_pi_apply (Fin.castLE hk i))
  have hG : AEMeasurable G (sampleLaw N fIn W) := by
    have := hpost.comp_aemeasurable hmeas
    simpa [G, Gfun, Function.comp_def] using this
  have hcf' : ∀ᵐ z0 ∂(Measure.pi fun _ : Fin N => initialMeasure fIn),
      z0 ∈ collisionFree Geometry.whole N := by
    rw [ae_iff]
    change (Measure.pi fun _ : Fin N => initialMeasure fIn)
      (collisionFree Geometry.whole N)ᶜ = 0
    simpa using hcf
  have hpull : ∀ᵐ p ∂(sampleLaw N fIn W), p.1 ∈ collisionFree Geometry.whole N := by
    have h := (Measure.quasiMeasurePreserving_fst
      (μ := Measure.pi fun _ : Fin N => initialMeasure fIn)
      (ν := Measure.pi fun _ : Fin N => W)).ae hcf'
    simpa [sampleLaw] using h
  have hagree : ∀ᵐ p ∂(sampleLaw N fIn W),
      ∀ (i : Fin k) (t : Icc (0 : ℝ) T), G p i t = Z p t (Fin.castLE hk i) := by
    filter_upwards [hZ, hpull] with p hSol hz0
    have hsol0 : IsSol 0 T p.1 w0 (Z p) :=
      (trkS1_isSol_zero_noise_irrel (w := p.2) (w' := w0)).mp hSol
    have hpart : IsParticleSol I w0 p.1 Tnn (Z p) :=
      (trkS1_isParticleSol_zeroNoise_iff hN Tnn p.1 (Z p)).mp hsol0
    have hlt : (Tnn : ℝ≥0∞) < lifetime I w0 p.1 :=
      trkS1_lt_lifetime_of_isParticleSol hpart hw0
    have hsol : IsParticleSol I w0 p.1 Tnn (solOf I hlt) := solOf_spec I hlt
    have huniq := isParticleSol_unique I hpart hsol
    have hpm : pathMap I Tnn p.1 w0 =
        fun i => (Sum.inl (⟨fun s : Icc (0 : ℝ) Tnn =>
            solOf I hlt (s : ℝ) i,
          continuousOn_pi.mp (solOf_spec I hlt).continuousOn i |>.domRestrict⟩ :
            C(Icc (0 : ℝ) (Tnn : ℝ), Phase)) : CemPath Tnn) := by
      unfold pathMap
      exact dite_eq_left hlt
    intro i t
    have ht : (t : ℝ) ∈ Icc (0 : ℝ) (Tnn : ℝ) := t.2
    have h1 := congrFun (huniq (t : ℝ) ht) (Fin.castLE hk i)
    have h2 : G p i t = solOf I hlt (t : ℝ) (Fin.castLE hk i) := by
      simp only [G, Gfun, trkS1_cemToPath, hpm]
      rfl
    exact h2.trans h1.symm
  obtain ⟨g, hgAe, hgeq⟩ := trkS1_reference_path T hT hD
  refine ⟨(sampleLaw N fIn W).map G, (oneLaw fIn W).map g, ?_⟩
  exact ⟨⟨G, hG, hagree, rfl⟩, ⟨g, hgAe, hgeq, rfl⟩⟩

/-- The `ν = 0` component of `ExistenceClaim`. -/
theorem trkS1_existenceClaim_zero :
    ∀ (T C₀ m κ : ℝ), 0 < T → 3 < m → 0 < κ →
    ∀ fIn W E γ, IsData T C₀ m κ 0 fIn W E γ → ∀ N : ℕ, 1 ≤ N →
      (∃ Z : Config N × Noise N → ℝ → Config N, Solves T 0 fIn W Z) ∧
      ∀ Z : Config N × Noise N → ℝ → Config N, Solves T 0 fIn W Z →
        ∀ (k : ℕ) (hk : k ≤ N), ∃ μk μ₁, ArePathLaws T fIn W Z γ k hk μk μ₁ := by
  intro T C₀ m κ hT hm hκ fIn W E γ hD N hN
  have : IsProbabilityMeasure (initialMeasure fIn) :=
    trkS1_isProbabilityMeasure_initialMeasure fIn hD.mass
  have hcf := trkS1_pi_initialMeasure_collisionFree fIn N
  refine ⟨trkS1_exists_zero T hT fIn W N hN hcf, fun Z hZ k hk => ?_⟩
  exact trkS1_arePathLaws_zero T C₀ m κ hT hm hκ fIn W E γ hD N hN hcf Z hZ k hk

/-- **`ExistenceClaim` (`T0`)**, for every `ν ≥ 0`: global collision-free solutions for almost
every sample and path laws for every such solution. -/
theorem trkS1_existenceClaim :
    ∀ (T C₀ m κ ν : ℝ), 0 < T → 3 < m → 0 < κ → 0 ≤ ν →
    ∀ fIn W E γ, IsData T C₀ m κ ν fIn W E γ → ∀ N : ℕ, 1 ≤ N →
      (∃ Z : Config N × Noise N → ℝ → Config N, Solves T ν fIn W Z) ∧
      ∀ Z : Config N × Noise N → ℝ → Config N, Solves T ν fIn W Z →
        ∀ (k : ℕ) (hk : k ≤ N), ∃ μk μ₁, ArePathLaws T fIn W Z γ k hk μk μ₁ := by
  intro T C₀ m κ ν hT hm hκ hν fIn W E γ hD N hN
  rcases lt_or_eq_of_le hν with hpos | hzero
  · exact trkS1_existenceClaim_pos T C₀ m κ ν hT hm hκ hpos fIn W E γ hD N hN
  · subst hzero
    exact trkS1_existenceClaim_zero T C₀ m κ hT hm hκ fIn W E γ hD N hN

/-- **Block S1.** The full interface target `trkS1All`: `ExistenceClaim` (`T0`) together with
the structural identifications and Wiener zero-initialisation of `S1.Basic`, the `ν = 0`
energy conservation of `S1.Energy`, and the deterministic `ν = 0` existence of
`S1.NuZeroSol`. -/
theorem trkS1All_proof : trkS1All := by
  unfold trkS1All
  exact ⟨trkS1_existenceClaim, interactionSpec_proof, forceC_eq_proof, forceFactor_eq_proof,
    wienerZero_proof, solEquiv_proof, nuZeroEnergy_proof, nuZeroSol_proof⟩

end VPFPChaos.Tracking.S1
