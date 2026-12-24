module
public import RepulsiveChaos.Long.ChordLength
public import RepulsiveChaos.Long.ChordLower

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set
open scoped ENNReal
open Classical

structure LongCentre (n : ℕ) where
  anchor : Fin n
  companion : Fin n
  passage : ℝ × ℝ
  time : ℝ
  previous : Option ℝ

structure CentreFamily (n : ℕ) where
  count : ℕ
  centre : Fin count → LongCentre n

def samePassage {n : ℕ} (c : LongCentre n) (i j : Fin n) (e : ℝ × ℝ) : Prop :=
  c.anchor=i ∧ c.companion=j ∧ c.passage=e

def CentreFamily.Valid {n : ℕ} (p : StressParams) (a : StressPaths n)
    (H s rho : ℝ) (fam : CentreFamily n) : Prop :=
  Function.Injective fam.centre ∧
  (∀ q, let c := fam.centre q
    c.anchor < c.companion ∧ retainedExcursion a H s rho c.anchor c.companion c.passage ∧
    longPassage p a H s c.anchor c.passage ∧ cleanLong p a H s c.anchor c.companion c.passage ∧
    c.time ∈ Icc c.passage.1 c.passage.2) ∧
  ∀ (i j : Fin n) (e : ℝ × ℝ), i < j → retainedExcursion a H s rho i j e →
    longPassage p a H s i e → cleanLong p a H s i j e →
    ∃ m : ℕ, 2 ≤ m ∧ ∃ seq : Fin m → Fin fam.count,
      Function.Injective seq ∧
      (∀ q, samePassage (fam.centre q) i j e ↔ ∃ r, seq r=q) ∧
      (∀ r : Fin m, r.val=0 → (fam.centre (seq r)).time=e.1 ∧
        (fam.centre (seq r)).previous=none) ∧
      (∀ r : Fin m, r.val+1=m → (fam.centre (seq r)).time=e.2) ∧
      ∀ r r' : Fin m, r'.val=r.val+1 →
        let t := (fam.centre (seq r)).time
        let t' := (fam.centre (seq r')).time
        t < t' ∧ t'=min e.2 (t+tentHeight p a H s t i/64) ∧
        (fam.centre (seq r')).previous=some t

/-- G6: finite deterministic chain of centers for each clean long passage, with
a predecessor recorded at links. No selection over random data. -/
theorem finite_centre_chains {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (H s rho : ℝ) (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (hrho : rho ∈ Icc (1/2:ℝ) 1) :
    ∃ fam : CentreFamily n, fam.Valid p a H s rho := by
  sorry

noncomputable def directionLaw {n : ℕ} (p : StressParams) (a : StressPaths n)
    (H s t c : ℝ) (i : Fin n) : Measure Pos :=
  (normalizedObservation p a H s t c i).map (fun z => scaledN a H z.1 i z.2)

noncomputable def incomingLaw {n : ℕ} (p : StressParams) (a : StressPaths n)
    (H s c : ℝ) (z : LongCentre n) : Measure Pos :=
  match z.previous with
  | none => Measure.dirac (scaledN a H z.passage.1 z.anchor z.companion)
  | some t => directionLaw p a H s t c z.anchor

noncomputable def outgoingLaw {n : ℕ} (p : StressParams) (a : StressPaths n)
    (H s c : ℝ) (z : LongCentre n) : Measure Pos :=
  if z.time=z.passage.2 then Measure.dirac (scaledN a H z.passage.2 z.anchor z.companion)
  else directionLaw p a H s z.time c z.anchor

noncomputable def angleCost {n : ℕ} (p : StressParams) (a : StressPaths n)
    (H s c : ℝ) (z : LongCentre n) : ℝ :=
  ∫ v, ∫ w, crossNorm v w ∂outgoingLaw p a H s c z ∂incomingLaw p a H s c z

/-- G6: normalization (G6/observation_normalization) and support imply
genuine probability directions of unit length. -/
theorem direction_law_facts {n : ℕ} (p : StressParams) (a : StressPaths n)
    (H s t c : ℝ) (i : Fin n) (ha : StressData p a) (hH : speedScale p H)
    (hs : s ∈ Icc 0 p.T)
    (hprob : IsProbabilityMeasure (normalizedObservation p a H s t c i))
    (hsupp : normalizedObservation p a H s t c i (observationFilter p a H s t c i)ᶜ=0) :
    IsProbabilityMeasure (directionLaw p a H s t c i) ∧
    (∀ᵐ v ∂directionLaw p a H s t c i, ‖v‖=1) := by
  sorry

/-- G6: chain triangle inequality in rank-one projection metric (X5).
G6 normalization supplies each incident probability. -/
theorem direction_chain_bound {n : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) (H s rho c : ℝ) (hH : speedScale p H)
    (hs : s ∈ Icc 0 p.T) (fam : CentreFamily n) (hfam : fam.Valid p a H s rho)
    (hprob : ∀ q, IsProbabilityMeasure (normalizedObservation p a H s
      (fam.centre q).time c (fam.centre q).anchor) ∧
      normalizedObservation p a H s (fam.centre q).time c (fam.centre q).anchor
        (observationFilter p a H s (fam.centre q).time c (fam.centre q).anchor)ᶜ=0)
    (i j : Fin n) (e : ℝ × ℝ) (hij : i < j)
    (he : retainedExcursion a H s rho i j e) (hl : longPassage p a H s i e)
    (hc : cleanLong p a H s i j e) :
    excursionDirection a H i j e ≤
      ∑ q ∈ Finset.univ.filter (fun q => samePassage (fam.centre q) i j e),
        angleCost p a H s c (fam.centre q) := by
  sorry

structure GroupKey where
  scale : ℤ
  cell : ℤ
  xCube : Frame
  vCube : Frame
  deriving DecidableEq

noncomputable def centreKey {n : ℕ} (p : StressParams) (a : StressPaths n)
    (H s : ℝ) (z : LongCentre n) : GroupKey :=
  let j := heightIndex (tentHeight p a H s z.time z.anchor)
  let U := heightUnit j
  let c := longCellIndex U z.time
  let t := longCellMid U c
  ⟨j,c,cubeIndex 1 0 (a.x (t/H) z.anchor),
    cubeIndex 1 0 (U • scaledV a H t z.anchor)⟩

noncomputable def groupKeys {n : ℕ} (p : StressParams) (a : StressPaths n)
    (H s : ℝ) (fam : CentreFamily n) : Finset GroupKey :=
  Finset.univ.image (fun q => centreKey p a H s (fam.centre q))

noncomputable def groupCentres {n : ℕ} (p : StressParams) (a : StressPaths n)
    (H s : ℝ) (fam : CentreFamily n) (K : GroupKey) : Finset (Fin fam.count) :=
  Finset.univ.filter (fun q => centreKey p a H s (fam.centre q)=K)

noncomputable def groupLabels {n : ℕ} (p : StressParams) (a : StressPaths n)
    (H s : ℝ) (fam : CentreFamily n) (K : GroupKey) : Finset (Fin n) :=
  (groupCentres p a H s fam K).biUnion (fun q =>
    {(fam.centre q).anchor,(fam.centre q).companion})

noncomputable def centreTimes {n : ℕ} (z : LongCentre n) : Finset ℝ :=
  match z.previous with
  | none => {z.time}
  | some t => {z.time,t}

noncomputable def groupTentPoints {n : ℕ} (p : StressParams) (a : StressPaths n)
    (H s : ℝ) (fam : CentreFamily n) (K : GroupKey) : Finset (Fin n × ℝ) :=
  (groupCentres p a H s fam K).biUnion (fun q =>
    (centreTimes (fam.centre q)).image (fun t => ((fam.centre q).anchor,t)))

noncomputable def groupBase {n : ℕ} (p : StressParams) (a : StressPaths n)
    (H s : ℝ) (fam : CentreFamily n) (K : GroupKey) : Set ℝ :=
  ⋃ z ∈ groupTentPoints p a H s fam K,
    Icc (z.2-tentHeight p a H s z.2 z.1) (z.2+tentHeight p a H s z.2 z.1)

noncomputable def groupLo {n : ℕ} (p : StressParams) (a : StressPaths n)
    (H s : ℝ) (fam : CentreFamily n) (K : GroupKey) : ℝ :=
  sInf (groupBase p a H s fam K)

noncomputable def groupHi {n : ℕ} (p : StressParams) (a : StressPaths n)
    (H s : ℝ) (fam : CentreFamily n) (K : GroupKey) : ℝ :=
  sSup (groupBase p a H s fam K)

noncomputable def groupDepth {n : ℕ} (p : StressParams) (a : StressPaths n)
    (H s : ℝ) (fam : CentreFamily n) (K : GroupKey) (t : ℝ) : ℝ :=
  min (t-groupLo p a H s fam K) (groupHi p a H s fam K-t)

noncomputable def groupInterior {n : ℕ} (p : StressParams) (a : StressPaths n)
    (H s : ℝ) (fam : CentreFamily n) (K : GroupKey) : Set ℝ :=
  Icc (groupLo p a H s fam K+(logScale p.N)^2)
    (groupHi p a H s fam K-(logScale p.N)^2)

/-- G7: group incidence/overlap and mark diameter at midpoint. -/
theorem group_midpoint_facts (D Delta sigma B : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N → StressData p a →
    ∀ full : FullStress p a, full.Valid p a → ∀ H s rho, speedScale p H →
    s ∈ Icc 0 p.T → rho ∈ Icc (1/2:ℝ) 1 → negativeTentBudget p a full H s rho →
    ∀ fam : CentreFamily n, fam.Valid p a H s rho →
    (∀ K ∈ groupKeys p a H s fam,
      let U := heightUnit K.scale
      let t := longCellMid U K.cell
      let labels := groupLabels p a H s fam K
      labels.Nonempty ∧
      (∀ i ∈ labels, ∀ j ∈ labels, scaledR a H t i j+U*‖scaledW a H t i j‖ ≤ C) ∧
      (∀ i ∈ labels, ((groupCentres p a H s fam K).filter (fun q =>
        (fam.centre q).anchor=i ∨ (fam.centre q).companion=i)).card ≤ 4*labels.card)) ∧
    ∀ jScale cCell (i : Fin n),
      (((groupKeys p a H s fam).filter (fun K =>
        K.scale=jScale ∧ K.cell=cCell ∧ i ∈ groupLabels p a H s fam K)).card:ℝ) ≤ C := by
  sorry

/-- G8: predecessor tents, common base, relative position/speed and mass bound
III:V:nG, and small velocity variation on the interior. -/
theorem group_tent_facts (D Delta sigma B : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N → StressData p a →
    ∀ full : FullStress p a, full.Valid p a → ∀ H s rho, speedScale p H →
    s ∈ Icc 0 p.T → rho ∈ Icc (1/2:ℝ) 1 → negativeTentBudget p a full H s rho →
    ∀ fam : CentreFamily n, fam.Valid p a H s rho → ∀ K ∈ groupKeys p a H s fam,
      let U := heightUnit K.scale
      let t := longCellMid U K.cell
      let labels := groupLabels p a H s fam K
      let base := groupBase p a H s fam K
      let inner := groupInterior p a H s fam K
      base=Icc (groupLo p a H s fam K) (groupHi p a H s fam K) ∧
      Icc (t-3*U/4) (t+3*U/4) ⊆ base ∧ base ⊆ Icc (t-3*U) (t+3*U) ∧
      base ⊆ Icc 0 (H*s) ∧ Icc (t-U/2) (t+U/2) ⊆ inner ∧
      (∀ i ∈ labels, ∀ j ∈ labels, ∀ u ∈ base,
        scaledR a H u i j+groupDepth p a H s fam K u*‖scaledW a H u i j‖ ≤ C) ∧
      (∀ i ∈ labels,
        ell p H*(∫ u in base, groupDepth p a H s fam K u*(1+localCountM a H u i)) ≤ C*tentEta p) ∧
      ell p H*U^2*labels.card ≤ C*tentEta p ∧
      ∀ i ∈ labels, ∀ u ∈ inner, ‖scaledV a H u i-scaledV a H t i‖ ≤ C := by
  sorry

/-- G9: observation law domination for every group member and every tent
including predecessors. G5–G6 supply positive normalized observation mass. -/
theorem group_observer_bound (D Delta sigma B c : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B)
    (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N → StressData p a →
    ∀ full : FullStress p a, full.Valid p a → ∀ H s rho, speedScale p H →
    s ∈ Icc 0 p.T → rho ∈ Icc (1/2:ℝ) 1 → negativeTentBudget p a full H s rho →
    ∀ fam : CentreFamily n, fam.Valid p a H s rho →
    (∀ q, let z := fam.centre q
      observations p a H s z.time z.anchor {y | scaledR a H y.1 z.anchor y.2 ≤ observationRadius p c} ≤
        ENNReal.ofReal obsKappa) →
    ∀ K ∈ groupKeys p a H s fam, ∀ z ∈ groupTentPoints p a H s fam K,
      ∀ i ∈ groupLabels p a H s fam K,
      normalizedObservation p a H s z.2 c z.1 ≤
        ((observationBase n).restrict (groupInterior p a H s fam K ×ˢ univ)).withDensity
          (fun y => ENNReal.ofReal (C*heightUnit K.scale/tentEta p*
            markedWeight p a H y.1 i y.2)) := by
  sorry

end RepulsiveChaos
