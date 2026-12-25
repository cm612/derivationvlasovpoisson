module
public import RepulsiveChaos.Long.ChordLength
public import RepulsiveChaos.Long.ChordLower

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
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

end RepulsiveChaos
