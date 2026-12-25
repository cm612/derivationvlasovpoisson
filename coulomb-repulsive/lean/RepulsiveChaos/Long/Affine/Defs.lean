module
public import RepulsiveChaos.Long.Groups

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set
open scoped ENNReal
open Classical

/-- `LongData`: the hypotheses repeated in all long theorems (blueprint abbreviation). -/
def LongData {n : ℕ} (p : StressParams) (a : StressPaths n) (full : FullStress p a)
    (H s rho : ℝ) : Prop :=
  StressData p a ∧ full.Valid p a ∧ speedScale p H ∧ s ∈ Icc 0 p.T ∧
    rho ∈ Icc (1/2:ℝ) 1 ∧ negativeTentBudget p a full H s rho

noncomputable def groupObservation {n : ℕ} (p : StressParams) (a : StressPaths n)
    (H s c : ℝ) (fam : CentreFamily n) (K : GroupKey) : Measure (ℝ × Fin n) :=
  if h : (groupCentres p a H s fam K).Nonempty then
    let z := fam.centre ((groupCentres p a H s fam K).min' h)
    normalizedObservation p a H s z.time c z.anchor
  else 0

noncomputable def groupBary {n d : ℕ} (p : StressParams) (a : StressPaths n)
    (P : CoordinateProj d) (H s c : ℝ) (fam : CentreFamily n) (K : GroupKey) (b : Frame) :
    Space (d+1) :=
  ∫ z, frameZ a P H z.1 b z.2 ∂groupObservation p a H s c fam K

noncomputable def groupSlopes {n d : ℕ} (p : StressParams) (a : StressPaths n)
    (P : CoordinateProj d) (H s c : ℝ) (fam : CentreFamily n) (K : GroupKey) (b : Frame)
    (φ : Space (d+1) → ℝ) : Set (Space (d+1)) :=
  supportSlopes φ (groupBary p a P H s c fam K b)

noncomputable def groupChi {n : ℕ} (p : StressParams) (a : StressPaths n)
    (H s : ℝ) (fam : CentreFamily n) (K : GroupKey) (b : Frame) : ℝ :=
  sSup {y | ∃ t ∈ groupInterior p a H s fam K,
    ∃ i ∈ groupLabels p a H s fam K, y=frameChi a H t b i}

noncomputable def groupLabelCost {n d : ℕ} (p : StressParams) (a : StressPaths n)
    (P : CoordinateProj d) (H s : ℝ) (fam : CentreFamily n) (K : GroupKey) (b : Frame)
    (φ : Space (d+1) → ℝ) (i : Fin n) : ℝ :=
  metricKappa p/heightUnit K.scale +
    (∫ t in groupInterior p a H s fam K, metricKinetic p a P H t b φ i+
      ∑ j, markedWeight p a H t i j*metricChord p a P H t b φ i j)

noncomputable def groupCost {n d : ℕ} (p : StressParams) (a : StressPaths n)
    (P : CoordinateProj d) (H s : ℝ) (fam : CentreFamily n) (K : GroupKey) (b : Frame)
    (φ : Space (d+1) → ℝ) : ℝ :=
  ∑ i ∈ groupLabels p a H s fam K, groupLabelCost p a P H s fam K b φ i

def ObservationLower {n : ℕ} (p : StressParams) (a : StressPaths n) (H s c : ℝ)
    (fam : CentreFamily n) : Prop :=
  ∀ q, let z := fam.centre q
    observations p a H s z.time z.anchor {y | scaledR a H y.1 z.anchor y.2 ≤ observationRadius p c} ≤
      ENNReal.ofReal obsKappa

noncomputable def groupMeanZ {n d : ℕ} (p : StressParams) (a : StressPaths n)
    (P : CoordinateProj d) (H s t : ℝ) (fam : CentreFamily n) (K : GroupKey) (b : Frame) :
    Space (d+1) :=
  ((groupLabels p a H s fam K).card:ℝ)⁻¹ •
    ∑ i ∈ groupLabels p a H s fam K, frameZ a P H t b i

noncomputable def groupTimeRow {n d : ℕ} (p : StressParams) (a : StressPaths n)
    (P : CoordinateProj d) (H s : ℝ) (fam : CentreFamily n) (K : GroupKey) (b : Frame) :
    Space (d+1) :=
  let U := heightUnit K.scale
  let t := longCellMid U K.cell
  groupMeanZ p a P H s (t+U/8) fam K b-groupMeanZ p a P H s (t-U/8) fam K b

noncomputable def incidentWidth {d : ℕ} (P : CoordinateProj d)
    (K : Set (Space (d+1))) (μ : Measure Pos) : ℝ :=
  ∫ v, width K (spaceTimeVector 0 (projection P v)) ∂μ

noncomputable def planeCross (P : CoordinateProj 2) (v w : Pos) : ℝ :=
  Real.sqrt (‖projection P v‖^2*‖projection P w‖^2-
    (inner ℝ (projection P v) (projection P w))^2)

noncomputable def planeAngle {n : ℕ} (p : StressParams) (a : StressPaths n)
    (P : CoordinateProj 2) (H s c : ℝ) (z : LongCentre n) : ℝ :=
  ∫ v, ∫ w, planeCross P v w ∂outgoingLaw p a H s c z ∂incomingLaw p a H s c z

noncomputable def groupPlaneSum {n : ℕ} (p : StressParams) (a : StressPaths n)
    (P : CoordinateProj 2) (H s c : ℝ) (fam : CentreFamily n) (K : GroupKey) : ℝ :=
  ∑ q ∈ groupCentres p a H s fam K, planeAngle p a P H s c (fam.centre q)

noncomputable def assignedFrame {n : ℕ} (p : StressParams) (a : StressPaths n)
    (H s : ℝ) (fam : CentreFamily n) (K : GroupKey) : Frame :=
  if h : (groupCentres p a H s fam K).Nonempty then
    let i := (fam.centre ((groupCentres p a H s fam K).min' h)).anchor
    fun j => Int.floor ((scaledV a H (longCellMid (heightUnit K.scale) K.cell) i) j+1/2)
  else 0

end RepulsiveChaos
