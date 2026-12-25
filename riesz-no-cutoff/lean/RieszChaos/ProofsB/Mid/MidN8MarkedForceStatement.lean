module
public import RieszChaos.ProofsB.Mid.MidN8MarkedComplement
public import RieszChaos.ProofsB.Mid.MidN8ShiftedRows
public import RieszChaos.ProofsB.Mid.MidN8ImpulseDerivativeFacts
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.Proofs MeasureTheory Finset Set
open scoped ENNReal
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 3000000
/-- Conditional expectation of the actual force discrepancy times the
shifted coefficient and derivative A. All three exceptional labels
are retained exactly; no maximum over particle labels is taken. -/
def MidN8MarkedForceStatement {α T d : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : 1<α) (hd : 0≤d) (hdhalf : d<1/2) (hαd : α≤2-d)
    (hb : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ) : Prop :=
    ∃ C CE : ℝ,0≤C ∧ 0≤CE ∧ ∀ s∈profileTimeInterval T,∀ N : ℕ,0<N→
    let μ := vlasovMeasure f s
    ∀ i j k : Fin N,i≠j→i≠k→j≠k→∀ srcK : Bool,
    ∀ G : Phase→Phase→Phase→ℝ≥0∞,∀ Q : Phase→Phase→ℝ≥0∞,
    Measurable (fun q : Phase×Phase×Phase=>G q.1 q.2.1 q.2.2)→Measurable (Function.uncurry Q)→
    ∀ D W R Rw : ℝ≥0∞,
    (∀ i k,∫⁻ j,G i j k ∂μ≤D)→
    (∀ i k,∫⁻ j,G i j k*ENNReal.ofReal ‖rieszKernel α (position (if srcK then k else i)-position j)‖ ∂μ≤W)→
    (∀ i,∫⁻ k,Q i k ∂μ≤R)→
    (∀ i,∫⁻ k,Q i k*ENNReal.ofReal ‖rieszKernel α (position i-position k)‖ ∂μ≤Rw)→
    let Δ (Z : Config N) := rieszAcceleration α Z (if srcK then k else i)-rieszField α f s (position (Z (if srcK then k else i)))
    (∫⁻ Z : Config N,G (Z i) (Z j) (Z k)*Q (Z i) (Z k)*ENNReal.ofReal ‖Δ Z‖ ∂(Measure.pi fun _ : Fin N=>μ))≤
      ENNReal.ofReal (C*(N:ℝ)^(-(1+d)/3))*(D*R)+ (N:ℝ≥0∞)⁻¹*(W*R+D*Rw+ENNReal.ofReal (3*CE)*(D*R))
end RieszChaos.ProofsB
