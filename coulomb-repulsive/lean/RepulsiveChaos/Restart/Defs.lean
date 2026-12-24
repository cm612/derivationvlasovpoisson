module
public import RepulsiveChaos.Likelihood.Average
public import RepulsiveChaos.Likelihood.Identity
public import RepulsiveChaos.Step.Prices
public import RepulsiveChaos.Restart.Shell.Defs

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Classical
open scoped ENNReal

/-- A_{ik} from the endpoint array at b alone; forward uses a→b, backward
b→a. φ group law identifies the forward endpoint representation with
fullImpulse. -/
noncomputable def impulseAtEnd (δ σ : ℝ) (N : ℕ) (back : Bool)
    (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase)
    (a b : ℝ) (z z' : Phase) : Phase :=
  let start := if back then b else a
  let finish := if back then a else b
  ∫ u in start..finish,
    let v := charge N • coreForce (coreRadius δ N) σ
        ((φ u b z).1-(φ u b z').1) -
      ((N:ℝ)-1)⁻¹ • E f u (φ u b z).1
    (((finish-u)/spacingD N) • v,v)

abbrev FlaggedImpulse := Phase × ℝ

noncomputable def clipImpulse (ell bound : ℝ) (A : Phase) : FlaggedImpulse :=
  if ‖A‖ ≤ ell+2*bound then (A,0) else (0,ell)

noncomputable def coefficient {N : ℕ} (δ σ : ℝ) (back : Bool) (ell bound : ℝ)
    (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase)
    (a b : ℝ) (Z : Config N) (J : Finset (Fin N)) (i : Fin N) : FlaggedImpulse :=
  ∑ j ∈ J.filter (fun j => j ≠ i),
    clipImpulse ell bound (impulseAtEnd δ σ N back f φ a b (Z i) (Z j))

noncomputable def gradGram (N : ℕ) (μ : Measure Phase)
    (g : Phase → Phase → Phase →L[ℝ] ℝ) (z z' : Phase) : ℝ :=
  (N:ℝ)*∫ w, ‖g z w‖*‖g z' w‖ ∂μ

/-- L1: canonical near-primitive list from reference marks alone. Absolute rows
toward S for all centres; changes of O_L(p) labels cost o(pD) when deleting
from this list. P2 and A03. The size `Cdel, Kdel` of the deletions is an input: the consumer (L8, C2) has its own constants. -/
def CanonicalRows {N : ℕ} (δ σ : ℝ) (χ : ℝ → ℝ) (f : ℝ → Phase → ℝ)
    (φ : ℝ → ℝ → Phase → Phase) (t : ℝ) (Z : Config N)
    (S : Finset (Fin N)) (γ : ℝ) : Prop :=
  let K := nearForce χ δ σ N
  let P := primitiveP f φ K N (avgTau δ N) t
  let B := primitiveB f φ K N (avgTau δ N) t
  |pairSum S P Z| ≤ likelihoodScale δ N*(N:ℝ)^(-γ) ∧
  ∀ i, (∑ j ∈ S.filter (fun j => j ≠ i), (|P (Z i) (Z j)| +
      avgTau δ N*|B (Z i) (Z j)|)) ≤ spacingD N*(N:ℝ)^(-γ)

/-- L8: deterministic endpoint comparison, computed on retained actual and
reference arrays; proof uses simultaneous L2–L7 and C3 via transfer. -/
noncomputable def restartEndpointError {N : ℕ} (χ : ℝ → ℝ) (s : PhysicalStep N)
    (S : Finset (Fin N)) : ℝ :=
  let P := primitiveP s.f s.φ (nearForce χ s.δ s.σ N) N (avgTau s.δ N) s.b
  pairSum S P (physical s s.b) - pairSum S P (refStep s false s.b)

/-- C2: large component work (uncentred sign), using the same fixed physical
components, each unordered pair counted once. -/
noncomputable def largeStepWork {N : ℕ} (χ : ℝ → ℝ) (s : PhysicalStep N) : ℝ :=
  charge N * ∫ t in Icc s.a s.b,
    ∑ i ∈ largeLabels s.tuning (physical s) s.a s.b,
      ∑ j ∈ (componentLabels (physical s) s.a s.b (stepSide s.tuning N) i).filter
          (fun j => i < j),
        pairScore s.f (nearForce χ s.δ s.σ N) t (physical s t i) (physical s t j)

/-- Deterministic consecutive clipped intervals, including a final partial step. -/
noncomputable def shortIntervals (tuning : StepTuning) (N : ℕ) (t : ℝ) :
    List (ℝ × ℝ) :=
  (List.range ⌈t/stepLength tuning N⌉₊).map
    (fun j => (min t ((j:ℝ)*stepLength tuning N),
      min t (((j:ℝ)+1)*stepLength tuning N)))

noncomputable def largeWork {N : ℕ} (χ : ℝ → ℝ) (δ σ t : ℝ)
    (tuning : StepTuning) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase)
    (Z : Config N) : ℝ :=
  ((shortIntervals tuning N t).map (fun ab => largeStepWork χ
    (⟨δ,σ,tuning,f,φ,Z,ab.1,ab.2⟩ : PhysicalStep N))).sum

end RepulsiveChaos
