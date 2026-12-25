module

public import RieszChaos.ProofsB.Mid.MidN9TailBudget

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos Filter MeasureTheory Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

/-- Actual second norm written in terms of the real integral.
The certificate includes integrability of the square. -/
noncomputable def midRawL2 {N : ℕ} (f : ℝ  →  Phase  →  ℝ) (s : ℝ) (F : Config N  →  ℝ) : ℝ :=
  Real.sqrt (∫ X,F X^2 ∂(productLaw f s N))

/-- Exact raw, untruncated interfaces of the midpoint proof. This is
not a new hypothesis of the frozen theorem: it specifies precisely
what the physical N1–N8 estimates must supply to the verified N9
closure. The actual triangular P first norm/tails and actual B norm
have been proved separately. All estimates refer to one profile law,
and not to a modified or truncated particle law. -/
structure MidRawCertificate (α T : ℝ) (f : ℝ  →  Phase  →  ℝ) (K : Set ℝ) (sc : ℝ  →  MidScales)
    (χ : ℝ  →  ℝ) (S : (N : ℕ)  →  ℝ  →  Config N  →  Config N) (δ : ℝ) where
  P : ℝ  →  (N : ℕ)  →  ConfigObservable N
  Z : ℝ  →  (N : ℕ)  →  ConfigObservable N
  W : ℝ  →  (N : ℕ)  →  ℝ  →  Config N  →  ℝ
  symP : ∀ z∈K,∀ N t (τ : Equiv.Perm (Fin N)) X,P z N t (X ∘ τ)=P z N t X
  symZ : ∀ z∈K,∀ N t (τ : Equiv.Perm (Fin N)) X,Z z N t (X ∘ τ)=Z z N t X
  measP : ∀ z∈K,∀ N,Measurable (Function.uncurry (P z N))
  measZ : ∀ z∈K,∀ N,Measurable (Function.uncurry (Z z N))
  tdP : ∀ z∈K,∀ N,TransportDifferentiable T (S N) (P z N)
  tdZ : ∀ z∈K,∀ N,TransportDifferentiable T (S N) (Z z N)
  intP : ∀ z∈K,∀ N s,s∈Icc (0:ℝ) T → Integrable (P z N s) (productLaw f s N)
  intZ : ∀ z∈K,∀ N s,s∈Icc (0:ℝ) T → Integrable (Z z N s) (productLaw f s N)
  intZ2 : ∀ z∈K,∀ N s,s∈Icc (0:ℝ) T → Integrable (fun X=>Z z N s X^2) (productLaw f s N)
  measB : ∀ z∈K,∀ N s,s∈Icc (0:ℝ) T → AEStronglyMeasurable
    (fun X : Config N=>pairKernelAverage (shellSymmetrisedKernel α χ ((sc z).r N) f s) X) (productLaw f s N)
  measW : ∀ z∈K,∀ N s,s∈Icc (0:ℝ) T → AEStronglyMeasurable (W z N s) (productLaw f s N)
  intB2 : ∀ z∈K,∀ N s,s∈Icc (0:ℝ) T → Integrable
    (fun X : Config N=>pairKernelAverage (shellSymmetrisedKernel α χ ((sc z).r N) f s) X^2) (productLaw f s N)
  intW2 : ∀ z∈K,∀ N s,s∈Icc (0:ℝ) T → Integrable (fun X=>W z N s X^2) (productLaw f s N)
  intE₁ : ∀ z∈K,∀ N s,s∈Icc (0:ℝ) T → Integrable
    (fun X=>particleTransportDerivative T (S N) (P z N) s X+
      pairKernelAverage (shellSymmetrisedKernel α χ ((sc z).r N) f s) X+W z N s X) (productLaw f s N)
  intE₂ : ∀ z∈K,∀ N s,s∈Icc (0:ℝ) T → Integrable
    (fun X=>particleTransportDerivative T (S N) (Z z N) s X-W z N s X) (productLaw f s N)
  Pfirst : UniformShellTimeStarBound K T
    (fun z N s=>configL1Norm f s (P z N s)) (fun z N=>Real.sqrt ((sc z).h N)*(sc z).r N^(sc z).d)
  Zsecond : UniformShellTimeStarBound K T (fun z N s=>midRawL2 f s (Z z N s))
    (fun z N=>(sc z).L N*midU (sc z) N)
  Bsecond : UniformShellTimeStarBound K T (fun z N s=>midRawL2 f s
    (fun X : Config N=>pairKernelAverage (shellSymmetrisedKernel α χ ((sc z).r N) f s) X))
    (fun z N=>midSourceB (sc z) N)
  Wsecond : UniformShellTimeStarBound K T (fun z N s=>midRawL2 f s (W z N s))
    (fun z N=>midTNormScale (sc z) N)
  Ptail : ∀ a : ℝ,0<a → ∃ C : ℝ,0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,∀ z∈K,∀ s∈Icc (0:ℝ) T,
    (productLaw f s N).real {X | midCutoffLam δ N/2 < |P z N s X|} ≤ C*(N:ℝ)^(-a)
  rawResidual : UniformShellTimeStarBound K T
    (fun z N s=>configL1Norm f s (fun X=>particleTransportDerivative T (S N) (P z N) s X+
      pairKernelAverage (shellSymmetrisedKernel α χ ((sc z).r N) f s) X+W z N s X)+
      configL1Norm f s (fun X=>particleTransportDerivative T (S N) (Z z N) s X-W z N s X))
    (fun z N=>midRawResidualScale (sc z) N)

end RieszChaos.ProofsB
