module

public import RieszChaos.ProofsB.Cut.CutMicroRows
public import RieszChaos.Estimates.MidDefs

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Filter Set
open scoped InnerProductSpace ENNReal

noncomputable def cut_triple_scale (r : ScalesRow) (N : ℕ) :=
  let d : ℝ := r.d
  let h := signH r N
  let R := signRstar r N
  let b := signB r N
  let m := signm r N
  ((N : ℝ)^2 * b^2 * R^(2+d))^2 +
    (N : ℝ)^3 * h^2 * R^(2+2*d) * b^4 +
    (N : ℝ)^2 * h^2 * R^(2+2*d) * b^2 / m +
    (N : ℝ)^2 * h * R^(2*d) * b^4 +
    (N : ℝ) * h * R^(2*d) * b^2 / m +
    (N : ℝ) * h^2 * R^(2+2*d) * cut_tri_scale r N / m^2

/-- A bounded deterministic weight and a normalized visit multiplier.
The two factors can be scaled outside the sum. -/
noncomputable def cut_triple (D : CutTrial) (n N : ℕ) (s : ℝ)
    (β : ℝ → ℝ) (Θ : Phase → Phase → ℝ) (Z : Config N) :=
  ((N : ℝ) * signm D.row N)⁻¹ *
    ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, ∑ k ∈ predictionIndexSet i j,
      ∫ u in (20 * signm D.row N)..signH D.row N,
        β u * cut_raw D n N s i j u Z * Θ (Z i) (Z k)

def cut_E5 : Prop := ∀ D : CutTrial, cut_uniform D (cut_triple_scale D.row)
  fun n N s B =>
    ∀ β : ℝ → ℝ, Measurable β → (∀ u, |β u| ≤ 1) →
    ∀ Θ : Phase → Phase → ℝ, Measurable (Function.uncurry Θ) →
    (∀ z z', |Θ z z'| ≤ switchS D.row N z z') →
    let X := fun Z => (cut_triple D n N s β Θ Z)^2
    Integrable X (productLaw (D.F N) s N) ∧ (∫ Z, X Z ∂productLaw (D.F N) s N) ≤ B

noncomputable def cut_pair_scale (r : ScalesRow) (N : ℕ) :=
  let R := signRstar r N
  let h := signH r N
  let d : ℝ := r.d
  Real.sqrt h * R^d + Real.sqrt N * h * R^(1+d) + N * R^(2+d)

def cut_E6a : Prop := ∀ D : CutTrial, cut_uniform D (cut_pair_scale D.row)
  fun n N s B =>
    let L := cut_raw D n N
    let μ := productLaw (D.F N) s N
    eLpNorm (cutP D.row L s) 2 μ ≤ ENNReal.ofReal B ∧
    eLpNorm (fun Z => signH D.row N * cutA D.row L s Z) 2 μ ≤ ENNReal.ofReal B

/-- E0 is on the whole profile interval for transport. For the estimates
only the smaller interval [0,T] is needed. -/
def cut_E0 : Prop := ∀ D : CutTrial, ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
  let P := cut_primitive D n N
  Measurable (Function.uncurry P) ∧ TransportDifferentiable D.T (D.S N) P ∧
  ContDiffOn ℝ 1 (Function.uncurry P) (profileTimeInterval D.T ×ˢ univ) ∧
  (∀ s (σ : Equiv.Perm (Fin N)) Z, P s (Z ∘ σ) = P s Z) ∧
  ∀ s ∈ Icc 0 D.T, MicroIntegrable D.T (D.F N) (D.S N) P (cut_Q D N) s

/-- A fixed positive gain is required on the subcritical row only. -/
def cut_gain (D : CutTrial) (P : ℕ → ℕ → ℝ → ℝ → Prop) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ cut_uniform D (fun N =>
    if (D.row.d : ℝ) = 0 then S11.transcostHscale D.row N else (N : ℝ)^(-δ)) P

def cut_E6b : Prop := ∀ D : CutTrial, cut_gain D fun n N s B =>
  let P := cut_primitive D n N
  configL1Norm (D.F N) s (P s) ≤ signH D.row N * B ∧
  midResidualL1 D.T (D.F N) (D.S N) P (cut_Q D N) s ≤ B

def cut_E7 : Prop := ∀ D : CutTrial,
  cut_uniform D (fun N => (N : ℝ)^(-(3 : ℝ)/100)) fun n N s B =>
    eLpNorm (cut_primitive D n N s) 64 (productLaw (D.F N) s N) ≤ ENNReal.ofReal B

def cut_E8source : Prop := ∀ D : CutTrial, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
  ∀ s ∈ Icc 0 D.T, let Q := fun Z : Config N => pairKernelAverage (cut_Q D N s) Z
  MemLp Q 2 (productLaw (D.F N) s N) ∧
  eLpNorm Q 2 (productLaw (D.F N) s N) ≤ ENNReal.ofReal (C * (N : ℝ)^((49 : ℝ)/100))

noncomputable def cut_clipped (D : CutTrial) (n N : ℕ) :=
  micTruncObs micLambda (cut_threshold N) (cut_primitive D n N)

def cut_E8a : Prop := ∀ D : CutTrial, cut_gain D fun n N s B =>
  let P := cut_clipped D n N
  Measurable (Function.uncurry P) ∧ TransportDifferentiable D.T (D.S N) P ∧
  (∀ Z, |P s Z| ≤ 2 * cut_threshold N) ∧
  MicroIntegrable D.T (D.F N) (D.S N) P (cut_Q D N) s ∧
  configL1Norm (D.F N) s (P s) ≤ signH D.row N * B ∧
  midResidualL1 D.T (D.F N) (D.S N) P (cut_Q D N) s ≤ B

def cut_E8b : Prop := ∀ D : CutTrial,
  cut_uniform D (fun N => S11.transcostHscale D.row N * (N : ℝ)^(-(8 : ℝ)/1000))
    fun _ N s B =>
      let X := fun Z : Config N =>
        pairKernelAverage (cut_small D N s) Z - pairKernelAverage (cut_Q D N s) Z
      Integrable X (productLaw (D.F N) s N) ∧ configL1Norm (D.F N) s X ≤ B

noncomputable def cut_mid_Q (_T : ℝ) (f : ℝ → Phase → ℝ) (a : ℝ → Phase → Pos)
    (χ : ℝ → ℝ) (r : ℝ) (s : ℝ) :=
  separatelyCentredKernel (vlasovMeasure f s) (fun z z' =>
    ⟪a s z - a s z', shellRieszKernel 2 χ r (position z - position z')⟫_ℝ)

/-- Symbol version of the midpoint bounds at the Coulomb scales, with a
local family, including comparison against non-profile continuations. -/
def cut_symbol_mid : Prop :=
  ∀ {T : ℝ} {f : ℝ → Phase → ℝ}, BaseProfile 2 T f → UniformPolynomialLogDerivativeBounds T f →
    ∀ a, UniformPolynomialSymbolBounds T a → ∀ χ, SmoothCutoff χ →
    ∀ S : (N : ℕ) → ℝ → Config N → Config N, (∀ N, IsRieszParticleFlow 2 (S N)) →
    let K := Icc (95 / 1000 : ℝ) (5457 / 10000)
    let sc := expScalesCoulomb
    ∃ P : ℝ → (N : ℕ) → SymbolCorrectionFamily N,
    (∀ z ∈ K, ∀ N, SmoothSymmetricCorrection T (S N) (P z N f a)) ∧
    (∀ z ∈ K, ∀ N s, s ∈ Icc 0 T →
      MicroIntegrable T f (S N) (P z N f a) (cut_mid_Q T f a χ ((sc z).r N)) s) ∧
    (∃ B : ℝ → ℕ → ℝ, (∀ z ∈ K, ∀ N s, s ∈ Icc 0 T → ∀ Z, |P z N f a s Z| ≤ B z N) ∧
      ∃ η : ℝ, 0 < η ∧ UniformLittlePowerWith K η B (fun _ _ => 1)) ∧
    UniformShellTimeStarBound K T (fun z N s => configL1Norm f s (P z N f a s))
      (fun z N => Real.sqrt ((sc z).h N) + (sc z).L N * (sc z).H N) ∧
    (∃ σ : ℝ, 0 < σ ∧ UniformShellTimeStarBound K T
      (fun z N s => midResidualL1 T f (S N) (P z N f a) (cut_mid_Q T f a χ ((sc z).r N)) s)
      (fun z N => (sc z).h N ^ (-(1 : ℝ)/2) + (N : ℝ)^(-σ) * (sc z).H N)) ∧
    ∀ z ∈ K, ∀ N s, s ∈ Icc 0 T → ∀ g b,
      EqOn f g (Icc 0 (s + max ((sc z).h N / 4) ((sc z).L N))) →
      EqOn a b (Icc 0 (s + max ((sc z).h N / 4) ((sc z).L N))) → P z N f a s = P z N g b s

end RieszChaos.ProofsB
