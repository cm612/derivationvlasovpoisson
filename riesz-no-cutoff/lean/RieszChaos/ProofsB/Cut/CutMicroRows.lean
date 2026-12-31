module

public import RieszChaos.Estimates.MicroDefs
public import RieszChaos.ProofsB.Cut.SignInput
public import RieszChaos.ProofsB.Cut.CutDefs
public import RieszChaos.ProofsB.Cut.TwoVisitSwitch
public import RieszChaos.ProofsB.Cut.Truncation
public import RieszChaos.ProofsB.S10.Corrected.Defs
public import RieszChaos.ProofsB.S11Defs
public import RieszChaos.ProofsB.IndependentFlowSupport

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Filter Set
open scoped InnerProductSpace ENNReal ContDiff

/-- The variation is in the two phase slots only. The time s+u is constant along
the space-time direction. Both tested variations include the derivative in s. -/
noncomputable def cut_LT {α T : ℝ} {g : ℝ → Phase → ℝ}
    (flow : IndependentVlasovFlow α T g) (a : ℝ → Phase → Pos) (χ : ℝ → ℝ)
    (row : ScalesRow) (n : ℕ) (s : ℝ) {N : ℕ} (i j : Fin N) (u : ℝ) (Z : Config N) :=
  let L := fun p : Phase × Phase =>
    ⟪a (s + u) p.1 - a (s + u) p.2,
      predictionForce α χ row N (position p.1 - position p.2)⟫_ℝ *
      (1 - χ (‖velocity p.1 - velocity p.2‖ / signW row N))
  let Y := fun k => predictedPath α χ row flow.Φ n s N i j k u Z
  let V := fun k => S10Corrected.testedVariationTs α T χ row flow.Φ n s N i j k n u Z
  fderiv ℝ L (Y i, Y j) (V i, V j)

noncomputable def cut_transcost {α T : ℝ} {g : ℝ → Phase → ℝ}
    (flow : IndependentVlasovFlow α T g) (f : ℝ → Phase → ℝ) (a : ℝ → Phase → Pos)
    (χ : ℝ → ℝ) (row : ScalesRow) (n N : ℕ) (s : ℝ) :=
  (1 / (N : ℝ)) * ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·),
    ∫ u in (0 : ℝ)..signH row N, ∫ Z : Config N,
      (1 - cutEta χ row N u * cutSwitch χ row i j Z) *
        |cut_LT flow a χ row n s i j u Z| ∂productLaw f s N

/-- Team B's score estimate, one scale row, TeX 1695–1700. -/
def cut_transcost_input : Prop :=
  ∀ {α T : ℝ} {f : ℝ → Phase → ℝ}, IsRieszExponent α → StrongProfile α T f →
    ∀ row : ScalesRow, IsSignScaleRow row → (row.d : ℝ) ≤ 2 - α →
    ∀ χ, SmoothCutoff χ → ∃ n₀ : ℕ, 3 ≤ n₀ ∧ ∀ n ≥ n₀,
    ∀ flow : IndependentVlasovFlow α T f,
    CoulombCutoff.IsTimeDepFlow (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) flow.Φ →
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 T,
      cut_transcost flow f (velocityScore f) χ row n N s ≤
        C * (N : ℝ) ^ η * S11.transcostBound row N

/-- The reserve case. This spells out the flatness and envelope assumptions
without importing the headline theorems through ZeroDensityDefs. -/
structure CutMixture (α T : ℝ) (g : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase)
    (F : ℕ → ℝ → Phase → ℝ) : Prop where
  nonnegative : ∀ t ∈ profileTimeInterval T, ∀ z, 0 ≤ g t z
  classical : IsClassicalVlasovOnInterval α T g
  schwartz : UniformSchwartz T g
  mass : (∫ z, g 0 z) = 1
  flat : ∀ n : ℕ, 0 < n → ∀ l : ℝ, l ∈ Ioo 0 1 →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z, ‖iteratedFDeriv ℝ n (g 0) z‖ ≤ C * g 0 z ^ (1-l)
  mixture : ∃ G : Phase → ℝ, (∀ z, 0 < G z) ∧ ContDiff ℝ (⊤ : ℕ∞) G ∧
    Integrable G ∧ (∫ z, G z) = 1 ∧
    (∀ n k : ℕ, ∃ C : ℝ, ∀ z, (1 + ‖z‖)^k * ‖iteratedFDeriv ℝ n G z‖ ≤ C) ∧
    (∀ n : ℕ, ∃ C : ℝ, ∀ z, ‖iteratedFDeriv ℝ n G z‖ ≤ C * G z) ∧
    (∃ C : ℝ, ∀ z, g 0 z ≤ C * G z ^ 2) ∧
    ∀ (N : ℕ) t z, t ∈ profileTimeInterval T →
      let η := min (1/2 : ℝ) ((N : ℝ)^(-2 : ℝ))
      F N t z = (1-η) * g t z + η * G (Φ 0 t z)

/-- A family of symbols with the bounds of the score of a mixture: every phase derivative is
bounded by an arbitrarily small power of the particle number, and, uniformly in the particle
number, by a polynomial. Example: a symbol of polynomial growth, truncated at a radius which grows
slower than every power of the particle number. -/
structure CutSmallSymbol (T : ℝ) (a : ℕ → ℝ → Phase → Pos) : Prop where
  jets : ∀ (m : ℕ) {ε : ℝ}, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ N, 1 ≤ N → ∀ t ∈ profileTimeInterval T,
    ContDiff ℝ (m : ℕ∞ω) (a N t) ∧
      ∀ i, i ≤ m → ∀ z, ‖iteratedFDeriv ℝ i (a N t) z‖ ≤ C * (N:ℝ)^ε
  poly : ∀ m : ℕ, ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ N, 1 ≤ N → ∀ t ∈ profileTimeInterval T,
    ∀ z, ‖iteratedFDeriv ℝ m (a N t) z‖ ≤ C * japaneseBracket z ^ k
  cont : ∀ N, 1 ≤ N → Continuous (Function.uncurry fun t => a N (flowClamp T t))
  der : ∀ N, 1 ≤ N →
    Continuous fun p : ℝ × Phase => fderiv ℝ (a N (flowClamp T p.1)) p.2

/-- Keep the law, symbol and field separate. In the last two regimes the law is
a mixture transported by the field of g; the symbol is its score, which depends on N, or, in the
Coulomb case, any family with the same bounds. -/
structure CutTrial where
  α : ℝ
  T : ℝ
  g : ℝ → Phase → ℝ
  F : ℕ → ℝ → Phase → ℝ
  a : ℕ → ℝ → Phase → Pos
  χ : ℝ → ℝ
  row : ScalesRow
  flow : IndependentVlasovFlow α T g
  S : (N : ℕ) → ℝ → Config N → Config N
  hα : IsRieszExponent α
  hrow : IsSignScaleRow row
  hd : (row.d : ℝ) ≤ 2 - α
  hχ : SmoothCutoff χ
  hS : ∀ N, IsRieszParticleFlow α (S N)
  hT : 0 < T
  meas : ∀ N, 1 ≤ N → ∀ s ∈ profileTimeInterval T, Measurable (F N s)
  prob : ∀ N, 1 ≤ N → ∀ s ∈ profileTimeInterval T, IsProbabilityMeasure (vlasovMeasure (F N) s)
  frame : IsVlasovFrame α T g flow.Φ
  clamped : CoulombCutoff.IsTimeDepFlow
    (CoulombCutoff.vlasovField (flowClampedRieszField α T g)) flow.Φ
  regime : ((∀ N, F N = g) ∧ BaseProfile α T g ∧
     ((StrongProfile α T g ∧ ∀ N, a N = velocityScore g) ∨
      (α = 2 ∧ UniformPolynomialLogDerivativeBounds T g ∧
        ∃ A, UniformPolynomialSymbolBounds T A ∧ ∀ N, a N = A))) ∨
    (CutMixture α T g flow.Φ F ∧
      ((∀ N, a N = velocityScore (F N)) ∨ (α = 2 ∧ CutSmallSymbol T a)))

/-- The symbol of a mixture trial. -/
def cut_mix_symbol (D : CutTrial) : Prop :=
  (∀ N, D.a N = velocityScore (D.F N)) ∨ (D.α = 2 ∧ CutSmallSymbol D.T D.a)

noncomputable def cut_raw (D : CutTrial) (n N : ℕ) (s : ℝ) (i j : Fin N) :=
  cutPredictedSymbol (fun t => D.a N (flowClamp D.T t)) D.χ D.row D.flow n s i j

noncomputable def cut_primitive (D : CutTrial) (n N : ℕ) : ConfigObservable N :=
  cutP D.row (cutL D.χ D.row (cut_raw D n N))

noncomputable def cut_Q (D : CutTrial) (N : ℕ) (s : ℝ) (z z' : Phase) :=
  ⟪D.a N s z - D.a N s z', predictionForce D.α D.χ D.row N
    (position z - position z')⟫_ℝ * (1 - D.χ (‖velocity z - velocity z'‖ / signW D.row N))

noncomputable def cut_small (D : CutTrial) (N : ℕ) (s : ℝ) :=
  separatelyCentredKernel (vlasovMeasure (D.F N) s) (fun z z' =>
    D.χ (‖position z - position z'‖ / signRstar D.row N) * symbolKernel D.α (D.a N) s z z')

noncomputable def cut_tri_scale (r : ScalesRow) (N : ℕ) :=
  let p := predictionP r
  let b := signB r N
  let m := signm r N
  signH r N ^ 4 + (signRstar r N / m) ^ 2 +
    b ^ 2 * predictionTheta r N b ^ (3 - 4*p) / m ^ 2 + (b/m) ^ (3/(1+p))

/-- All losses are arbitrary and all constants are chosen before N and s. -/
def cut_uniform (D : CutTrial) (rate : ℕ → ℝ) (P : ℕ → ℕ → ℝ → ℝ → Prop) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T, P n N s (C * (N : ℝ) ^ η * rate N)

def cut_E1 : Prop := ∀ D : CutTrial,
  cut_uniform D (fun N => signH D.row N * signRstar D.row N ^ (2 * (D.row.d : ℝ)))
    fun n N s B => ∀ i j : Fin N, i ≠ j →
      let X := fun Z => (∫ u in (0 : ℝ)..signH D.row N, |cut_raw D n N s i j u Z|)^2
      Integrable X (productLaw (D.F N) s N) ∧ (∫ Z, X Z ∂productLaw (D.F N) s N) ≤ B

/-- Two predictions and one visit, including a repeated edge, or one
prediction and two visits. Offsets are independent. -/
def cut_E2 : Prop := ∀ D : CutTrial, cut_uniform D (cut_tri_scale D.row)
  fun n N s B => ∀ i j k : Fin N, i ≠ j → k ∈ predictionIndexSet i j →
    ∀ u ∈ Icc (20 * signm D.row N) (signH D.row N),
    ∀ v ∈ Icc (20 * signm D.row N) (signH D.row N),
    let μ := productLaw (D.F N) s N
    let L := fun l t Z => |cut_raw D n N s i l t Z|
    let V := fun x y (Z : Config N) => switchS D.row N (Z x) (Z y)
    let R := signRstar D.row N ^ (1 + (D.row.d : ℝ))
    (∫ Z, L j u Z * L k v Z * V j k Z ∂μ) ≤ B * R^2 ∧
    (∫ Z, L j u Z * L k v Z * V i j Z ∂μ) ≤ B * R^2 ∧
    (∫ Z, L j u Z * V i k Z * V j k Z ∂μ) ≤ B * R * signM D.row N

noncomputable def cut_swc_scale (r : ScalesRow) (N : ℕ) :=
  let d : ℝ := r.d
  let M := signM r N
  let h := signH r N
  let R := signRstar r N
  let b := signB r N
  let m := signm r N
  (N : ℝ)^2 * h * R^(1+d) * (m/b * M * (N : ℝ)^(-(1+d)/3) + b/N) +
    N * (m/b) * M * R^d * h^d

def cut_E3 : Prop := ∀ D : CutTrial, cut_uniform D (cut_swc_scale D.row)
  fun n N s B =>
    let Δ := fun (Z : Config N) (i : Fin N) =>
      ((0 : Pos), S10.newtonAccel D.α N Z i - rieszField D.α D.g s (position (Z i)))
    (N : ℝ)⁻¹ * (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·),
      ∫ u in (0 : ℝ)..signH D.row N, ∫ Z : Config N,
        |cutEta D.χ D.row N u * cut_raw D n N s i j u Z *
          fderiv ℝ (cutSwitch D.χ D.row i j) Z (Δ Z)| ∂productLaw (D.F N) s N) ≤ B

noncomputable def cut_two_scale (r : ScalesRow) (N : ℕ) :=
  let A := signH r N * signRstar r N ^ (1+(r.d : ℝ))
  (N : ℝ)^3 * A * signm r N * signB r N ^ 4 + (N : ℝ)^2 * A * signB r N ^ 2 * cut_tri_scale r N

def cut_E4 : Prop := ∀ D : CutTrial, cut_uniform D (cut_two_scale D.row)
  fun n N s B =>
    ((N : ℝ) * signm D.row N)⁻¹ * (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·),
      ∫ u in (20 * signm D.row N)..signH D.row N, ∫ Z : Config N,
        |cut_raw D n N s i j u Z| * cut_twoVisitPairs (cut_twoVisitFactors i j)
          (cut_twoVisitS D.row i j Z) ∂productLaw (D.F N) s N) ≤ B

end RieszChaos.ProofsB
