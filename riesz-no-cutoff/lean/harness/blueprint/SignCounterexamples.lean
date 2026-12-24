import RieszChaos.Estimates.Sign
import RieszChaos.Loss.PathLoss

/-!
# Counterexamples and regression checks for the explicit prediction

The first example preserves the contradiction of the obsolete
`PredictionData` interface at `N = 1`, using a local copy so the obsolete
interface itself is not restored to the library. The next examples preserve
the block-family failures at `N = 0,1` and for an all-`N` family. The final
examples check that the explicit recursion and thresholded block families
avoid those failures.
-/

open RieszChaos

namespace RieszChaos.Blueprint

/-- The obsolete prediction interface, retained only as a counterexample. -/
structure LegacyPredictionData (α T : ℝ) (f : ℝ → Phase → ℝ)
    (row : ScalesRow) (χ : ℝ → ℝ) where
  predicted : (N : ℕ) → (i j k : Fin N) → ℝ → Config N → Phase
  initial : ∀ N i j k Z, predicted N i j k 0 Z = Z k
  measurable : ∀ N i j k, Measurable (fun p : ℝ × Config N =>
    predicted N i j k p.1 p.2)
  left_omission : ∀ N i j u Z Z', (∀ k, k ≠ j → Z k = Z' k) →
    predicted N i j i u Z = predicted N i j i u Z'
  right_omission : ∀ N i j u Z Z', (∀ k, k ≠ i → Z k = Z' k) →
    predicted N i j j u Z = predicted N i j j u Z'

/-- The obsolete interface is contradictory at `N = 1`. -/
example {α T : ℝ} {f : ℝ → Phase → ℝ} {row : ScalesRow} {χ : ℝ → ℝ}
    (D : LegacyPredictionData α T f row χ) : False := by
  let Z0 : Config 1 := fun _ => ((0 : Pos), (0 : Pos))
  let e : Pos := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  let Z1 : Config 1 := fun _ => (e, (0 : Pos))
  have hcond : ∀ k : Fin 1, k ≠ (0 : Fin 1) → Z0 k = Z1 k := by
    intro k hk
    fin_cases k
    exact (hk rfl).elim
  have h := D.left_omission 1 (0 : Fin 1) (0 : Fin 1) 0 Z0 Z1 hcond
  have h0 := D.initial 1 (0 : Fin 1) (0 : Fin 1) (0 : Fin 1) Z0
  have h1 := D.initial 1 (0 : Fin 1) (0 : Fin 1) (0 : Fin 1) Z1
  have hEq : Z0 (0 : Fin 1) = Z1 (0 : Fin 1) := by
    rw [← h0, ← h1]
    exact h
  have hcoord := congrArg (fun z : Phase => z.1 (0 : Fin 3)) hEq
  simp [Z0, Z1, e, EuclideanSpace.single] at hcoord

example : SignBlock 0 → False := by
  intro b
  cases b with
  | pair i j hij => exact Fin.elim0 i
  | triple i j k hij hik hjk Θ => exact Fin.elim0 i

example : SignBlock 1 → False := by
  intro b
  cases b with
  | pair i j hij => exact hij (Fin.ext (by omega))
  | triple i j k hij hik hjk Θ => exact hij (Fin.ext (by omega))

example (r : ℕ) (hr : 0 < r) : ¬ Nonempty ((N : ℕ) → Fin r → SignBlock N) := by
  rintro ⟨blocks⟩
  let e : Fin r := ⟨0, hr⟩
  exact (show SignBlock 0 → False from by
    intro b; cases b with
    | pair i => exact Fin.elim0 i
    | triple i => exact Fin.elim0 i) (blocks 0 e)

/-- The R4-fix 1 multiplier: arbitrary exponential growth at the fixed early
value `N = 3`, and zero thereafter. -/
noncomputable def earlyMultiplier (N : ℕ) (zi _zk : Phase) : ℝ :=
  if N = 3 then Real.exp (‖zi‖ ^ 10) else 0

/-- One triple block per `N ≥ 3`, carrying `earlyMultiplier`. -/
noncomputable def earlyBlocks (N : ℕ) (hN : 3 ≤ N) : Fin 1 → SignBlock N :=
  fun _ => SignBlock.triple
    ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
    (by intro h; have hv : (0 : ℕ) = 1 := congrArg Fin.val h; omega)
    (by intro h; have hv : (0 : ℕ) = 2 := congrArg Fin.val h; omega)
    (by intro h; have hv : (1 : ℕ) = 2 := congrArg Fin.val h; omega)
    (earlyMultiplier N)

/-- The obsolete family hypotheses hold despite the arbitrary early
multiplier: from `N = 4` it is identically zero. This is the counterexample
to requiring product integrability at every earlier `N`. -/
example (row : ScalesRow) :
    SignBlocksValidFrom row (fun N hN => earlyBlocks N hN) := by
  constructor
  · intro N hN e
    change Measurable (Function.uncurry (earlyMultiplier N))
    unfold earlyMultiplier
    split_ifs <;> fun_prop
  · intro e η hη
    refine ⟨0, le_rfl, ?_⟩
    filter_upwards [Filter.eventually_ge_atTop 4] with N hN
    intro hN₀ zi zk
    have hN3 : N ≠ 3 := by omega
    simp [earlyBlocks, SignBlock.multiplier, SignBlock.isTriple, earlyMultiplier, hN3]

example (zi zk : Phase) : earlyMultiplier 3 zi zk = Real.exp (‖zi‖ ^ 10) := by
  simp [earlyMultiplier]

/-- A pair block exists as soon as `N = 2`. -/
example : Nonempty (SignBlock 2) :=
  ⟨SignBlock.pair 0 1 (by decide)⟩

/-- Every fixed block count has a valid disjoint family above a threshold. -/
example (row : ScalesRow) (r : ℕ) :
    ∃ n₀ : ℕ, 3 ≤ n₀ ∧ ∃ blocks : (N : ℕ) → n₀ ≤ N → Fin r → SignBlock N,
      SignBlocksValidFrom row blocks ∧ SignBlocksDisjointFrom blocks :=
  exists_signBlocksFamily row r

/-- The explicit recursion is defined at `N = 1`; its initial-value theorem
applies where the obsolete interface was contradictory. -/
example {α T : ℝ} {f : ℝ → Phase → ℝ}
    (flow : IndependentVlasovFlow α T f) (χ : ℝ → ℝ) (row : ScalesRow)
    {s : ℝ} (hs : s ∈ profileTimeInterval T) (Z : Config 1) :
    predictedPath α χ row flow.Φ 0 s 1 0 0 0 0 Z = Z 0 :=
  predictedPath_initial flow.characteristic hs χ row 0 1 0 0 0 Z

/-- The 2b1-fix 1 counterexample: a time-dependent test can vanish at `s = 0`
while its transport derivative is nonzero.  Bounding only `a 0` therefore does
not bound `D_N X_{N,0}(a_0)`. -/
example (lam : ℝ) :
    let a : ℝ → Phase → ℝ := fun t _ => lam * t
    let S : ℝ → Config 1 → Config 1 := fun _ => id
    let Φ : ℝ → ℝ → Phase → Phase := fun _ _ => id
    let Z : Config 1 := fun _ => (0, 0)
    pathLossTransportDerivative 1 S (pathLossFieldObservable Φ a) 0 Z = lam := by
  simp [pathLossTransportDerivative, pathLossFieldObservable,
    pulledBackEmpiricalField, vlasovPullback, backwardCharacteristic,
    empiricalField_one]
  have hu : UniqueDiffWithinAt ℝ (profileTimeInterval 1) 0 := by
    rw [show profileTimeInterval 1 = Set.Icc (0 : ℝ) 2 by
      norm_num [profileTimeInterval]]
    exact uniqueDiffOn_Icc (by norm_num) 0 (by simp)
  simpa using
    (hasDerivWithinAt_id 0 (profileTimeInterval 1)).const_mul lam |>.derivWithin hu

end RieszChaos.Blueprint
