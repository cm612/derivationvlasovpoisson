module

public import RieszChaos.ProofsB.EcUFlow
public import RieszChaos.ProofsB.E4Inc.E4IncForceBridge
public import RieszChaos.ProofsB.M3DiscardedCore
public import RieszChaos.ProofsB.M3DiscardedFiniteness
public import RieszChaos.ProofsB.ECTruncMeas
public import RieszChaos.ProofsB.TailLocalization

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Set Filter Topology Finset
open scoped Topology ENNReal NNReal InnerProductSpace

namespace RieszChaos.ProofsB.E4Disc

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
open RieszChaos.ProofsB.E4Inc

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}

/-! ## Discarded force kernel and the generic force functional -/

/-- The exact Coulomb force kernel `K(x - x')` on phase pairs. -/
noncomputable def rieszForceKernel : Phase → Phase → Pos :=
  fun z z' => rieszKernel 2 (position z - position z')

/-- The discarded force kernel `(K - K^a)(x - x')`. -/
noncomputable def discardedForceKernel (χ : ℝ → ℝ) (a : ℝ) : Phase → Phase → Pos :=
  fun z z' => rieszForceKernel z z' - truncatedForceKernel χ a z z'

/-- The raw sum of a force kernel over `k ≠ i`. -/
noncomputable def rawAccOf (L : Phase → Phase → Pos) {N : ℕ}
    (Z : Config N) (i : Fin N) : Pos :=
  ∑ k ∈ Finset.univ.erase i, L (Z i) (Z k)

/-- The force functional with force kernel `L` applied to the symmetric pair
kernel `P`: `N^{-1} Σ_{i<j} [∇_{v_i}P · ā_i + ∇_{v_j}P · ā_j]` with
`ā_i = N^{-1} Σ_{k≠i} L(Z_i,Z_k)`. -/
noncomputable def forceTermOf (L : Phase → Phase → Pos) (P : Phase → Phase → ℝ) {N : ℕ}
    (Z : Config N) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
    if i < j then
      pairKernelVelocityDerivFirst P (Z i) (Z j) ((N : ℝ)⁻¹ • rawAccOf L Z i) +
        pairKernelVelocityDerivSecond P (Z i) (Z j) ((N : ℝ)⁻¹ • rawAccOf L Z j)
    else 0

lemma forceTermOf_truncatedForceKernel {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} {s t : ℝ}
    (hs : s ∈ softTimeInterval T0) (ht : t ∈ softTimeInterval T0) (Z : Config N) :
    exactCoulombTruncatedForceTerm D N s t Z =
      forceTermOf (truncatedForceKernel χ (exactTruncationScale N))
        (fun z z' => exactCoulombPhysicalKernel D N t s z z') Z := by
  unfold exactCoulombTruncatedForceTerm forceTermOf rawAccOf
  rfl

/-! ## Linearity of the directional derivatives -/

lemma phaseVelocityTangent_add (w₁ w₂ : Pos) :
    phaseVelocityTangent (w₁ + w₂) = phaseVelocityTangent w₁ + phaseVelocityTangent w₂ := by
  unfold phaseVelocityTangent
  ext <;> simp [Prod.add_def]

lemma phaseVelocityTangent_smul (c : ℝ) (w : Pos) :
    phaseVelocityTangent (c • w) = c • phaseVelocityTangent w := by
  unfold phaseVelocityTangent
  ext <;> simp [Prod.smul_def]

lemma phasePositionTangent_add (w₁ w₂ : Pos) :
    phasePositionTangent (w₁ + w₂) = phasePositionTangent w₁ + phasePositionTangent w₂ := by
  unfold phasePositionTangent
  ext <;> simp [Prod.add_def]

lemma phasePositionTangent_smul (c : ℝ) (w : Pos) :
    phasePositionTangent (c • w) = c • phasePositionTangent w := by
  unfold phasePositionTangent
  ext <;> simp [Prod.smul_def]

lemma tangent_add_eq (u w : Pos) :
    phasePositionTangent u + phaseVelocityTangent w = (u, w) := by
  unfold phasePositionTangent phaseVelocityTangent
  ext <;> simp [Prod.add_def]

lemma pairKernelVelocityDerivFirst_add (P : Phase → Phase → ℝ) (z z' : Phase) (w₁ w₂ : Pos) :
    pairKernelVelocityDerivFirst P z z' (w₁ + w₂) =
      pairKernelVelocityDerivFirst P z z' w₁ + pairKernelVelocityDerivFirst P z z' w₂ := by
  unfold pairKernelVelocityDerivFirst
  have h : ((phaseVelocityTangent (w₁ + w₂), (0 : Phase)) : Phase × Phase) =
      (phaseVelocityTangent w₁, (0 : Phase)) + (phaseVelocityTangent w₂, (0 : Phase)) := by
    rw [phaseVelocityTangent_add]; ext <;> simp [Prod.add_def]
  rw [h, map_add]

lemma pairKernelVelocityDerivFirst_smul (P : Phase → Phase → ℝ) (z z' : Phase) (c : ℝ) (w : Pos) :
    pairKernelVelocityDerivFirst P z z' (c • w) =
      c * pairKernelVelocityDerivFirst P z z' w := by
  unfold pairKernelVelocityDerivFirst
  have h : ((phaseVelocityTangent (c • w), (0 : Phase)) : Phase × Phase) =
      c • ((phaseVelocityTangent w, (0 : Phase)) : Phase × Phase) := by
    rw [phaseVelocityTangent_smul]; ext <;> simp [Prod.smul_def]
  rw [h, map_smul, smul_eq_mul]

lemma pairKernelVelocityDerivFirst_sub (P : Phase → Phase → ℝ) (z z' : Phase) (w₁ w₂ : Pos) :
    pairKernelVelocityDerivFirst P z z' (w₁ - w₂) =
      pairKernelVelocityDerivFirst P z z' w₁ - pairKernelVelocityDerivFirst P z z' w₂ := by
  have h : w₁ - w₂ = w₁ + (-1 : ℝ) • w₂ := by
    rw [neg_one_smul]; abel
  rw [h, pairKernelVelocityDerivFirst_add, pairKernelVelocityDerivFirst_smul]
  ring

lemma pairKernelVelocityDerivSecond_add (P : Phase → Phase → ℝ) (z z' : Phase) (w₁ w₂ : Pos) :
    pairKernelVelocityDerivSecond P z z' (w₁ + w₂) =
      pairKernelVelocityDerivSecond P z z' w₁ + pairKernelVelocityDerivSecond P z z' w₂ := by
  unfold pairKernelVelocityDerivSecond
  have h : (((0 : Phase), phaseVelocityTangent (w₁ + w₂)) : Phase × Phase) =
      ((0 : Phase), phaseVelocityTangent w₁) + ((0 : Phase), phaseVelocityTangent w₂) := by
    rw [phaseVelocityTangent_add]; ext <;> simp [Prod.add_def]
  rw [h, map_add]

lemma pairKernelVelocityDerivSecond_smul (P : Phase → Phase → ℝ) (z z' : Phase) (c : ℝ) (w : Pos) :
    pairKernelVelocityDerivSecond P z z' (c • w) =
      c * pairKernelVelocityDerivSecond P z z' w := by
  unfold pairKernelVelocityDerivSecond
  have h : (((0 : Phase), phaseVelocityTangent (c • w)) : Phase × Phase) =
      c • (((0 : Phase), phaseVelocityTangent w) : Phase × Phase) := by
    rw [phaseVelocityTangent_smul]; ext <;> simp [Prod.smul_def]
  rw [h, map_smul, smul_eq_mul]

lemma pairKernelVelocityDerivSecond_sub (P : Phase → Phase → ℝ) (z z' : Phase) (w₁ w₂ : Pos) :
    pairKernelVelocityDerivSecond P z z' (w₁ - w₂) =
      pairKernelVelocityDerivSecond P z z' w₁ - pairKernelVelocityDerivSecond P z z' w₂ := by
  have h : w₁ - w₂ = w₁ + (-1 : ℝ) • w₂ := by
    rw [neg_one_smul]; abel
  rw [h, pairKernelVelocityDerivSecond_add, pairKernelVelocityDerivSecond_smul]
  ring

lemma pairKernelPositionDerivFirst_add (P : Phase → Phase → ℝ) (z z' : Phase) (w₁ w₂ : Pos) :
    pairKernelPositionDerivFirst P z z' (w₁ + w₂) =
      pairKernelPositionDerivFirst P z z' w₁ + pairKernelPositionDerivFirst P z z' w₂ := by
  unfold pairKernelPositionDerivFirst
  have h : ((phasePositionTangent (w₁ + w₂), (0 : Phase)) : Phase × Phase) =
      (phasePositionTangent w₁, (0 : Phase)) + (phasePositionTangent w₂, (0 : Phase)) := by
    rw [phasePositionTangent_add]; ext <;> simp [Prod.add_def]
  rw [h, map_add]

lemma pairKernelPositionDerivSecond_add (P : Phase → Phase → ℝ) (z z' : Phase) (w₁ w₂ : Pos) :
    pairKernelPositionDerivSecond P z z' (w₁ + w₂) =
      pairKernelPositionDerivSecond P z z' w₁ + pairKernelPositionDerivSecond P z z' w₂ := by
  unfold pairKernelPositionDerivSecond
  have h : ((((0 : Phase), phasePositionTangent (w₁ + w₂))) : Phase × Phase) =
      ((0 : Phase), phasePositionTangent w₁) + ((0 : Phase), phasePositionTangent w₂) := by
    rw [phasePositionTangent_add]; ext <;> simp [Prod.add_def]
  rw [h, map_add]

/-- Decomposition of a phase-pair directional derivative into the four
position/velocity directional derivatives. -/
lemma fderiv_pair_direction_decomp {P : Phase → Phase → ℝ} {z z' : Phase}
    (hP : DifferentiableAt ℝ (fun p : Phase × Phase => P p.1 p.2) (z, z'))
    (u w u' w' : Pos) :
    fderiv ℝ (fun p : Phase × Phase => P p.1 p.2) (z, z')
        ((phasePositionTangent u + phaseVelocityTangent w,
          phasePositionTangent u' + phaseVelocityTangent w')) =
      pairKernelPositionDerivFirst P z z' u +
        pairKernelVelocityDerivFirst P z z' w +
        pairKernelPositionDerivSecond P z z' u' +
        pairKernelVelocityDerivSecond P z z' w' := by
  have h1 : ((phasePositionTangent u + phaseVelocityTangent w,
      phasePositionTangent u' + phaseVelocityTangent w') : Phase × Phase) =
      (phasePositionTangent u, (0 : Phase)) + (phaseVelocityTangent w, (0 : Phase)) +
        ((0 : Phase), phasePositionTangent u') + ((0 : Phase), phaseVelocityTangent w') := by
    ext <;> simp [Prod.add_def]
  rw [h1]
  simp only [map_add]
  unfold pairKernelPositionDerivFirst pairKernelVelocityDerivFirst
    pairKernelPositionDerivSecond pairKernelVelocityDerivSecond
  ring

/-! ## The force-functional bridge on collision-free configurations -/

lemma forceTermOf_eq_inner (L : Phase → Phase → Pos) (P : Phase → Phase → ℝ)
    (hP : Differentiable ℝ (fun p : Phase × Phase => P p.1 p.2))
    (hPsym : ∀ z z', P z z' = P z' z) {N : ℕ} (Z : Config N) :
    forceTermOf L P Z =
      (N : ℝ)⁻¹ ^ 2 * ∑ i : Fin N, ∑ j : Fin N,
        if i < j then
          inner ℝ (beG P (Z i) (Z j)) (rawAccOf L Z i) +
            inner ℝ (beG P (Z j) (Z i)) (rawAccOf L Z j)
        else 0 := by
  unfold forceTermOf
  have hsum : (∑ i : Fin N, ∑ j : Fin N,
        if i < j then
          pairKernelVelocityDerivFirst P (Z i) (Z j) ((N : ℝ)⁻¹ • rawAccOf L Z i) +
            pairKernelVelocityDerivSecond P (Z i) (Z j) ((N : ℝ)⁻¹ • rawAccOf L Z j)
        else 0) =
      ∑ i : Fin N, ∑ j : Fin N,
        (N : ℝ)⁻¹ * (if i < j then
          inner ℝ (beG P (Z i) (Z j)) (rawAccOf L Z i) +
            inner ℝ (beG P (Z j) (Z i)) (rawAccOf L Z j)
        else 0) := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : i < j
    · rw [ite_eq_left hij, ite_eq_left hij]
      rw [pairKernelVelocityDerivFirst_smul P _ _ _ _,
        pairKernelVelocityDerivSecond_smul P _ _ _ _,
        pairKernelVelocityDerivFirst_eq_inner_beG hP (Z i) (Z j),
        pairKernelVelocityDerivSecond_eq_first_of_symm hPsym (hP (Z j, Z i)),
        pairKernelVelocityDerivFirst_eq_inner_beG hP (Z j) (Z i)]
      ring
    · simp [hij]
  rw [hsum]
  simp only [← Finset.mul_sum]
  ring

/-- Additivity of `rawAccOf` in the kernel. -/
lemma rawAccOf_sub (L₁ L₂ : Phase → Phase → Pos) {N : ℕ} (Z : Config N) (i : Fin N) :
    rawAccOf (fun z z' => L₁ z z' - L₂ z z') Z i = rawAccOf L₁ Z i - rawAccOf L₂ Z i := by
  unfold rawAccOf
  rw [Finset.sum_sub_distrib]

lemma forceTermOf_sub (L₁ L₂ : Phase → Phase → Pos) (P : Phase → Phase → ℝ) {N : ℕ}
    (Z : Config N) :
    forceTermOf (fun z z' => L₁ z z' - L₂ z z') P Z =
      forceTermOf L₁ P Z - forceTermOf L₂ P Z := by
  unfold forceTermOf
  rw [← mul_sub]
  congr 1
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hij : i < j
  · simp only [hij, ite_true]
    rw [rawAccOf_sub, smul_sub, rawAccOf_sub, smul_sub,
      pairKernelVelocityDerivFirst_sub, pairKernelVelocityDerivSecond_sub]
    ring
  · simp [hij]

end RieszChaos.ProofsB.E4Disc
