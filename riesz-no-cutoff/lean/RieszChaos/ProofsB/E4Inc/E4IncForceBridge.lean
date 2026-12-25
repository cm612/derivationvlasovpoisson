module
public import RieszChaos.Soft.ExactCoulombDefs
public import RieszChaos.ProofsB.ECTruncMeas
public import RieszChaos.Proofs.BeApplyCent
public import RieszChaos.ProofsB.E4Inc.E4IncTripleKernel
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false
@[expose] public section
open MeasureTheory Set Filter Topology Finset
open scoped Topology InnerProductSpace ENNReal
namespace RieszChaos.ProofsB.E4Inc
open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
/-- The physical truncated force kernel `K^a(x - x')` on phase pairs. -/
noncomputable def truncatedForceKernel (χ : ℝ → ℝ) (a : ℝ) : Phase → Phase → Pos :=
  fun z z' => regularisedKernel 2 χ a (position z - position z')

/-- The raw (un-normalised) sum of the truncated force kernel over `k ≠ i`. -/
noncomputable def rawTruncatedAcceleration (χ : ℝ → ℝ) (a : ℝ) {N : ℕ}
    (Z : Config N) (i : Fin N) : Pos :=
  ∑ k ∈ Finset.univ.erase i, truncatedForceKernel χ a (Z i) (Z k)
lemma regularisedAcceleration_eq_raw (χ : ℝ → ℝ) (a : ℝ) {N : ℕ} (Z : Config N) (i : Fin N) :
    regularisedAcceleration χ a Z i = (N : ℝ)⁻¹ • rawTruncatedAcceleration χ a Z i := rfl
/-- Symmetry of the derivative of a symmetric pair kernel on any normed space. -/
lemma fderiv_pair_symm_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : E → E → ℝ} (hPsym : ∀ z z', P z z' = P z' z) {z z' : E} {w : E}
    (hF : DifferentiableAt ℝ (fun p : E × E => P p.1 p.2) (z', z)) :
    fderiv ℝ (fun p : E × E => P p.1 p.2) (z, z') ((0 : E), w) =
      fderiv ℝ (fun p : E × E => P p.1 p.2) (z', z) (w, (0 : E)) := by
  let F : E × E → ℝ := fun p => P p.1 p.2
  let S : E × E →L[ℝ] E × E :=
    (ContinuousLinearEquiv.prodComm ℝ E E).toContinuousLinearMap
  have hSapply : S (z, z') = (z', z) := by simp [S]
  have hSdiff : DifferentiableAt ℝ S (z, z') := S.differentiableAt
  have hF_at : DifferentiableAt ℝ F (S (z, z')) := by
    rw [hSapply]
    exact hF
  have hcomp := fderiv_comp (𝕜 := ℝ) (f := S) (g := F) (x := (z, z')) hF_at hSdiff
  have hfun : (F ∘ S) = F := by
    funext p
    exact (hPsym p.1 p.2).symm
  have hSfd : fderiv ℝ S (z, z') = S := S.fderiv
  rw [hfun, hSapply, hSfd] at hcomp
  change fderiv ℝ F (z, z') ((0 : E), w) = fderiv ℝ F (z', z) (w, (0 : E))
  rw [hcomp]
  simp [S]
lemma pairKernelVelocityDerivSecond_eq_first_of_symm
    {P : Phase → Phase → ℝ} (hPsym : ∀ z z', P z z' = P z' z)
    {z z' : Phase} {w : Pos}
    (hF : DifferentiableAt ℝ (fun p : Phase × Phase => P p.1 p.2) (z', z)) :
    pairKernelVelocityDerivSecond P z z' w =
      pairKernelVelocityDerivFirst P z' z w := by
  unfold pairKernelVelocityDerivSecond pairKernelVelocityDerivFirst
  exact fderiv_pair_symm_apply (P := P) hPsym (w := phaseVelocityTangent w) hF
/-- The velocity directional derivative of a differentiable pair kernel is the
inner product with `beG`. -/
lemma pairKernelVelocityDerivFirst_eq_inner_beG {P : Phase → Phase → ℝ}
    (hP : Differentiable ℝ (fun p : Phase × Phase => P p.1 p.2)) (z z' : Phase) (w : Pos) :
    pairKernelVelocityDerivFirst P z z' w = inner ℝ (beG P z z') w := by
  unfold pairKernelVelocityDerivFirst
  have hg : inner ℝ (beG P z z') w =
      fderiv ℝ (fun v : Pos => P (z.1, v) z') z.2 w := by
    unfold beG
    exact be_inner_gradient _ _ _
  rw [hg]
  have h := be_fderiv_slice2 (P := fun p : Phase × Phase => P p.1 p.2) hP z.1 z.2 z'
  have h2 := congrArg (fun L : Pos →L[ℝ] ℝ => L w) h
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply] at h2
  rw [h2]
  rfl
lemma pairKernelVelocityDerivFirst_eq_raw {P : Phase → Phase → ℝ}
    (hP : Differentiable ℝ (fun p : Phase × Phase => P p.1 p.2))
    (χ : ℝ → ℝ) (a : ℝ) {N : ℕ} (Z : Config N) (i j : Fin N) :
    pairKernelVelocityDerivFirst P (Z i) (Z j) (regularisedAcceleration χ a Z i) =
      (N : ℝ)⁻¹ * ∑ k ∈ Finset.univ.erase i,
        inner ℝ (beG P (Z i) (Z j)) (truncatedForceKernel χ a (Z i) (Z k)) := by
  rw [regularisedAcceleration_eq_raw, pairKernelVelocityDerivFirst_eq_inner_beG hP,
    inner_smul_right]
  congr 1
  unfold rawTruncatedAcceleration
  rw [inner_sum]
/-- Raw off-diagonal sum splits into repeated pair and distinct triple sums. -/
lemma sum_offdiag_rawAcc_eq
    {N : ℕ} (hN : 2 ≤ N) (Z : Config N)
    (G : Phase → Phase → Pos) (χ : ℝ → ℝ) (a : ℝ) :
    (∑ i : Fin N, ∑ j : Fin N,
        if i ≠ j then
          inner ℝ (G (Z i) (Z j)) (rawTruncatedAcceleration χ a Z i)
        else 0) =
      (∑ i : Fin N, ∑ j : Fin N,
        if i ≠ j then
          inner ℝ (G (Z i) (Z j)) (truncatedForceKernel χ a (Z i) (Z j))
        else 0) +
      (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
        if i ≠ j ∧ j ≠ k ∧ i ≠ k then
          inner ℝ (G (Z i) (Z j)) (truncatedForceKernel χ a (Z i) (Z k))
        else 0) := by
  classical
  -- split each inner sum over erase i
  have hinner : ∀ i j : Fin N, i ≠ j →
      (∑ k ∈ Finset.univ.erase i,
        inner ℝ (G (Z i) (Z j)) (truncatedForceKernel χ a (Z i) (Z k))) =
      inner ℝ (G (Z i) (Z j)) (truncatedForceKernel χ a (Z i) (Z j)) +
        ∑ k ∈ (Finset.univ.erase i).erase j,
          inner ℝ (G (Z i) (Z j)) (truncatedForceKernel χ a (Z i) (Z k)) := by
    intro i j hij
    have hj : j ∈ Finset.univ.erase i :=
      Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
    exact (Finset.add_sum_erase _ _ hj).symm
  -- rewrite LHS as double sum of repeated + remainder
  have hL : (∑ i : Fin N, ∑ j : Fin N,
        if i ≠ j then
          inner ℝ (G (Z i) (Z j)) (rawTruncatedAcceleration χ a Z i)
        else 0) =
      (∑ i : Fin N, ∑ j : Fin N,
        if i ≠ j then
          inner ℝ (G (Z i) (Z j)) (truncatedForceKernel χ a (Z i) (Z j))
        else 0) +
      (∑ i : Fin N, ∑ j : Fin N,
        if i ≠ j then
          ∑ k ∈ (Finset.univ.erase i).erase j,
            inner ℝ (G (Z i) (Z j)) (truncatedForceKernel χ a (Z i) (Z k))
        else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : i ≠ j
    · rw [ite_eq_left hij, ite_eq_left hij, ite_eq_left hij]
      unfold rawTruncatedAcceleration
      rw [inner_sum (Finset.univ.erase i)
        (fun k : Fin N => truncatedForceKernel χ a (Z i) (Z k))
        (G (Z i) (Z j))]
      exact hinner i j hij
    · rw [ite_eq_right hij, ite_eq_right hij, ite_eq_right hij]
      simp
  rw [hL]
  congr 1
  -- identify remainder with distinct triple sum
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hij : i ≠ j
  · rw [ite_eq_left hij]
    have herase : (Finset.univ.erase i).erase j =
        Finset.univ.filter (fun k : Fin N => k ≠ i ∧ k ≠ j) := by
      ext k; simp [and_comm]
    have hfilter : Finset.univ.filter (fun k : Fin N => i ≠ j ∧ j ≠ k ∧ i ≠ k) =
        Finset.univ.filter (fun k : Fin N => k ≠ i ∧ k ≠ j) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, hjk, hik⟩
        exact ⟨hik.symm, hjk.symm⟩
      · rintro ⟨hki, hkj⟩
        exact ⟨hij, fun h => hkj h.symm, fun h => hki h.symm⟩
    rw [herase, ← Finset.sum_filter, hfilter]
  · rw [ite_eq_right hij]
    symm
    apply Finset.sum_eq_zero
    intro k _
    simp [hij]
/-- A symmetric off-diagonal double sum equals the sum over `i < j` of both
orientations. -/
lemma sum_ne_eq_sum_lt_add_swap {N : ℕ} (h : Fin N → Fin N → ℝ) :
    (∑ i : Fin N, ∑ j : Fin N, if i ≠ j then h i j else 0) =
      ∑ i : Fin N, ∑ j : Fin N, if i < j then (h i j + h j i) else 0 := by
  classical
  have hpoint : ∀ i j : Fin N,
      (if i ≠ j then h i j else 0) =
        (if i < j then h i j else 0) + (if j < i then h i j else 0) := by
    intro i j
    by_cases hij : i < j
    · have hji : ¬ j < i := lt_asymm hij
      have hne : i ≠ j := ne_of_lt hij
      simp [hij, hji, hne]
    · by_cases hji : j < i
      · have hne : i ≠ j := ne_of_gt hji
        simp [hij, hji, hne]
      · have heq : i = j := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with h1 | h1
          · exact hij h1
          · exact hji h1
        subst heq
        simp
  calc
    (∑ i : Fin N, ∑ j : Fin N, if i ≠ j then h i j else 0)
        = ∑ i : Fin N, ∑ j : Fin N,
            ((if i < j then h i j else 0) + (if j < i then h i j else 0)) := by
          simp_rw [hpoint]
    _ = (∑ i : Fin N, ∑ j : Fin N, if i < j then h i j else 0) +
          (∑ i : Fin N, ∑ j : Fin N, if j < i then h i j else 0) := by
          simp_rw [Finset.sum_add_distrib]
    _ = (∑ i : Fin N, ∑ j : Fin N, if i < j then h i j else 0) +
          (∑ i : Fin N, ∑ j : Fin N, if i < j then h j i else 0) := by
          congr 1
          rw [Finset.sum_comm]
    _ = ∑ i : Fin N, ∑ j : Fin N, if i < j then (h i j + h j i) else 0 := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro i _
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro j _
          by_cases hij : i < j <;> simp [hij]
/-- The repeated-pair part of the truncated force term, normalised by `N⁻²`. -/
noncomputable def forceRepeatedPairSum (g L : Phase → Phase → Pos)
    (N : ℕ) (Z : Config N) : ℝ :=
  ((N : ℝ)⁻¹) ^ 2 * ∑ i : Fin N, ∑ j : Fin N,
    if i ≠ j then inner ℝ (g (Z i) (Z j)) (L (Z i) (Z j)) else 0
/-- The truncated force functional on a pair kernel `P`, before identifying the
physical kernel. -/
noncomputable def phasePairForceTerm (χ : ℝ → ℝ) (a : ℝ) {N : ℕ}
    (P : Phase → Phase → ℝ) (Z : Config N) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
    if i < j then
      pairKernelVelocityDerivFirst P (Z i) (Z j)
          (regularisedAcceleration χ a Z i) +
        pairKernelVelocityDerivSecond P (Z i) (Z j)
          (regularisedAcceleration χ a Z j)
    else 0
set_option maxHeartbeats 400000 in
/-- **Physical-kernel bridge.**  For a symmetric `C¹` pair kernel `P`, the
truncated force functional splits exactly into the normalised repeated-pair
kernel `forceRepeatedPairSum (beG P) K^a` and the distinct-triple kernel
`tripleDotSum (beG P) K^a` of the velocity gradient `beG P = ∇_v P`. -/
theorem phasePairForceTerm_eq_repeated_add_triple
    {N : ℕ} (hN : 2 ≤ N) (Z : Config N)
    (χ : ℝ → ℝ) (a : ℝ) (P : Phase → Phase → ℝ)
    (hPdiff : Differentiable ℝ (fun p : Phase × Phase => P p.1 p.2))
    (hPsym : ∀ z z', P z z' = P z' z) :
    phasePairForceTerm χ a P Z =
      forceRepeatedPairSum (beG P) (truncatedForceKernel χ a) N Z +
        tripleDotSum (beG P) (truncatedForceKernel χ a) N Z := by
  classical
  let L : Phase → Phase → Pos := truncatedForceKernel χ a
  let G : Phase → Phase → Pos := beG P
  let h : Fin N → Fin N → ℝ := fun i j =>
    pairKernelVelocityDerivFirst P (Z i) (Z j)
      (regularisedAcceleration χ a Z i)
  have hforce : phasePairForceTerm χ a P Z =
      (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
        if i < j then (h i j + h j i) else 0 := by
    unfold phasePairForceTerm
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : i < j
    · rw [ite_eq_left hij, ite_eq_left hij]
      have hsecond := pairKernelVelocityDerivSecond_eq_first_of_symm (P := P) hPsym
        (z := Z i) (z' := Z j)
        (w := regularisedAcceleration χ a Z j)
        (hPdiff (Z j, Z i))
      rw [hsecond]
    · rw [ite_eq_right hij, ite_eq_right hij]
  have hh : ∀ i j : Fin N, h i j =
      (N : ℝ)⁻¹ * ∑ k ∈ Finset.univ.erase i,
        inner ℝ (G (Z i) (Z j)) (L (Z i) (Z k)) := by
    intro i j
    dsimp [h, G, L]
    exact pairKernelVelocityDerivFirst_eq_raw hPdiff χ a Z i j
  have hS : ∀ i j : Fin N, (if i ≠ j then
        ∑ k ∈ Finset.univ.erase i,
          inner ℝ (G (Z i) (Z j)) (L (Z i) (Z k))
        else 0) =
      if i ≠ j then
        inner ℝ (G (Z i) (Z j))
          (rawTruncatedAcceleration χ a Z i)
      else 0 := by
    intro i j
    by_cases hij : i ≠ j
    · rw [ite_eq_left hij, ite_eq_left hij]
      unfold rawTruncatedAcceleration
      rw [inner_sum]
    · rw [ite_eq_right hij, ite_eq_right hij]
  have hsum : (∑ i : Fin N, ∑ j : Fin N, if i ≠ j then h i j else 0) =
      (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
        if i ≠ j then
          inner ℝ (G (Z i) (Z j)) (rawTruncatedAcceleration χ a Z i)
        else 0 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : i ≠ j
    · have hSij := hS i j
      rw [ite_eq_left hij, ite_eq_left hij] at hSij
      rw [ite_eq_left hij, ite_eq_left hij, hh i j, hSij]
    · rw [ite_eq_right hij, ite_eq_right hij, mul_zero]
  have hraw := sum_offdiag_rawAcc_eq (N := N) hN Z G χ a
  rw [hforce, ← sum_ne_eq_sum_lt_add_swap (N := N) h, hsum, hraw]
  unfold forceRepeatedPairSum tripleDotSum tripleDotKernel indeA
  ring
set_option maxHeartbeats 400000 in
/-- The physical truncated force term of `exactCoulombBackwardErrorTruncated`
is the repeated-pair plus distinct-triple kernel of `beG` applied to the
physical backward kernel. -/
theorem exactCoulombTruncatedForceTerm_eq_repeated_add_triple
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 2 ≤ N)
    {s t : ℝ} (hs : s ∈ softTimeInterval T0) (ht : t ∈ softTimeInterval T0)
    (Z : Config N) :
    let P : Phase → Phase → ℝ := fun z z' => exactCoulombPhysicalKernel D N t s z z'
    let L : Phase → Phase → Pos := truncatedForceKernel χ (exactTruncationScale N)
    exactCoulombTruncatedForceTerm D N s t Z =
      forceRepeatedPairSum (beG P) L N Z + tripleDotSum (beG P) L N Z := by
  intro P L
  have hPcd : ContDiff ℝ 1 (fun p : Phase × Phase => P p.1 p.2) :=
    contDiff_physKernel_phase (N := N) D hs ht
  have hPdiff : Differentiable ℝ (fun p : Phase × Phase => P p.1 p.2) :=
    hPcd.differentiable one_ne_zero
  have hPsym : ∀ z z', P z z' = P z' z := by
    intro z z'
    unfold P exactCoulombPhysicalKernel
    exact D.ops.Pkernel_symmetric N s hs t ht (D.Φ 0 s z) (D.Φ 0 s z')
  have h := phasePairForceTerm_eq_repeated_add_triple (N := N) hN Z χ
    (exactTruncationScale N) P hPdiff hPsym
  rw [show phasePairForceTerm χ (exactTruncationScale N) P Z =
      exactCoulombTruncatedForceTerm D N s t Z from rfl] at h
  exact h
/-- Subtraction linearity of the derivative of a pair kernel on any normed space. -/
lemma fderiv_pair_sub_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P₁ P₂ : E → E → ℝ} {x : E × E} {d : E × E}
    (h₁ : DifferentiableAt ℝ (fun p : E × E => P₁ p.1 p.2) x)
    (h₂ : DifferentiableAt ℝ (fun p : E × E => P₂ p.1 p.2) x) :
    fderiv ℝ (fun p : E × E => (fun z z' => P₁ z z' - P₂ z z') p.1 p.2) x d =
      fderiv ℝ (fun p : E × E => P₁ p.1 p.2) x d -
        fderiv ℝ (fun p : E × E => P₂ p.1 p.2) x d := by
  have hfun : (fun p : E × E => (fun z z' => P₁ z z' - P₂ z z') p.1 p.2) =
      (fun p : E × E => P₁ p.1 p.2) - (fun p : E × E => P₂ p.1 p.2) := rfl
  rw [hfun, fderiv_sub h₁ h₂]
  rfl
/-- Linearity of `pairKernelVelocityDerivFirst` under subtraction of kernels. -/
lemma pairKernelVelocityDerivFirst_sub
    {P₁ P₂ : Phase → Phase → ℝ} {z z' : Phase} {w : Pos}
    (h₁ : DifferentiableAt ℝ (fun p : Phase × Phase => P₁ p.1 p.2) (z, z'))
    (h₂ : DifferentiableAt ℝ (fun p : Phase × Phase => P₂ p.1 p.2) (z, z')) :
    pairKernelVelocityDerivFirst (fun z z' => P₁ z z' - P₂ z z') z z' w =
      pairKernelVelocityDerivFirst P₁ z z' w -
        pairKernelVelocityDerivFirst P₂ z z' w := by
  unfold pairKernelVelocityDerivFirst
  exact fderiv_pair_sub_apply h₁ h₂ (d := (phaseVelocityTangent w, (0 : Phase)))
/-- Linearity of `pairKernelVelocityDerivSecond` under subtraction of kernels. -/
lemma pairKernelVelocityDerivSecond_sub
    {P₁ P₂ : Phase → Phase → ℝ} {z z' : Phase} {w : Pos}
    (h₁ : DifferentiableAt ℝ (fun p : Phase × Phase => P₁ p.1 p.2) (z, z'))
    (h₂ : DifferentiableAt ℝ (fun p : Phase × Phase => P₂ p.1 p.2) (z, z')) :
    pairKernelVelocityDerivSecond (fun z z' => P₁ z z' - P₂ z z') z z' w =
      pairKernelVelocityDerivSecond P₁ z z' w -
        pairKernelVelocityDerivSecond P₂ z z' w := by
  unfold pairKernelVelocityDerivSecond
  exact fderiv_pair_sub_apply h₁ h₂ (d := ((0 : Phase), phaseVelocityTangent w))
/-- Subtraction linearity of the truncated force functional. -/
lemma phasePairForceTerm_sub
    {N : ℕ} (Z : Config N) (χ : ℝ → ℝ) (a : ℝ)
    (P₁ P₂ : Phase → Phase → ℝ)
    (h₁ : Differentiable ℝ (fun p : Phase × Phase => P₁ p.1 p.2))
    (h₂ : Differentiable ℝ (fun p : Phase × Phase => P₂ p.1 p.2)) :
    phasePairForceTerm χ a (fun z z' => P₁ z z' - P₂ z z') Z =
      phasePairForceTerm χ a P₁ Z - phasePairForceTerm χ a P₂ Z := by
  classical
  unfold phasePairForceTerm
  rw [← mul_sub]
  congr 1
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hij : i < j
  · rw [ite_eq_left hij, ite_eq_left hij, ite_eq_left hij]
    rw [pairKernelVelocityDerivFirst_sub (h₁ (Z i, Z j)) (h₂ (Z i, Z j)),
      pairKernelVelocityDerivSecond_sub (h₁ (Z i, Z j)) (h₂ (Z i, Z j))]
    ring
  · rw [ite_eq_right hij, ite_eq_right hij, ite_eq_right hij, sub_zero]
set_option maxHeartbeats 400000 in
/-- **Terminal-time increment of the force term.**  For two terminal times
`s ≤ t ≤ t'` in the soft interval, the difference of the physical truncated
force term is the repeated-pair plus distinct-triple kernel with the velocity
gradient `beG Q` of the backward-kernel increment
`Q = P_{s,t'} - P_{s,t}`. -/
theorem exactCoulombTruncatedForceTerm_sub_eq_repeated_add_triple
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 2 ≤ N)
    {s t t' : ℝ} (hs : s ∈ softTimeInterval T0)
    (ht : t ∈ softTimeInterval T0) (ht' : t' ∈ softTimeInterval T0)
    (Z : Config N) :
    let Q : Phase → Phase → ℝ := fun z z' =>
      exactCoulombPhysicalKernel D N t' s z z' - exactCoulombPhysicalKernel D N t s z z'
    let L : Phase → Phase → Pos := truncatedForceKernel χ (exactTruncationScale N)
    exactCoulombTruncatedForceTerm D N s t' Z -
        exactCoulombTruncatedForceTerm D N s t Z =
      forceRepeatedPairSum (beG Q) L N Z + tripleDotSum (beG Q) L N Z := by
  intro Q L
  let P₁ : Phase → Phase → ℝ := fun z z' => exactCoulombPhysicalKernel D N t' s z z'
  let P₂ : Phase → Phase → ℝ := fun z z' => exactCoulombPhysicalKernel D N t s z z'
  have hP₁cd : ContDiff ℝ 1 (fun p : Phase × Phase => P₁ p.1 p.2) :=
    contDiff_physKernel_phase (N := N) D hs ht'
  have hP₂cd : ContDiff ℝ 1 (fun p : Phase × Phase => P₂ p.1 p.2) :=
    contDiff_physKernel_phase (N := N) D hs ht
  have h₁ : Differentiable ℝ (fun p : Phase × Phase => P₁ p.1 p.2) :=
    hP₁cd.differentiable one_ne_zero
  have h₂ : Differentiable ℝ (fun p : Phase × Phase => P₂ p.1 p.2) :=
    hP₂cd.differentiable one_ne_zero
  have hsym₁ : ∀ z z', P₁ z z' = P₁ z' z := by
    intro z z'
    unfold P₁ exactCoulombPhysicalKernel
    exact D.ops.Pkernel_symmetric N s hs t' ht' (D.Φ 0 s z) (D.Φ 0 s z')
  have hsym₂ : ∀ z z', P₂ z z' = P₂ z' z := by
    intro z z'
    unfold P₂ exactCoulombPhysicalKernel
    exact D.ops.Pkernel_symmetric N s hs t ht (D.Φ 0 s z) (D.Φ 0 s z')
  have hQdiff : Differentiable ℝ (fun p : Phase × Phase => Q p.1 p.2) := by
    have hfun : (fun p : Phase × Phase => Q p.1 p.2) =
        (fun p : Phase × Phase => P₁ p.1 p.2) - (fun p : Phase × Phase => P₂ p.1 p.2) := rfl
    rw [hfun]
    exact h₁.sub h₂
  have hQsym : ∀ z z', Q z z' = Q z' z := by
    intro z z'
    change P₁ z z' - P₂ z z' = P₁ z' z - P₂ z' z
    rw [hsym₁ z z', hsym₂ z z']
  have hsub : exactCoulombTruncatedForceTerm D N s t' Z -
      exactCoulombTruncatedForceTerm D N s t Z =
        phasePairForceTerm χ (exactTruncationScale N) Q Z := by
    have e1 : exactCoulombTruncatedForceTerm D N s t' Z =
        phasePairForceTerm χ (exactTruncationScale N) P₁ Z := rfl
    have e2 : exactCoulombTruncatedForceTerm D N s t Z =
        phasePairForceTerm χ (exactTruncationScale N) P₂ Z := rfl
    rw [e1, e2]
    change phasePairForceTerm χ (exactTruncationScale N) P₁ Z -
        phasePairForceTerm χ (exactTruncationScale N) P₂ Z =
      phasePairForceTerm χ (exactTruncationScale N) (fun z z' => P₁ z z' - P₂ z z') Z
    exact (phasePairForceTerm_sub Z χ (exactTruncationScale N) P₁ P₂ h₁ h₂).symm
  rw [hsub]
  exact phasePairForceTerm_eq_repeated_add_triple (N := N) hN Z χ
    (exactTruncationScale N) Q hQdiff hQsym
end RieszChaos.ProofsB.E4Inc
