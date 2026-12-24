module

public import RieszChaos.Proofs.BeIdentityA
public import RieszChaos.Proofs.BeIdentityB
public import RieszChaos.Proofs.BeIdentityC
public import RieszChaos.Proofs.BeIdentityD
public import RieszChaos.Proofs.BeApply

/-!
# Step D (part 2): assembly of the residual identity

Collects the pair sums, the field terms and the linearised compositions, and compares them with
`beErr`, using the algebraic lemma `bi_alg`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Finset
open scoped InnerProduct InnerProductSpace ENNReal

namespace RieszChaos.Proofs

open RieszChaos

/-- Symmetrisation of an ordered pair sum over `Fin N`. -/
theorem bi_sum_pair {N : ℕ} (F : Fin N → Fin N → ℝ) :
    ∑ i : Fin N, ∑ j : Fin N, (if i < j then F i j + F j i else 0) =
      ∑ i : Fin N, ∑ j : Fin N, (if i ≠ j then F i j else 0) := by
  have hL : ∀ i j : Fin N, (if i < j then F i j + F j i else 0) =
      (if i < j then F i j else 0) + (if i < j then F j i else 0) := by
    intro i j; split_ifs <;> simp
  have hR : ∀ i j : Fin N, (if i ≠ j then F i j else 0) =
      (if i < j then F i j else 0) + (if j < i then F i j else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, ne_of_lt h, not_lt_of_gt h]
    · simp
    · simp [h, ne_of_gt h, not_lt_of_gt h]
  simp only [hL, hR, Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_comm

/-- The physical composition `∫ P(x,u) L(u,y) du` with the linearised kernel on the right. -/
noncomputable def biPL (α : ℝ) (f : ℝ → Phase → ℝ) (s : ℝ) (P : Phase → Phase → ℝ)
    (x y : Phase) : ℝ :=
  ∫ u, P x u * linearisedKernel α f s u y ∂(vlasovMeasure f s)

/-- The field-pair term `⟪∇_vQ(z_i,z_j), δ_i⟫` with `δ_i = 𝔞_i - E(x_i)`. -/
noncomputable def biF {N : ℕ} (α : ℝ) (f : ℝ → Phase → ℝ) (s : ℝ) (P : Phase → Phase → ℝ)
    (Z : Config N) (i j : Fin N) : ℝ :=
  inner ℝ (beG P (Z i) (Z j)) (rieszAcceleration α Z i - rieszField α f s (position (Z i)))

/-- Symmetry of the physical kernel turns the linearised composition into `biPL`. -/
theorem bi_LP_eq {α : ℝ} {f : ℝ → Phase → ℝ} {s : ℝ} {P : Phase → Phase → ℝ}
    (hsym : ∀ x y : Phase, P x y = P y x) (x y : Phase) :
    ∫ u, linearisedKernel α f s u x * P u y ∂(vlasovMeasure f s) = biPL α f s P y x := by
  unfold biPL
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  simp only
  rw [hsym u y]
  ring

/-- The acceleration pairing in coordinates: `biF` is the sum over `k ≠ i` minus the field. -/
theorem bi_F_eq {N : ℕ} (α : ℝ) (f : ℝ → Phase → ℝ) (s : ℝ) (P : Phase → Phase → ℝ)
    (Z : Config N) (i j : Fin N) :
    biF α f s P Z i j = (N : ℝ)⁻¹ * ∑ k : Fin N,
        (if k ≠ i then inner ℝ (beG P (Z i) (Z j)) (rieszKernel α ((Z i).1 - (Z k).1)) else 0)
      - inner ℝ (beG P (Z i) (Z j)) (rieszField α f s (Z i).1) := by
  unfold biF rieszAcceleration
  rw [inner_sub_right, real_inner_smul_right, inner_sum]
  congr 1
  congr 1
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun k _ => rfl
  ext k
  simp [Finset.mem_erase]

/-- The pair sums of the time derivative, the pair kernel and the quadratic kernel of
`backwardError`, rewritten with the field and linearised terms. -/
theorem bi_pair_sum {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {R : ℝ}
    (hα : IsRieszExponent α) (hbase : BaseProfile α T f)
    (hχ : SmoothCutoff χ) (hR : 0 < R) (D : RegularisedBackwardData α T f χ R) {N : ℕ}
    {s t : ℝ} (hs : s ∈ profileTimeInterval T) (ht : t ∈ profileTimeInterval T)
    (Z : Config N) :
    (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, (if i < j then
        (bi_G D s t (D.base.Φ 0 s (Z i)) (D.base.Φ 0 s (Z j)) +
          fderiv ℝ (fun p : Phase × Phase => D.Pkernel s t p.1 p.2) (D.base.Φ 0 s (Z i),
            D.base.Φ 0 s (Z j))
            (fderiv ℝ (fun y : Phase => D.base.Φ 0 s y) (Z i)
              (0, rieszAcceleration α Z i - rieszField α f s (position (Z i))),
             fderiv ℝ (fun y : Phase => D.base.Φ 0 s y) (Z j)
              (0, rieszAcceleration α Z j - rieszField α f s (position (Z j)))))
        else 0)
      + pairKernelAverage (bKernel (regularisedLinearisedKernel α χ R f) s) Z
      - pairKernelAverage (backwardQuadraticKernel D s t) Z
    = (N : ℝ)⁻¹ * (∑ i : Fin N, ∑ j : Fin N, if i ≠ j then
          biF α f s (backwardPhysicalKernel D s t) Z i j else 0)
      + (N : ℝ)⁻¹ * (∑ i : Fin N, ∑ j : Fin N, if i ≠ j then
          biPL α f s (backwardPhysicalKernel D s t) (Z i) (Z j) else 0) := by
  set P := backwardPhysicalKernel D s t with hPdef
  have hsymP : ∀ x y : Phase, P x y = P y x := fun x y => D.symmetric s hs t ht _ _
  have hpt : ∀ i j : Fin N,
      (if i < j then (bi_G D s t (D.base.Φ 0 s (Z i)) (D.base.Φ 0 s (Z j)) +
          fderiv ℝ (fun p : Phase × Phase => D.Pkernel s t p.1 p.2) (D.base.Φ 0 s (Z i),
            D.base.Φ 0 s (Z j))
            (fderiv ℝ (fun y : Phase => D.base.Φ 0 s y) (Z i)
              (0, rieszAcceleration α Z i - rieszField α f s (position (Z i))),
             fderiv ℝ (fun y : Phase => D.base.Φ 0 s y) (Z j)
              (0, rieszAcceleration α Z j - rieszField α f s (position (Z j))))) else 0)
      + (if i < j then bKernel (regularisedLinearisedKernel α χ R f) s (Z i) (Z j) else 0)
      - (if i < j then backwardQuadraticKernel D s t (Z i) (Z j) else 0)
      = if i < j then (biPL α f s P (Z i) (Z j) + biPL α f s P (Z j) (Z i)) +
          (biF α f s P Z i j + biF α f s P Z j i) else 0 := by
    intro i j
    by_cases h : i < j
    · simp only [if_pos h]
      rw [bi_pair_term hα hbase hχ hR D hs ht (Z i) (Z j) _ _]
      rw [← bi_LP_eq hsymP (Z i) (Z j)]
      have hFi : inner ℝ (beG P (Z i) (Z j)) (rieszAcceleration α Z i -
          rieszField α f s (position (Z i))) = biF α f s P Z i j := rfl
      have hFj : inner ℝ (beG P (Z j) (Z i)) (rieszAcceleration α Z j -
          rieszField α f s (position (Z j))) = biF α f s P Z j i := rfl
      rw [hFi, hFj]
      simp only [bKernel, symmetrisedKernel, transposedKernel]
      unfold biPL
      ring
    · simp [h]
  unfold pairKernelAverage
  have hA : ∑ i : Fin N, ∑ j : Fin N, (if i < j then
        (bi_G D s t (D.base.Φ 0 s (Z i)) (D.base.Φ 0 s (Z j)) +
          fderiv ℝ (fun p : Phase × Phase => D.Pkernel s t p.1 p.2) (D.base.Φ 0 s (Z i),
            D.base.Φ 0 s (Z j))
            (fderiv ℝ (fun y : Phase => D.base.Φ 0 s y) (Z i)
              (0, rieszAcceleration α Z i - rieszField α f s (position (Z i))),
             fderiv ℝ (fun y : Phase => D.base.Φ 0 s y) (Z j)
              (0, rieszAcceleration α Z j - rieszField α f s (position (Z j)))))
        else 0)
      + (∑ i : Fin N, ∑ j : Fin N, (if i < j then bKernel (regularisedLinearisedKernel α χ R f) s
          (Z i) (Z j) else 0))
      - (∑ i : Fin N, ∑ j : Fin N, (if i < j then backwardQuadraticKernel D s t (Z i) (Z j)
          else 0))
      = ∑ i : Fin N, ∑ j : Fin N, (if i < j then (biPL α f s P (Z i) (Z j) +
          biPL α f s P (Z j) (Z i)) + (biF α f s P Z i j + biF α f s P Z j i) else 0) := by
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hpt i j
  have hsplit : ∀ i j : Fin N, (if i < j then (biPL α f s P (Z i) (Z j) +
        biPL α f s P (Z j) (Z i)) + (biF α f s P Z i j + biF α f s P Z j i) else 0)
      = (if i < j then (biPL α f s P (Z i) (Z j) + biPL α f s P (Z j) (Z i)) else 0)
        + (if i < j then (biF α f s P Z i j + biF α f s P Z j i) else 0) := by
    intro i j; split_ifs <;> ring
  have hsum : ∑ i : Fin N, ∑ j : Fin N, (if i < j then (biPL α f s P (Z i) (Z j) +
        biPL α f s P (Z j) (Z i)) + (biF α f s P Z i j + biF α f s P Z j i) else 0)
      = (∑ i : Fin N, ∑ j : Fin N, if i ≠ j then biPL α f s P (Z i) (Z j) else 0)
        + ∑ i : Fin N, ∑ j : Fin N, if i ≠ j then biF α f s P Z i j else 0 := by
    simp only [hsplit, Finset.sum_add_distrib]
    rw [bi_sum_pair (fun i j => biPL α f s P (Z i) (Z j)),
      bi_sum_pair (fun i j => biF α f s P Z i j)]
  have hmain := hA
  rw [hsum] at hmain
  linear_combination (N : ℝ)⁻¹ * hmain

/-- The exact residual of `eq:backward`, a verbatim copy of `RieszChaos.backwardError` from
`Estimates/Backward.lean` (which must not be imported here). -/
noncomputable def biBackwardError {α T : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} {R : ℝ} (D : RegularisedBackwardData α T f χ R)
    {N : ℕ} (S : ℝ → Config N → Config N) (s t : ℝ) (Z : Config N) : ℝ :=
  particleTransportDerivative T S
      (fun r Z => pairKernelAverage (backwardPhysicalKernel D r t) Z) s Z +
    pairKernelAverage (bKernel (regularisedLinearisedKernel α χ R f) s) Z +
    kernelPairing (vlasovMeasure f 0) (D.Pkernel s t)
      (pulledBackKernel α f D.base.Φ s) -
    pairKernelAverage (backwardQuadraticKernel D s t) Z

/-- **The residual identity (`bi_identity`).** For a collision-free configuration, the exact
residual `backwardError` equals the static error `beErr` of the physical kernel
`backwardPhysicalKernel D s t`. -/
theorem bi_identity {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {R : ℝ}
    (hα : IsRieszExponent α) (hbase : BaseProfile α T f)
    (hχ : SmoothCutoff χ) (hR : 0 < R) (D : RegularisedBackwardData α T f χ R)
    {N : ℕ} {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow α S)
    {s t : ℝ} (hs : s ∈ profileTimeInterval T) (ht : t ∈ profileTimeInterval T)
    {Z : Config N} (hZ : IsCollisionFree Z) :
    biBackwardError D S s t Z = beErr α f s (backwardPhysicalKernel D s t) N Z := by
  set P := backwardPhysicalKernel D s t with hPdef
  unfold biBackwardError
  rw [bi_timeDeriv hα hbase hχ hR D hS hs ht hZ, bi_pairing hbase hα D hs ht]
  have hL := bi_pair_sum hα hbase hχ hR D hs ht Z
  have hF : (N : ℝ)⁻¹ * (∑ i : Fin N, ∑ j : Fin N, if i ≠ j then biF α f s P Z i j else 0) =
      (N : ℝ)⁻¹ * (∑ i : Fin N, ∑ j : Fin N, if i ≠ j then
        ((N : ℝ)⁻¹ * ∑ k : Fin N, (if k ≠ i then
          inner ℝ (beG P (Z i) (Z j)) (rieszKernel α ((Z i).1 - (Z k).1)) else 0)
          - inner ℝ (beG P (Z i) (Z j)) (rieszField α f s (Z i).1)) else 0) := by
    simp only [bi_F_eq]
  have hAlg := bi_alg (N := N)
    (fun i j k => inner ℝ (beG P (Z i) (Z j)) (rieszKernel α ((Z i).1 - (Z k).1)))
    (fun i j => inner ℝ (beG P (Z i) (Z j)) (rieszField α f s (Z i).1))
  beta_reduce at hAlg
  have hE : beErr α f s P N Z =
      ((N : ℝ) ^ 2)⁻¹ * ((∑ i : Fin N, ∑ j : Fin N, if i ≠ j then
          inner ℝ (beG P (Z i) (Z j)) (rieszKernel α ((Z i).1 - (Z j).1))
            - 2 * inner ℝ (beG P (Z i) (Z j)) (rieszField α f s (Z i).1) else 0)
        + ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, (if i ≠ j ∧ i ≠ k ∧ j ≠ k then
          inner ℝ (beG P (Z i) (Z j)) (rieszKernel α ((Z i).1 - (Z k).1))
            - inner ℝ (beG P (Z i) (Z j)) (rieszField α f s (Z i).1) else 0))
      + ∫ p : Phase × Phase, P p.1 p.2 * linearisedKernel α f s p.1 p.2
          ∂((vlasovMeasure f s).prod (vlasovMeasure f s))
      + (N : ℝ)⁻¹ * ∑ j : Fin N, ∑ k : Fin N, (if j ≠ k then
          biPL α f s P (Z j) (Z k) else 0) := by
    unfold beErr biPL
    simp only [inner_sub_right, real_inner_smul_right]
  linear_combination hL + hF + hAlg - hE

end RieszChaos.Proofs
