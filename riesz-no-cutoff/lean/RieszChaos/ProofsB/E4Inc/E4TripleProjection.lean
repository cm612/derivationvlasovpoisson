module

public import RieszChaos.ProofsB.E4Inc.E4IncPhysicalKernelFacts
public import RieszChaos.ProofsB.E4Inc.E4IncPhysicalTriple
public import RieszChaos.ProofsB.E4Inc.E4IncTripleKernel
public import RieszChaos.ProofsB.E4Inc.E4IncSoftIBP

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology Finset
open scoped ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.E4Inc

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}

set_option maxHeartbeats 790000 in
/-- **Triple pair-projection identity.**  The pair projection of the physical
triple kernel with the centred regularised force kernel is minus the kernel
composition of the increment kernel with the regularised linearised kernel. -/
theorem physIncrement_triplePairProj_eq_neg_kernelComposition
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N)
    [IsProbabilityMeasure (vlasovMeasure f 0)]
    {s t t' a : ℝ} (hs : s ∈ softTimeInterval T0)
    (ht : t ∈ softTimeInterval T0) (ht' : t' ∈ softTimeInterval T0)
    (ha : 0 < a) {Mg : ℝ}
    (hQg_bd : ∀ z z', ‖beG (physIncrementKernel D N s t t') z z'‖ ≤ Mg)
    (y z : Phase) :
    triplePairProj (vlasovMeasure f s)
        (beG (physIncrementKernel D N s t t'))
        (fun x y : Phase => regularisedForceKernel 2 χ a f s x y) y z =
      - kernelComposition (vlasovMeasure f s)
          (transposedKernel (physIncrementKernel D N s t t'))
          (regularisedLinearisedKernel 2 χ a f s) y z := by
  classical
  have hprobs : IsProbabilityMeasure (vlasovMeasure f s) := by
    have hmap := (D.frame.pushes_measure s hs).map_eq
    rw [← hmap]
    infer_instance
  let Q : Phase → Phase → ℝ := physIncrementKernel D N s t t'
  let L : Phase → Phase → Pos := fun x y : Phase =>
    regularisedForceKernel 2 χ a f s x y
  have hQcd : ContDiff ℝ 1 (fun p : Phase × Phase => Q p.1 p.2) :=
    physIncrementKernel_contDiff D hs ht ht'
  have hq : ContDiff ℝ 1 (fun w : Phase => Q w y) := by
    have hmap : ContDiff ℝ 1 (fun w : Phase => (w, y)) := by fun_prop
    simpa [Function.comp_def, Q] using hQcd.comp hmap
  obtain ⟨CP, hCP0, hCP⟩ := D.ops.Pkernel_bounded
  have hd0 : 0 < softCutoffScale σ N := softCutoffScale_pos (by omega)
  have hQb : ∀ z z', |Q z z'| ≤ 2 * (CP / softCutoffScale σ N) := by
    intro z z'
    have h1 := hCP N hN s hs t' ht' (D.Φ 0 s z) (D.Φ 0 s z')
    have h2 := hCP N hN s hs t ht (D.Φ 0 s z) (D.Φ 0 s z')
    have hsub : |Q z z'| =
        |D.ops.Pkernel N s t' (D.Φ 0 s z) (D.Φ 0 s z') -
          D.ops.Pkernel N s t (D.Φ 0 s z) (D.Φ 0 s z')| := rfl
    rw [hsub]
    calc |D.ops.Pkernel N s t' (D.Φ 0 s z) (D.Φ 0 s z') -
          D.ops.Pkernel N s t (D.Φ 0 s z) (D.Φ 0 s z')|
        ≤ |D.ops.Pkernel N s t' (D.Φ 0 s z) (D.Φ 0 s z')| +
            |D.ops.Pkernel N s t (D.Φ 0 s z) (D.Φ 0 s z')| := abs_sub _ _
      _ ≤ CP / softCutoffScale σ N + CP / softCutoffScale σ N := add_le_add h1 h2
      _ = 2 * (CP / softCutoffScale σ N) := by ring
  let C : ℝ := max (2 * (CP / softCutoffScale σ N)) Mg
  have hqb : ∀ w : Phase, |Q w y| ≤ C := by
    intro w
    exact (hQb w y).trans (le_max_left _ _)
  have hqg : ∀ w : Phase,
      ‖gradient (fun v : Pos => Q (w.1, v) y) w.2‖ ≤ C := by
    intro w
    exact (hQg_bd w y).trans (le_max_right _ _)
  let aPos : Pos → Pos := fun p : Pos =>
    regularisedForceKernel 2 χ a f s ((p, (0 : Pos)) : Phase) z
  have haPos : ∀ w : Phase, aPos w.1 = L w z := by
    intro w
    rfl
  have hLm : Measurable (Function.uncurry
      (fun x y : Phase => regularisedForceKernel 2 χ a f s x y)) :=
    regularisedForceKernel_measurable D hs ha
  have hmap0 : Measurable (fun p : Pos => (((p, (0 : Pos)) : Phase), z)) := by
    have h1 : Measurable (fun p : Pos => ((p, (0 : Pos)) : Phase)) :=
      measurable_id.prodMk measurable_const
    exact h1.prodMk measurable_const
  have haMeas : Measurable aPos := by
    have hcomp : Measurable
        ((Function.uncurry (fun x y : Phase => regularisedForceKernel 2 χ a f s x y)) ∘
          (fun p : Pos => (((p, (0 : Pos)) : Phase), z))) := hLm.comp hmap0
    simpa [aPos, Function.comp_def] using hcomp
  have hmapL : Measurable (fun w : Phase => (w, z)) := by
    exact measurable_id.prodMk measurable_const
  have hLslice : Measurable (fun w : Phase => L w z) := by
    have hcomp : Measurable
        ((Function.uncurry (fun x y : Phase => regularisedForceKernel 2 χ a f s x y)) ∘
          (fun w : Phase => (w, z))) := hLm.comp hmapL
    simpa [L, Function.comp_def] using hcomp
  have haI : Integrable (fun w : Phase => ‖aPos w.1‖) (vlasovMeasure f s) := by
    have hfun : (fun w : Phase => ‖aPos w.1‖) = fun w : Phase => ‖L w z‖ := by
      funext w
      rw [haPos w]
    rw [hfun]
    refine Integrable.of_bound hLslice.norm.aestronglyMeasurable
      (2 * a ^ (-2 : ℝ)) ?_
    filter_upwards with w
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact regularisedForceKernel_norm_le D hs ha w z
  have hibp := soft_be_ibp (T0 := T0) (f := f) D.base.limiting hs hq hqb hqg haMeas haI
  have hLarg : (fun w : Phase => aPos w.1) = fun w : Phase => L w z := by
    funext w
    exact haPos w
  simp_rw [haPos] at hibp
  have hleft : (∫ x : Phase, inner ℝ (beG Q x y) (L x z)
        ∂(vlasovMeasure f s)) =
      ∫ w : Phase, inner ℝ (gradient (fun v : Pos => Q (w.1, v) y) w.2) (L w z)
        ∂(vlasovMeasure f s) := rfl
  have hright : (∫ w : Phase, Q w y * inner ℝ (velocityScore f s w) (L w z)
        ∂(vlasovMeasure f s)) =
      kernelComposition (vlasovMeasure f s) (transposedKernel Q)
        (regularisedLinearisedKernel 2 χ a f s) y z := by
    unfold kernelComposition transposedKernel regularisedLinearisedKernel L
    rfl
  unfold triplePairProj inde_q tripleDotKernel
  change (∫ x : Phase, inner ℝ (beG Q x y) (L x z) ∂(vlasovMeasure f s)) =
    - kernelComposition (vlasovMeasure f s) (transposedKernel Q)
        (regularisedLinearisedKernel 2 χ a f s) y z
  rw [hleft, hibp, hright]

lemma pairKernelAverage_symmetrized_eq_indeT {N : ℕ}
    (P : Phase → Phase → ℝ) (Z : Config N) :
    pairKernelAverage (fun z z' => P z z' + P z' z) Z = indeT P N Z := by
  unfold pairKernelAverage indeT
  rw [sum_ne_eq_sum_lt_add_swap (fun i j => P (Z i) (Z j))]

/-- Exact decomposition of the normalized triple sum into its fully centred
residual and the `indeT` pair-projection term. -/
lemma tripleDotSum_eq_indeA_residual_add_indeT {N : ℕ} (hN : 2 ≤ N)
    (μ : Measure Phase) (g L : Phase → Phase → Pos) (W : Config N) :
    tripleDotSum g L N W =
      indeA (fun x y z =>
        tripleDotKernel g L x y z - inde_q μ (tripleDotKernel g L) y z) N W +
      ((N : ℝ)⁻¹ * ((N : ℝ) - 2)) *
        indeT (inde_q μ (tripleDotKernel g L)) N W := by
  classical
  let m₀ : Phase → Phase → Phase → ℝ := tripleDotKernel g L
  let q : Phase → Phase → ℝ := inde_q μ m₀
  let m : Phase → Phase → Phase → ℝ := fun x y z => m₀ x y z - q y z
  have hfac : ∀ x y z, m₀ x y z = m x y z + q y z := by
    intro x y z
    dsimp [m]
    ring
  have hsplit : indeA m₀ N W = indeA m N W + indeB q N W := by
    unfold indeA indeB
    have e : ∀ i j k : Fin N,
        (if i ≠ j ∧ j ≠ k ∧ i ≠ k then m₀ (W i) (W j) (W k) else 0) =
          (if i ≠ j ∧ j ≠ k ∧ i ≠ k then m (W i) (W j) (W k) else 0) +
            (if i ≠ j ∧ j ≠ k ∧ i ≠ k then q (W j) (W k) else 0) := by
      intro i j k
      rw [hfac]
      split_ifs <;> simp
    simp only [e, Finset.sum_add_distrib, mul_add]
  have hBT : indeB q N W = ((N : ℝ)⁻¹ * ((N : ℝ) - 2)) * indeT q N W := by
    have h := inde_sum_swap hN (fun j k => q (W j) (W k))
    unfold indeB indeT
    rw [show (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
        (if i ≠ j ∧ j ≠ k ∧ i ≠ k then q (W j) (W k) else 0)) =
        ((N : ℝ) - 2) * ∑ j : Fin N, ∑ k : Fin N,
          (if j ≠ k then q (W j) (W k) else 0) from h]
    ring
  change indeA m₀ N W = _
  rw [hsplit, hBT]

/-- The `indeT` pair-projection statistic of the physical triple kernel is
minus the symmetrized pair average of the kernel composition with the
regularised linearised kernel. -/
theorem physIncrement_indeT_triplePairProj_eq_neg_pairKernelAverage
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N)
    [IsProbabilityMeasure (vlasovMeasure f 0)]
    {s t t' a : ℝ} (hs : s ∈ softTimeInterval T0)
    (ht : t ∈ softTimeInterval T0) (ht' : t' ∈ softTimeInterval T0)
    (ha : 0 < a) {Mg : ℝ}
    (hQg_bd : ∀ z z', ‖beG (physIncrementKernel D N s t t') z z'‖ ≤ Mg)
    (W : Config N) :
    indeT (triplePairProj (vlasovMeasure f s)
        (beG (physIncrementKernel D N s t t'))
        (fun x y : Phase => regularisedForceKernel 2 χ a f s x y)) N W =
      - pairKernelAverage (fun y z : Phase =>
          kernelComposition (vlasovMeasure f s)
              (transposedKernel (physIncrementKernel D N s t t'))
              (regularisedLinearisedKernel 2 χ a f s) y z +
            kernelComposition (vlasovMeasure f s)
              (transposedKernel (physIncrementKernel D N s t t'))
              (regularisedLinearisedKernel 2 χ a f s) z y) W := by
  classical
  let P : Phase → Phase → ℝ := fun y z =>
    kernelComposition (vlasovMeasure f s)
      (transposedKernel (physIncrementKernel D N s t t'))
      (regularisedLinearisedKernel 2 χ a f s) y z
  have hq : ∀ y z : Phase,
      triplePairProj (vlasovMeasure f s)
        (beG (physIncrementKernel D N s t t'))
        (fun x y : Phase => regularisedForceKernel 2 χ a f s x y) y z =
        - P y z := by
    intro y z
    exact physIncrement_triplePairProj_eq_neg_kernelComposition D hN hs ht ht'
      ha hQg_bd y z
  have hlin : indeT (triplePairProj (vlasovMeasure f s)
        (beG (physIncrementKernel D N s t t'))
        (fun x y : Phase => regularisedForceKernel 2 χ a f s x y)) N W =
      - indeT P N W := by
    unfold indeT
    simp only [hq]
    rw [show (∑ j : Fin N, ∑ k : Fin N,
        (if j ≠ k then -P (W j) (W k) else 0)) =
        -∑ j : Fin N, ∑ k : Fin N,
          (if j ≠ k then P (W j) (W k) else 0) by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro k _
      by_cases hjk : j ≠ k <;> simp [hjk]]
    ring
  rw [hlin, ← pairKernelAverage_symmetrized_eq_indeT P W]

end RieszChaos.ProofsB.E4Inc
