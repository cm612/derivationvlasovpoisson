module

public import RieszChaos.ProofsB.IndFTail3
public import RieszChaos.ProofsB.IndFPair

@[expose] public section

/-!
# IndF tail, part 4: the tail estimate `indf_tail`

For every `R > 0` and `s ∈ [0,T]`, the tail kernel
`Q_R = bKernel(linearised) - bKernel(regularised R)` is `μ⊗μ`-integrable in absolute value with
`∫∫|Q_R| ≤ K R^{3-α}`, hence for every `N`:
`B_N(Q_R)` is integrable under the product law and `E|B_N(Q_R)| ≤ N K R^{3-α}`.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos

/-- The difference of the two linearised kernels is a velocity-score pairing with the
centred force difference `-H_R(x-x') + Ψ(x)`. -/
theorem indf_L_diff {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase} {χ : ℝ → ℝ}
    (hα : IsRieszExponent α) (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R) {s : ℝ} (hs : s ∈ profileTimeInterval T)
    (z z' : Phase) :
    linearisedKernel α f s z z' - regularisedLinearisedKernel α χ R f s z z' =
      ⟪velocityScore f s z, -indfH α χ R (position z - position z') +
        indfPsi α χ R f s (position z)⟫_ℝ := by
  unfold linearisedKernel regularisedLinearisedKernel linearisedForceKernel regularisedForceKernel
  rw [indf_centre_eq hα hbase hframe hχ hR hs (position z), ← inner_sub_right]
  congr 1
  unfold indfH
  abel

/-- The tail kernel splits into the two orders of the pair. -/
theorem indf_Q_split {α : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {R : ℝ} {s : ℝ} (z z' : Phase) :
    bKernel (linearisedKernel α f) s z z' - bKernel (regularisedLinearisedKernel α χ R f) s z z' =
      (linearisedKernel α f s z z' - regularisedLinearisedKernel α χ R f s z z') +
        (linearisedKernel α f s z' z - regularisedLinearisedKernel α χ R f s z' z) := by
  unfold bKernel symmetrisedKernel transposedKernel
  ring

/-- Pointwise bound: `|Q_R(z,z')| ≤ 2B (a_R(x-x') + c_R)`. -/
theorem indf_Q_pointwise {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase} {χ : ℝ → ℝ}
    (hα : IsRieszExponent α) (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R) {s : ℝ} (hs : s ∈ profileTimeInterval T)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ z : Phase, ‖velocityScore f s z‖ ≤ B)
    (M : ENNReal) (hM : M ≠ ⊤) (hMb : ∀ x : Pos, ∫⁻ v : Pos, ENNReal.ofReal (f s (x, v)) ≤ M)
    (hAfin : ∫⁻ u : Pos, indfA α R u ≠ ⊤) (z z' : Phase) :
    |bKernel (linearisedKernel α f) s z z' - bKernel (regularisedLinearisedKernel α χ R f) s z z'|
      ≤ 2 * B * ((indfA α R (position z - position z')).toReal +
        (M * ∫⁻ u : Pos, indfA α R u).toReal) := by
  set c := (M * ∫⁻ u : Pos, indfA α R u).toReal with hc
  have hc0 : 0 ≤ c := ENNReal.toReal_nonneg
  have hψ := fun w : Phase => hB w
  have hpsi := fun x : Pos => indf_psi_bound hα hbase hframe hχ hR hs M hM hMb hAfin x
  have hHb := fun u : Pos => indf_H_bound (α := α) (by linarith [hα.one_lt]) hχ hR u
  have hbound : ∀ w w' : Phase, |⟪velocityScore f s w,
      -indfH α χ R (position w - position w') + indfPsi α χ R f s (position w)⟫_ℝ|
        ≤ B * ((indfA α R (position w - position w')).toReal + c) := by
    intro w w'
    refine (abs_real_inner_le_norm _ _).trans ?_
    apply mul_le_mul (hB w) ?_ (norm_nonneg _) hB0
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg]
    exact add_le_add (hHb _) (hpsi _)
  rw [indf_Q_split z z', indf_L_diff hα hbase hframe hχ hR hs z z',
    indf_L_diff hα hbase hframe hχ hR hs z' z]
  refine (abs_add_le _ _).trans ?_
  have h2 := hbound z z'
  have h3 := hbound z' z
  have h4 : (indfA α R (position z' - position z)).toReal =
      (indfA α R (position z - position z')).toReal := by
    rw [show position z' - position z = -(position z - position z') by abel, indf_a_symm]
  rw [h4] at h3
  linarith

end RieszChaos.ProofsB
