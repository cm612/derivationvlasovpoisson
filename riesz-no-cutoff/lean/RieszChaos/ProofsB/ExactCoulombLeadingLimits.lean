module

public import RieszChaos.Soft.ExactCoulombDefs
public import RieszChaos.Soft.GaussianDefs

/-!
# Leading terms for the exact-Coulomb remainder (`exactCoulomb_leading_limits`)

This module records the addition requested by the 2026-12-24 13:50 B19 review:

> L3367–3369, "the sum of the first two terms satisfies both process limits
> of Theorem 19 on the unstopped interval" is a claim of the text: state it
> as a node (`exactCoulomb_leading_limits`), with the same
> `SoftGaussianLimit`.

Conventions kept distinct (TeX 3354–3369):

* the **exact Coulomb** flow `D.S` (`IsRieszParticleFlow 2`), the exact Vlasov
  characteristics `D.Φ` (`IsSoftVlasovFrameOn T0 f`), the exact limiting
  profile `f` and the product reference law `G_s = productLaw f s N` are the
  exact-Coulomb objects;
* a superscript `d` is used only for the operators built from the
  regularised kernel `K^d = regularisedKernel 2 χ d_N` with `d_N = N^{-σ}`,
  using this same exact profile `f` and the same exact characteristics
  `D.Φ`: `D.ops.Td`, `D.ops.Ud`, `D.ops.Pkernel`.  In particular
  `A_t^d = A_t_R (D.ops.Ud N) t = -P^d_{0,t}` and
  `B_N(A_t^d)(Z(0)) + m(A_t^d)` is `exactCoulombLeadingTerm D N t Z` below,
  evaluated at the initial configuration `Z = Z(0)`.

The statement `exactCoulomb_leading_limits` is an OPEN analytic node
(`sorry`): it asserts that the unstopped leading sum has the two process
limits of Theorem 19, jointly, with the same `SoftGaussianLimit
(softBeta f) (softKappa f) T M` and independent Brownian motions.  It is
**not** the full stopped identity of `exactCoulomb_identity`, and it does
not assert smallness of the first or second integral.  All definitions and
support lemmas are proved with the standard axioms.
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology NNReal ENNReal

open RieszChaos

namespace RieszChaos.ProofsB

/-! ## The leading sum `B_N(A_t^d)(Z(0)) + m(A_t^d)` -/

/-- The first two terms of `exactCoulombRHS`: the pair statistic of
`A_t^d = -P^d_{0,t}` evaluated at the initial configuration `Z`, plus the
spectral log mass `m(A_t^d)`.  Here `Pkernel N 0 t` is the exact-Coulomb
operator kernel of `P^d_{0,t} = I - (U^d_{t,0})^* U^d_{t,0}` built from the
regularised kernel `K^d` and the exact profile `f` and exact frame `Φ`. -/
noncomputable def exactCoulombLeadingTerm
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) (N : ℕ) (t : ℝ) (Z : Config N) : ℝ :=
  pairKernelAverage (fun z z' : Phase => - D.ops.Pkernel N 0 t z z') Z +
    RieszChaos.m (A_t_R (D.ops.Ud N) t)

/-- `B_N(A_t^d)(Z)` written separately. -/
noncomputable def exactCoulombLeadingBN
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) (N : ℕ) (t : ℝ) (Z : Config N) : ℝ :=
  pairKernelAverage (fun z z' : Phase => - D.ops.Pkernel N 0 t z z') Z

/-- `m(A_t^d)` written separately. -/
noncomputable def exactCoulombLeadingMass
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) (N : ℕ) (t : ℝ) : ℝ :=
  RieszChaos.m (A_t_R (D.ops.Ud N) t)

@[simp] lemma exactCoulombLeadingTerm_eq_add
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) (N : ℕ) (t : ℝ) (Z : Config N) :
    exactCoulombLeadingTerm D N t Z =
      exactCoulombLeadingBN D N t Z + exactCoulombLeadingMass D N t := rfl

/-- The exact-Coulomb right-hand side is the leading sum plus the first
integral minus the second integral. -/
lemma exactCoulombRHS_eq_leadingTerm
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) (N : ℕ) (t : ℝ) (Z : Config N) :
    exactCoulombRHS D N t Z =
      exactCoulombLeadingTerm D N t Z +
        exactCoulombFirstIntegral D N t -
        exactCoulombSecondIntegral D t Z := by
  unfold exactCoulombRHS exactCoulombLeadingTerm
  ring

/-- For `N ≤ 1` the pair statistic vanishes (`pairKernelAverage_of_le_one`),
so the leading sum reduces to `m(A_t^d)`. -/
lemma exactCoulombLeadingTerm_of_le_one
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : N ≤ 1)
    (t : ℝ) (Z : Config N) :
    exactCoulombLeadingTerm D N t Z = exactCoulombLeadingMass D N t := by
  unfold exactCoulombLeadingTerm exactCoulombLeadingMass
  rw [pairKernelAverage_of_le_one hN]
  ring

/-- At `t = 0` the exact-Coulomb superscript-`d` operator `A_0^d` vanishes,
because `U^d_{0,0} = 1` and `A_t^d = -P^d_{0,t} = U_{t,0}^{d,*}
U^d_{t,0} - 1`. -/
lemma exactCoulomb_A_t_R_zero
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) (N : ℕ) :
    A_t_R (D.ops.Ud N) 0 = 0 := by
  have h0 : (0 : ℝ) ∈ softTimeInterval T0 := ⟨le_rfl, D.base.hT0.le⟩
  have hUid : D.ops.Ud N 0 0 = 1 := (D.ops.Ud_prop N).identity 0 h0
  unfold A_t_R P_R
  rw [hUid]
  ext z
  simp

/-- Consequently the mass part of the leading term vanishes at `t = 0`. -/
@[simp] lemma exactCoulombLeadingMass_zero
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) (N : ℕ) :
    exactCoulombLeadingMass D N 0 = 0 := by
  unfold exactCoulombLeadingMass
  rw [exactCoulomb_A_t_R_zero D N, m_zero]

/-! ## The scaled and initial-layer scalar processes -/

/-- The first exact-Coulomb leading scalar: the analogue of
`(Λ_{N,t} - ℓ_N β(t))/√ℓ_N` with `Λ` replaced by the leading sum
`B_N(A_t^d)(Z(0)) + m(A_t^d)`.  Here `β = softBeta f` is the Landau
coefficient of the exact limiting profile `f`. -/
noncomputable def exactCoulombLeadingScaledAt
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) (N : ℕ) (t : ℝ) (Z : Config N) : ℝ :=
  (exactCoulombLeadingTerm D N t Z - softLogScale σ N * softBeta f t) /
    Real.sqrt (softLogScale σ N)

/-- The second exact-Coulomb leading scalar: the analogue of
`Λ_{N,u/ℓ_N}` on the initial layer, with `Λ` replaced by the leading sum
at time `u / ℓ_N`. -/
noncomputable def exactCoulombLeadingInitialLayerAt
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) (N : ℕ) (u : ℝ) (Z : Config N) : ℝ :=
  exactCoulombLeadingTerm D N (u / softLogScale σ N) Z

/-! ## Total path-valued processes in `C([0,T],ℝ)` and `C([0,M],ℝ)` -/

/-- The first leading process as a genuine continuous path on `[0,T]`, with
the zero continuous map as total fallback when the explicit formula is not
continuous.  The continuity of the explicit function implies equality with
the explicit map (`exactCoulombLeadingFirstPath_eq_of_continuous`). -/
noncomputable def exactCoulombLeadingFirstPath
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {T : ℝ} {N : ℕ} (Z : Config N) :
    C(softTimeInterval T, ℝ) := by
  classical
  exact if h : Continuous (fun t : softTimeInterval T =>
      exactCoulombLeadingScaledAt D N t.1 Z) then
    ⟨fun t => exactCoulombLeadingScaledAt D N t.1 Z, h⟩
  else 0

/-- The second leading process as a genuine continuous path on `[0,M]`.
The formula evaluates the operator data at the times `u / ℓ_N ≤ M / ℓ_N`; the
data are meaningful only on `[0,T0]`.  As in `softSecondPathWithin`, the zero
path is therefore used when `0 < ℓ_N` and `M / ℓ_N ≤ T0` do not both hold.
This condition depends on `N` only and holds for all large `N`, so the limit is
not affected.  Without it the path would not be measurable in `Z` for the
finitely many small `N`, since the kernels are arbitrary outside `[0,T0]`. -/
noncomputable def exactCoulombLeadingSecondPath
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {M : ℝ} {N : ℕ} (Z : Config N) :
    C(softTimeInterval M, ℝ) := by
  classical
  exact if h : (0 < softLogScale σ N ∧ M / softLogScale σ N ≤ T0) ∧
      Continuous (fun u : softTimeInterval M =>
        exactCoulombLeadingInitialLayerAt D N u.1 Z) then
    ⟨fun u => exactCoulombLeadingInitialLayerAt D N u.1 Z, h.2⟩
  else 0

/-- The joint pair of the two leading processes in
`C([0,T],ℝ) × C([0,M],ℝ)`. -/
noncomputable def exactCoulombLeadingJointPath
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {T M : ℝ} {N : ℕ} (Z : Config N) :
    C(softTimeInterval T, ℝ) × C(softTimeInterval M, ℝ) :=
  (exactCoulombLeadingFirstPath D (T := T) (N := N) Z,
    exactCoulombLeadingSecondPath D (M := M) (N := N) Z)

lemma exactCoulombLeadingFirstPath_eq_of_continuous
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {T : ℝ} {N : ℕ} {Z : Config N}
    (hcont : Continuous (fun t : softTimeInterval T =>
      exactCoulombLeadingScaledAt D N t.1 Z)) :
    exactCoulombLeadingFirstPath D (T := T) (N := N) Z =
      ⟨fun t : softTimeInterval T =>
        exactCoulombLeadingScaledAt D N t.1 Z, hcont⟩ := by
  classical
  unfold exactCoulombLeadingFirstPath
  rw [dite_eq_left hcont]

lemma exactCoulombLeadingSecondPath_eq_of_continuous
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {M : ℝ} {N : ℕ} {Z : Config N}
    (hgood : 0 < softLogScale σ N ∧ M / softLogScale σ N ≤ T0)
    (hcont : Continuous (fun u : softTimeInterval M =>
      exactCoulombLeadingInitialLayerAt D N u.1 Z)) :
    exactCoulombLeadingSecondPath D (M := M) (N := N) Z =
      ⟨fun u : softTimeInterval M =>
        exactCoulombLeadingInitialLayerAt D N u.1 Z, hcont⟩ := by
  classical
  unfold exactCoulombLeadingSecondPath
  rw [dite_eq_left ⟨hgood, hcont⟩]

/-- Outside the regime `0 < ℓ_N`, `M / ℓ_N ≤ T0` the second path is zero. -/
lemma exactCoulombLeadingSecondPath_eq_zero_of_not_good
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {M : ℝ} {N : ℕ}
    (hgood : ¬ (0 < softLogScale σ N ∧ M / softLogScale σ N ≤ T0)) (Z : Config N) :
    exactCoulombLeadingSecondPath D (M := M) (N := N) Z = 0 := by
  classical
  unfold exactCoulombLeadingSecondPath
  rw [dite_eq_right fun h => hgood h.1]

lemma exactCoulombLeadingFirstPath_eq_zero_of_not_continuous
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {T : ℝ} {N : ℕ} {Z : Config N}
    (hcont : ¬ Continuous (fun t : softTimeInterval T =>
      exactCoulombLeadingScaledAt D N t.1 Z)) :
    exactCoulombLeadingFirstPath D (T := T) (N := N) Z = 0 := by
  classical
  unfold exactCoulombLeadingFirstPath
  rw [dite_eq_right hcont]

lemma exactCoulombLeadingSecondPath_eq_zero_of_not_continuous
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {M : ℝ} {N : ℕ} {Z : Config N}
    (hcont : ¬ Continuous (fun u : softTimeInterval M =>
      exactCoulombLeadingInitialLayerAt D N u.1 Z)) :
    exactCoulombLeadingSecondPath D (M := M) (N := N) Z = 0 := by
  classical
  unfold exactCoulombLeadingSecondPath
  rw [dite_eq_right fun h => hcont h.2]

@[simp] lemma exactCoulombLeadingJointPath_fst
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {T M : ℝ} {N : ℕ} (Z : Config N) :
    (exactCoulombLeadingJointPath D (T := T) (M := M) (N := N) Z).1 =
      exactCoulombLeadingFirstPath D (T := T) (N := N) Z := rfl

@[simp] lemma exactCoulombLeadingJointPath_snd
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {T M : ℝ} {N : ℕ} (Z : Config N) :
    (exactCoulombLeadingJointPath D (T := T) (M := M) (N := N) Z).2 =
      exactCoulombLeadingSecondPath D (M := M) (N := N) Z := rfl

/-! ## Support lemmas for the path-valued definitions -/

/-- The unstopped initial law of the exact-Coulomb subsection is
`G_0 = productLaw f 0 N` (the exact profile `f`, not a regularised `fd N`),
and it is a probability measure for every `N`.  This uses the probability
of the initial product law already proved in `Soft/Setup.lean`, so it is
insensitive to how the positivity field is re-parametrised. -/
lemma exactCoulombSetup_productLaw_zero_isProbability
    {σ T0 : ℝ} {χ : ℝ → ℝ} {B : SoftBounds}
    {f : ℝ → Phase → ℝ} {fd : ℕ → ℝ → Phase → ℝ}
    (h : SoftSetup σ T0 χ B f fd) (N : ℕ) :
    IsProbabilityMeasure (productLaw f 0 N) := by
  have h' : IsProbabilityMeasure (initialProductLaw (f 0) N) :=
    softInitialProductLaw_isProbability h N
  simpa [productLaw, initialProductLaw] using h'

/-- For each fixed initial configuration `Z`, the pair average part
`t ↦ B_N(A_t^d)(Z)` of the leading term is continuous on `[0,T]` whenever
`T ≤ T0`, by joint continuity of the kernel representative `Pkernel`. -/
lemma continuousOn_exactCoulombLeadingBN
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) (N : ℕ) {T : ℝ} (hT : T ≤ T0)
    (Z : Config N) :
    ContinuousOn (fun t : ℝ => exactCoulombLeadingBN D N t Z)
      (softTimeInterval T) := by
  have h0 : (0 : ℝ) ∈ softTimeInterval T0 := ⟨le_rfl, D.base.hT0.le⟩
  have hpair : ∀ i j : Fin N, ContinuousOn
      (fun t : ℝ => D.ops.Pkernel N 0 t (Z i) (Z j))
      (softTimeInterval T) := by
    intro i j
    have hmap : ContinuousOn
        (fun t : ℝ => (((0, t) : ℝ × ℝ), ((Z i, Z j) : Phase × Phase)))
        (softTimeInterval T) := by
      refine ContinuousOn.prodMk ?_ continuousOn_const
      exact continuousOn_const.prodMk continuousOn_id
    refine (D.ops.Pkernel_joint_continuous N).comp hmap ?_
    intro t ht
    refine ⟨⟨h0, ?_⟩, Set.mem_univ _⟩
    exact ⟨ht.1, ht.2.trans hT⟩
  unfold exactCoulombLeadingBN pairKernelAverage
  have hsum : ContinuousOn
      (fun t : ℝ => ∑ i : Fin N, ∑ j : Fin N,
        if i < j then (- D.ops.Pkernel N 0 t (Z i) (Z j)) else 0)
      (softTimeInterval T) := by
    refine continuousOn_finsetSum _ (fun i _ => ?_)
    refine continuousOn_finsetSum _ (fun j _ => ?_)
    split_ifs with hij
    · exact (hpair i j).neg
    · exact continuousOn_const
  have hscalar : ContinuousOn
      (fun t : ℝ => (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
        if i < j then (- D.ops.Pkernel N 0 t (Z i) (Z j)) else 0)
      (softTimeInterval T) :=
    continuousOn_const.mul hsum
  change ContinuousOn (fun t : ℝ => (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
        if i < j then (- D.ops.Pkernel N 0 t (Z i) (Z j)) else 0)
      (softTimeInterval T)
  exact hscalar

/-- The continuity of the explicit first leading scalar process is
independent of the initial configuration `Z`: the difference of two such
processes is the pair-average difference divided by the constant `√ℓ_N`,
which is continuous on the subtype `[0,T]` when `T ≤ T0`. -/
lemma continuous_exactCoulombLeadingScaled_sub
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) (N : ℕ) {T : ℝ} (hT : T ≤ T0)
    (Z Z' : Config N) :
    Continuous (fun t : softTimeInterval T =>
      exactCoulombLeadingScaledAt D N t.1 Z -
        exactCoulombLeadingScaledAt D N t.1 Z') := by
  have hBN : ContinuousOn
      (fun t : ℝ => exactCoulombLeadingBN D N t Z -
        exactCoulombLeadingBN D N t Z') (softTimeInterval T) :=
    (continuousOn_exactCoulombLeadingBN D N hT Z).sub
      (continuousOn_exactCoulombLeadingBN D N hT Z')
  have hfun : (fun t : softTimeInterval T =>
      exactCoulombLeadingScaledAt D N t.1 Z -
        exactCoulombLeadingScaledAt D N t.1 Z') =
      (fun t : softTimeInterval T =>
        (exactCoulombLeadingBN D N t.1 Z -
          exactCoulombLeadingBN D N t.1 Z') /
            Real.sqrt (softLogScale σ N)) := by
    funext t
    unfold exactCoulombLeadingScaledAt exactCoulombLeadingTerm exactCoulombLeadingBN
    ring
  rw [hfun]
  exact (continuousOn_iff_continuous_domRestrict.mp hBN).div_const _

/-- On the eventually-valid regime `0 < ℓ_N` and `M / ℓ_N ≤ T0`, the
continuity of the explicit initial-layer leading scalar process is also
independent of `Z`. -/
lemma continuous_exactCoulombLeadingInitialLayer_sub
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) (N : ℕ) {M : ℝ}
    (Z Z' : Config N) (hℓpos : 0 < softLogScale σ N)
    (hMle : M / softLogScale σ N ≤ T0) :
    Continuous (fun u : softTimeInterval M =>
      exactCoulombLeadingInitialLayerAt D N u.1 Z -
        exactCoulombLeadingInitialLayerAt D N u.1 Z') := by
  have hBN : ContinuousOn
      (fun t : ℝ => exactCoulombLeadingBN D N t Z -
        exactCoulombLeadingBN D N t Z') (softTimeInterval T0) :=
    (continuousOn_exactCoulombLeadingBN D N le_rfl Z).sub
      (continuousOn_exactCoulombLeadingBN D N le_rfl Z')
  have hcomp : ContinuousOn
      (fun u : ℝ => exactCoulombLeadingBN D N (u / softLogScale σ N) Z -
        exactCoulombLeadingBN D N (u / softLogScale σ N) Z')
      (softTimeInterval M) := by
    refine hBN.comp ?_ ?_
    · exact continuousOn_id.div_const _
    · intro u hu
      refine ⟨div_nonneg hu.1 hℓpos.le, ?_⟩
      calc u / softLogScale σ N ≤ M / softLogScale σ N :=
            div_le_div_of_nonneg_right hu.2 hℓpos.le
        _ ≤ T0 := hMle
  have hfun : (fun u : softTimeInterval M =>
      exactCoulombLeadingInitialLayerAt D N u.1 Z -
        exactCoulombLeadingInitialLayerAt D N u.1 Z') =
      (fun u : softTimeInterval M =>
        exactCoulombLeadingBN D N (u.1 / softLogScale σ N) Z -
          exactCoulombLeadingBN D N (u.1 / softLogScale σ N) Z') := by
    funext u
    unfold exactCoulombLeadingInitialLayerAt exactCoulombLeadingTerm exactCoulombLeadingBN
    ring
  rw [hfun]
  exact continuousOn_iff_continuous_domRestrict.mp hcomp

/-- The first leading path's continuity predicate is independent of the
initial configuration `Z` (for `T ≤ T0`), so its fallback branch is taken
for either all `Z` or none. -/
lemma exactCoulombLeadingScaled_continuous_iff
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) (N : ℕ) {T : ℝ} (hT : T ≤ T0)
    (Z Z' : Config N) :
    Continuous (fun t : softTimeInterval T =>
        exactCoulombLeadingScaledAt D N t.1 Z) ↔
      Continuous (fun t : softTimeInterval T =>
        exactCoulombLeadingScaledAt D N t.1 Z') := by
  constructor
  · intro hZ
    have hsub := continuous_exactCoulombLeadingScaled_sub D N hT Z Z'
    have hfun : (fun t : softTimeInterval T =>
        exactCoulombLeadingScaledAt D N t.1 Z') =
        (fun t : softTimeInterval T =>
          exactCoulombLeadingScaledAt D N t.1 Z -
            (exactCoulombLeadingScaledAt D N t.1 Z -
              exactCoulombLeadingScaledAt D N t.1 Z')) := by
      funext t
      ring
    rw [hfun]
    exact hZ.sub hsub
  · intro hZ'
    have hsub := continuous_exactCoulombLeadingScaled_sub D N hT Z Z'
    have hfun : (fun t : softTimeInterval T =>
        exactCoulombLeadingScaledAt D N t.1 Z) =
        (fun t : softTimeInterval T =>
          exactCoulombLeadingScaledAt D N t.1 Z' +
            (exactCoulombLeadingScaledAt D N t.1 Z -
              exactCoulombLeadingScaledAt D N t.1 Z')) := by
      funext t
      ring
    rw [hfun]
    exact hZ'.add hsub

/-- The second leading path's continuity predicate is independent of `Z`
on the eventually-valid regime `0 < ℓ_N`, `M / ℓ_N ≤ T0`. -/
lemma exactCoulombLeadingInitialLayer_continuous_iff
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) (N : ℕ) {M : ℝ}
    (Z Z' : Config N) (hℓpos : 0 < softLogScale σ N)
    (hMle : M / softLogScale σ N ≤ T0) :
    Continuous (fun u : softTimeInterval M =>
        exactCoulombLeadingInitialLayerAt D N u.1 Z) ↔
      Continuous (fun u : softTimeInterval M =>
        exactCoulombLeadingInitialLayerAt D N u.1 Z') := by
  constructor
  · intro hZ
    have hsub := continuous_exactCoulombLeadingInitialLayer_sub D N Z Z' hℓpos hMle
    have hfun : (fun u : softTimeInterval M =>
        exactCoulombLeadingInitialLayerAt D N u.1 Z') =
        (fun u : softTimeInterval M =>
          exactCoulombLeadingInitialLayerAt D N u.1 Z -
            (exactCoulombLeadingInitialLayerAt D N u.1 Z -
              exactCoulombLeadingInitialLayerAt D N u.1 Z')) := by
      funext u
      ring
    rw [hfun]
    exact hZ.sub hsub
  · intro hZ'
    have hsub := continuous_exactCoulombLeadingInitialLayer_sub D N Z Z' hℓpos hMle
    have hfun : (fun u : softTimeInterval M =>
        exactCoulombLeadingInitialLayerAt D N u.1 Z) =
        (fun u : softTimeInterval M =>
          exactCoulombLeadingInitialLayerAt D N u.1 Z' +
            (exactCoulombLeadingInitialLayerAt D N u.1 Z -
              exactCoulombLeadingInitialLayerAt D N u.1 Z')) := by
      funext u
      ring
    rw [hfun]
    exact hZ'.add hsub

/-! ## The joint process-limit conclusion and the OPEN analytic node -/

/-- The leading-sum conclusion at fixed `T, M` and exact-Coulomb operator
data `D`: the joint pair of total path-valued processes
(the first on `[0,T]`, the second on `[0,M]`) converges in distribution,
under the exact initial product law `G_0 = productLaw f 0 N`, to the
Gaussian pair of `L`. -/
noncomputable def ExactCoulombLeadingLimitConclusion
    {σ T0 : ℝ} {χ : ℝ → ℝ} {B : SoftBounds}
    {f : ℝ → Phase → ℝ} {fd : ℕ → ℝ → Phase → ℝ}
    (h : SoftSetup σ T0 χ B f fd)
    (T M : ℝ) (D : ExactCoulombSetup σ T0 χ f)
    (L : SoftGaussianLimit (softBeta f) (softKappa f) T M) : Prop :=
  letI : MeasurableSpace L.Ω := L.mΩ
  haveI : IsProbabilityMeasure L.μ := L.prob
  letI : ∀ N : ℕ, IsProbabilityMeasure (productLaw f 0 N) :=
    fun N => exactCoulombSetup_productLaw_zero_isProbability h N
  TendstoInDistribution
    (fun (N : ℕ) (Z : Config N) =>
      exactCoulombLeadingJointPath D (T := T) (M := M) (N := N) Z)
    atTop
    (fun ω => softGaussianPair L ω)
    (fun N : ℕ => productLaw f 0 N)
    L.μ

/-- **OPEN analytic node (`exactCoulomb_leading_limits`, TeX 3367–3369).**
This is the claim of the text omitted from the earlier B19 package: on the
unstopped interval `[0,T]`, the sum of the first two terms
`B_N(A_t^d)(Z(0)) + m(A_t^d)` of the exact-Coulomb decomposition satisfies
both process limits of Theorem 19, jointly, with the same Gaussian models
`SoftGaussianLimit (softBeta f) (softKappa f) T M` (independent Brownian
motions), under the exact initial law `G_0 = productLaw f 0 N`.

The exact-Coulomb flow `D.S`, the exact characteristics `D.Φ` and the exact
profile `f` are kept distinct from the superscript-`d` operators: the
latter use the regularised kernel `K^d` with the same profile `f` and frame
`Φ`, and enter only through `D.ops.Pkernel` and `A_t_R (D.ops.Ud N)`.

The horizon `T ∈ (0,T0]` is chosen from `σ`, `T0`, `χ` and the explicit
profile bounds `B` alone (before `f`, `fd`, `M`, the exact-Coulomb data `D`
and the Gaussian model `L`), in the chief's order
`∀ σ T0 χ B, ∃ T, ∀ f fd, SoftSetup … B → …`, with `T` still preceding
`∀ M, ∀ D, ∀ L`.  This node is NOT the full stopped identity
(`exactCoulomb_identity`) and asserts nothing about the first or second
integral. -/
theorem exactCoulomb_leading_limits :
    ∀ (σ T0 : ℝ) (χ : ℝ → ℝ) (B : SoftBounds),
      0 < σ → σ < 1 / 6 → 0 < T0 → SmoothCutoff χ →
        ∃ T : ℝ, 0 < T ∧ T ≤ T0 ∧
          ∀ (f : ℝ → Phase → ℝ) (fd : ℕ → ℝ → Phase → ℝ)
            (h : SoftSetup σ T0 χ B f fd),
            ∀ (M : ℝ), 0 < M →
            ∀ (D : ExactCoulombSetup σ T0 χ f),
            ∀ (L : SoftGaussianLimit (softBeta f) (softKappa f) T M),
              ExactCoulombLeadingLimitConclusion h T M D L := by
  sorry

end RieszChaos.ProofsB


