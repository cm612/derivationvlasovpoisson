module

public import RieszChaos.Setting.Profile
public import RieszChaos.Infra.Schatten
public import Mathlib.Analysis.ODE.PicardLindelof
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The linearised Vlasov equation and its propagator

This module formalises the linearised Vlasov operator of `eq:linear`
(TeX 168–194), its pullback to the fixed initial Vlasov frame along the
two-time characteristics `Φ_{t,s}`, the adjoint/symmetrised kernel
`b_s = T_s + T_s^*`, the interval integral `J_t = ∫_0^t b_s ds`
(TeX 376–382), the regularised operator `T_s^R` with kernel
`K^R = K(1 - χ(|·|/R))` and its own centring field (TeX 389–393), and
the propagator interface on real `L²(μ)` together with
`U_t = U_{t,0}`, `A_t = U_t^* U_t - I`, `Σ_t = U_t U_t^*`,
`P^R_{s,t} = I - (U^R_{t,s})^* U^R_{t,s}` and `A_t^R = -P^R_{0,t}`
(TeX 172–194, 496–505).

Conventions recorded here:

* `vlasovMeasure f t` is the one-particle measure `f_t dz` of TeX
  176–180 (as a density with respect to Lebesgue measure); the fixed
  initial Vlasov frame of TeX 168–178 carries `vlasovMeasure f 0`.
  It is definitionally the same density measure as the
  `oneParticleMeasure (f t)` of the measures layer.
* `linearisedKernel α f t` is the physical kernel
  `T_t(z,z') = ψ_t(z) · (K(x - x') - E_t(x))` of TeX 172–175, using
  the actual Riesz field `rieszField α f t` and velocity score
  `velocityScore f t` of `RieszChaos.Setting.Profile` (TeX 88–92,
  106–114).
* `pulledBackKernel α f Φ t` is the kernel in the fixed initial frame:
  `T_t(Φ_{t,0} z, Φ_{t,0} z')` with respect to `f_0 dz`, where
  `Φ : ℝ → ℝ → Phase → Phase` is an explicit two-time characteristic
  family `Φ t s` with forward characteristic `Φ t 0` (TeX 168–180).
  A test `a` at time `t` stands for `a ∘ Φ_{0,t}` in physical variables
  (TeX 169–171).
* The regularised kernel of TeX 389–393 replaces `K` by
  `regularisedKernel α χ R` and also replaces the centring field `E_t`
  by the field `regularisedRieszField α χ R f t` built from `K^R`,
  while keeping `f_t` and the characteristic family `Φ` fixed.
* The paper works on `L²₀(f_in)` of zero-mean functions (TeX 134 and
  169). The propagator interface below is stated on all of
  `Lp ℝ 2 μ`; no separate operator on `L²₀` is defined and no constant
  extension is hidden in the definitions. When `μ = f_0 dz` the kernels
  are separately centred (open nodes below), so their integral
  operators vanish on constants; extending a propagator from `L²₀` to
  all of `Lp` is thus by the identity on constants. The predicates
  `KillsConstants` and `FixesConstants` and the lemmas
  `RepresentsIntegralOperator.killsConstants`, `A_t_killsConstants`,
  `Sigma_t_fixesConstants`, `P_R_killsConstants` and
  `A_t_R_killsConstants` record this constant action explicitly; under
  `eq:base`, `vlasovMeasure f 0` is a probability measure (hence
  constants lie in `Lp ℝ 2 (vlasovMeasure f 0)`).
* The operator-algebra definitions `U_t`, `A_t`, `Sigma_t`, `P_R`,
  `A_t_R`, `b_s` and `J_t` are stated for a general real Hilbert space
  `E` (with `[CompleteSpace E]` where the adjoint is used) and are
  intended to be instantiated at `E = Lp ℝ 2 μ`.
* The trace-log functional `m(A) = (1/2) tr(A - log(I + A))` of
  TeX 184–194 is not defined here; it belongs to the trace-log layer.

Open proof nodes (`sorry`): `exists_linearisedPropagatorData`,
`linearisedKernel_separatelyCentred`,
`regularisedLinearisedKernel_separatelyCentred`,
`pulledBackKernel_separatelyCentred`, `exists_vlasovFrame`,
`exists_pulledBackOperator`, `exists_regularisedPulledBackOperator`,
`exists_isLinearisedPropagator`, and `representsIntegralOperator_adjoint`.
Each is marked as an open proof node in its docstring; all definitions
and interface lemmas are complete and use only standard axioms.
-/

@[expose] public section

open MeasureTheory
open scoped InnerProduct InnerProductSpace NNReal ENNReal

namespace RieszChaos

/-! ## The fixed-frame measure and the Vlasov characteristics (TeX 88–92, 168–178) -/

/-- The one-particle density measure `f_t dz` on phase space, with density
`f_t` with respect to Lebesgue measure (TeX 85–93 and 176–180). This is the
total `Measure.withDensity` construction, matching the convention of the
measures layer (`oneParticleMeasure (f t)`). -/
noncomputable def vlasovMeasure (f : ℝ → Phase → ℝ) (t : ℝ) : Measure Phase :=
  volume.withDensity (fun z : Phase => ENNReal.ofReal (f t z))

/-- Every density measure `vlasovMeasure f t` is σ-finite (bookkeeping for
`Lp ℝ 2 (vlasovMeasure f t)`; TeX 176–180). -/
instance sigmaFinite_vlasovMeasure (f : ℝ → Phase → ℝ) (t : ℝ) :
    SigmaFinite (vlasovMeasure f t) := by
  unfold vlasovMeasure
  infer_instance

/-- The fixed initial-frame measure `f_0 dz = f_in dz` of TeX 168–178
(compare TeX 85–93). -/
noncomputable def initialVlasovMeasure (f : ℝ → Phase → ℝ) : Measure Phase :=
  vlasovMeasure f 0

/-- The initial measure `initialVlasovMeasure f` is σ-finite
(TeX 168–178). -/
instance sigmaFinite_initialVlasovMeasure (f : ℝ → Phase → ℝ) :
    SigmaFinite (initialVlasovMeasure f) := by
  unfold initialVlasovMeasure
  infer_instance

/-- The characteristic vector field `(v, E_t(x))` of the Vlasov equation
`eq:vlasov` (TeX 88–92), using the Riesz field `E_t = K * ρ_t` of
`RieszChaos.Profile`. -/
noncomputable def vlasovField (α : ℝ) (f : ℝ → Phase → ℝ) (t : ℝ) (z : Phase) : Phase :=
  (velocity z, rieszField α f t (position z))

/-- `Φ : ℝ → ℝ → Phase → Phase` is a two-time characteristic family
`Φ_{t,s}` of the Riesz Vlasov equation on the interval `[0,T+1]`
(TeX 168–171): `Φ t s z` is the position at time `t` of the
characteristic which is at `z` at time `s`. -/
structure IsVlasovCharacteristicFamily (α T : ℝ) (f : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) : Prop where
  /-- `Φ_{s,s} = id` for `s ∈ [0,T+1]` (TeX 168–171). -/
  identity : ∀ s ∈ profileTimeInterval T, ∀ z : Phase, Φ s s z = z
  /-- Two-parameter composition `Φ_{t,s} ∘ Φ_{s,r} = Φ_{t,r}` on
  `[0,T+1]` (TeX 168–171). -/
  composition : ∀ t ∈ profileTimeInterval T, ∀ s ∈ profileTimeInterval T,
    ∀ r ∈ profileTimeInterval T, ∀ z : Phase, Φ t s (Φ s r z) = Φ t r z
  /-- Joint `C¹` regularity in time and phase on `[0,T+1] × Phase`, needed
  when differentiating test functions along characteristics (TeX 168–171,
  196–200). -/
  contDiffOn : ContDiffOn ℝ 1 (fun p : ℝ × Phase => Φ p.1 0 p.2)
    ((profileTimeInterval T) ×ˢ (Set.univ : Set Phase))
  /-- Joint `C¹` regularity of the backward characteristic `Φ_{0,t}` in
  time and phase, used by the empirical field (TeX 168–171, 181–182,
  196–200). -/
  contDiffOn_backward : ContDiffOn ℝ 1 (fun p : ℝ × Phase => Φ 0 p.1 p.2)
    ((profileTimeInterval T) ×ˢ (Set.univ : Set Phase))
  /-- Forward characteristic ODE `∂_t Φ_{t,s} z = (v, E_t(x))` evaluated at
  `Φ_{t,s} z`, in the within-interval form on `[0,T+1]` (TeX 88–92,
  168–171; compare `IsClassicalVlasovOnInterval.equation` in
  `RieszChaos.Setting.Profile`). -/
  deriv : ∀ t ∈ profileTimeInterval T, ∀ s ∈ profileTimeInterval T, ∀ z : Phase,
    HasDerivWithinAt (fun r : ℝ => Φ r s z) (vlasovField α f t (Φ t s z))
      (profileTimeInterval T) t

/-- Free transport `z + (t-s)(v,0)`, a characteristic of the zero
Vlasov field (TeX 88–92, 168–171). -/
noncomputable def freeCharacteristic (t s : ℝ) (z : Phase) : Phase :=
  z + (t - s) • (velocity z, (0 : Pos))

/-- Free transport is a two-time characteristic family of the zero
Vlasov field, proving `IsVlasovCharacteristicFamily` non-vacuous. -/
theorem freeCharacteristic_isVlasovCharacteristicFamily (α T : ℝ) :
    IsVlasovCharacteristicFamily α T (fun _ _ => (0 : ℝ)) freeCharacteristic where
  identity := by
    intro s hs z
    simp [freeCharacteristic]
  composition := by
    intro t ht s hs r hr z
    simp [freeCharacteristic, velocity, add_assoc]
    rw [← add_smul]
    congr 1
    ring
  contDiffOn := by
    unfold freeCharacteristic velocity
    fun_prop
  contDiffOn_backward := by
    unfold freeCharacteristic velocity
    fun_prop
  deriv := by
    intro t ht s hs z
    have hsub : HasDerivWithinAt (fun r : ℝ => r - s) 1 (profileTimeInterval T) t :=
      (hasDerivWithinAt_id (s := profileTimeInterval T) (x := t)).sub_const s
    have hmul : HasDerivWithinAt (fun r : ℝ => (r - s) • (velocity z, (0 : Pos)))
        (velocity z, (0 : Pos)) (profileTimeInterval T) t := by
      simpa using hsub.smul_const (velocity z, (0 : Pos))
    have h := hmul.const_add z
    simpa [freeCharacteristic, vlasovField, rieszField, spatialDensity, velocity] using h

/-- A two-time characteristic family of the Riesz Vlasov equation on
`[0,T+1]` which additionally pushes the initial density `f_0 dz` forward
to `f_t dz` (Liouville transport of `eq:vlasov`, TeX 88–92, 168–178).
This is the fixed initial Vlasov frame used in `eq:linear`. -/
structure IsVlasovFrame (α T : ℝ) (f : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) : Prop where
  /-- `Φ` is a two-time characteristic family of `(v, E_t(x))`
  (TeX 168–171). -/
  characteristics : IsVlasovCharacteristicFamily α T f Φ
  /-- The forward characteristic `Φ_{t,0}` pushes `f_0 dz` to `f_t dz`
  (TeX 88–92, 168–178). -/
  pushes_measure : ∀ t ∈ profileTimeInterval T,
    MeasurePreserving (Φ t 0) (vlasovMeasure f 0) (vlasovMeasure f t)
  /-- The backward characteristic `Φ_{0,t}` pushes `f_t dz` back to
  `f_0 dz` (TeX 88–92, 168–178). -/
  pushes_measure_backward : ∀ t ∈ profileTimeInterval T,
    MeasurePreserving (Φ 0 t) (vlasovMeasure f t) (vlasovMeasure f 0)

/-- Free transport is a Vlasov frame for the zero density, proving
`IsVlasovFrame` non-vacuous. -/
theorem freeCharacteristic_isVlasovFrame (α T : ℝ) :
    IsVlasovFrame α T (fun _ _ => (0 : ℝ)) freeCharacteristic where
  characteristics := freeCharacteristic_isVlasovCharacteristicFamily α T
  pushes_measure := by
    intro t ht
    have hmeas : Measurable (freeCharacteristic t 0) := by
      unfold freeCharacteristic velocity
      fun_prop
    exact ⟨hmeas, by simp [vlasovMeasure]⟩
  pushes_measure_backward := by
    intro t ht
    have hmeas : Measurable (freeCharacteristic 0 t) := by
      unfold freeCharacteristic velocity
      fun_prop
    exact ⟨hmeas, by simp [vlasovMeasure]⟩

/-- The forward characteristic `Φ_{t,0}` from the initial time `0` to time
`t` (TeX 168–178). -/
def forwardCharacteristic (Φ : ℝ → ℝ → Phase → Phase) (t : ℝ) : Phase → Phase :=
  Φ t 0

/-- The backward characteristic `Φ_{0,t}` from time `t` to the initial time
`0`; a test `a` at time `t` stands for `a ∘ Φ_{0,t}` in physical variables
(TeX 169–171). -/
def backwardCharacteristic (Φ : ℝ → ℝ → Phase → Phase) (t : ℝ) : Phase → Phase :=
  Φ 0 t

/-- Under a two-time characteristic family, `Φ_{s,t}` is the two-sided
inverse of `Φ_{t,s}` on `[0,T+1]` (TeX 168–171). -/
lemma IsVlasovCharacteristicFamily.inverse {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {s t : ℝ} (hs : s ∈ profileTimeInterval T) (ht : t ∈ profileTimeInterval T)
    (z : Phase) : Φ s t (Φ t s z) = z := by
  rw [hΦ.composition s hs t ht s hs z, hΦ.identity s hs z]

/-! ## Physical and pulled-back linearised kernels (TeX 168–180) -/

/-- The physical force-kernel factor `K(x - x') - E_t(x)` of `eq:linear`
(TeX 172–175), with the Riesz kernel `K = rieszKernel α` and the Riesz
field `E_t = rieszField α f t` of `RieszChaos.Profile` (TeX 74–76,
88–92). -/
noncomputable def linearisedForceKernel (α : ℝ) (f : ℝ → Phase → ℝ) (t : ℝ)
    (z z' : Phase) : Pos :=
  rieszKernel α (position z - position z') - rieszField α f t (position z)

/-- The physical linearised Vlasov kernel
`T_t(z,z') = ψ_t(z) · (K(x - x') - E_t(x))` of `eq:linear` (TeX 172–175),
using the actual velocity score `ψ_t = ∇_v log f_t` and Riesz field `E_t`
of `RieszChaos.Setting.Profile` (TeX 88–92, 106–114). -/
noncomputable def linearisedKernel (α : ℝ) (f : ℝ → Phase → ℝ) (t : ℝ)
    (z z' : Phase) : ℝ :=
  ⟪velocityScore f t z, linearisedForceKernel α f t z z'⟫_ℝ

/-- The pulled-back linearised kernel in the fixed initial Vlasov frame
(TeX 168–180): `T_t(Φ_{t,0} z, Φ_{t,0} z')` with respect to the fixed
measure `f_0 dz`. A test `a` at time `t` stands for `a ∘ Φ_{0,t}` in
physical variables (TeX 169–171). -/
noncomputable def pulledBackKernel (α : ℝ) (f : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (t : ℝ) (z z' : Phase) : ℝ :=
  linearisedKernel α f t (Φ t 0 z) (Φ t 0 z')

/-- The transposed (adjoint) kernel `K^*(z,z') = K(z',z)` (TeX 176–188,
376–382). For an integral operator with kernel `K` with respect to `μ`,
the `L²(μ)`-adjoint is represented by this transposed kernel. -/
def transposedKernel (K : Phase → Phase → ℝ) : Phase → Phase → ℝ :=
  fun z z' => K z' z

/-- The symmetric kernel `b_s = T_s + T_s^*` at the kernel level
(TeX 376–382): `b_s(z,z') = T_s(z,z') + T_s(z',z)`. -/
noncomputable def symmetrisedKernel (K : Phase → Phase → ℝ) : Phase → Phase → ℝ :=
  fun z z' => K z z' + transposedKernel K z z'

/-- For a kernel family `K_s`, the kernel `b_s(z,z') = K_s(z,z') + K_s(z',z)`
of TeX 376–382. -/
noncomputable def bKernel (K : ℝ → Phase → Phase → ℝ) (s : ℝ) : Phase → Phase → ℝ :=
  symmetrisedKernel (K s)

/-- Separate centring of a two-point kernel `P` with respect to a
one-particle measure `μ` (TeX 176–180, 380–382): both one-variable
integrals vanish. For `μ = f_t dz` this is the separate centring under
the product law `G_t = f_t^{⊗ N}`. -/
def IsSeparatelyCentredKernel (μ : Measure Phase) (P : Phase → Phase → ℝ) : Prop :=
  (∀ z : Phase, ∫ z' : Phase, P z z' ∂μ = 0) ∧
    (∀ z' : Phase, ∫ z : Phase, P z z' ∂μ = 0)

/-- The zero kernel is separately centred (TeX 176–180, 380–382). -/
theorem exists_isSeparatelyCentredKernel (μ : Measure Phase) :
    ∃ P : Phase → Phase → ℝ, IsSeparatelyCentredKernel μ P :=
  ⟨fun _ _ => 0, by simp [IsSeparatelyCentredKernel]⟩

/-! ## Regularised kernels and fields (TeX 389–393) -/

/-- The regularised Riesz field `E_t^R = K^R * ρ_t` of TeX 389–393,
where `K^R = regularisedKernel α χ R` is the cutoff kernel and `ρ_t` is
the spatial density of `f_t` from `RieszChaos.Profile`. This is the
centring field corresponding to the regularised kernel; `f_t` is kept
fixed. -/
noncomputable def regularisedRieszField (α : ℝ) (χ : ℝ → ℝ) (R : ℝ)
    (f : ℝ → Phase → ℝ) (t : ℝ) (x : Pos) : Pos :=
  ∫ y : Pos, spatialDensity f t y • regularisedKernel α χ R (x - y)

/-- The regularised force-kernel factor `K^R(x - x') - E_t^R(x)` of
TeX 389–393. -/
noncomputable def regularisedForceKernel (α : ℝ) (χ : ℝ → ℝ) (R : ℝ)
    (f : ℝ → Phase → ℝ) (t : ℝ) (z z' : Phase) : Pos :=
  regularisedKernel α χ R (position z - position z') -
    regularisedRieszField α χ R f t (position z)

/-- The regularised linearised kernel
`T_t^R(z,z') = ψ_t(z) · (K^R(x - x') - E_t^R(x))` of TeX 389–393:
both the Riesz kernel and its centring field are replaced, while `f_t`
and the characteristics are kept fixed. -/
noncomputable def regularisedLinearisedKernel (α : ℝ) (χ : ℝ → ℝ) (R : ℝ)
    (f : ℝ → Phase → ℝ) (t : ℝ) (z z' : Phase) : ℝ :=
  ⟪velocityScore f t z, regularisedForceKernel α χ R f t z z'⟫_ℝ

/-- The pulled-back regularised kernel in the fixed initial Vlasov frame,
using the same characteristic `Φ_{t,0}` as the unregularised problem
(TeX 389–393: `f_s` and its characteristics are kept fixed). -/
noncomputable def regularisedPulledBackKernel (α : ℝ) (χ : ℝ → ℝ) (R : ℝ)
    (f : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase) (t : ℝ) (z z' : Phase) : ℝ :=
  regularisedLinearisedKernel α χ R f t (Φ t 0 z) (Φ t 0 z')

/-- The transposed regularised kernel `(T_s^R)^*(z,z') = T_s^R(z',z)`
(TeX 389–393, 501–505). -/
noncomputable def regularisedTransposedKernel (α : ℝ) (χ : ℝ → ℝ) (R : ℝ)
    (f : ℝ → Phase → ℝ) (t : ℝ) : Phase → Phase → ℝ :=
  transposedKernel (regularisedLinearisedKernel α χ R f t)

/-! ## Operator algebra: `U_t`, `A_t`, `Σ_t`, `P^R`, `A_t^R`, `b_s`, `J_t` (TeX 172–194, 376–382, 496–505) -/

section OperatorAlgebra

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The time-`t` propagator `U_t := U_{t,0}` from the initial time
(TeX 172–175). -/
noncomputable def U_t (U : ℝ → ℝ → E →L[ℝ] E) (t : ℝ) : E →L[ℝ] E :=
  U t 0

/-- `A_t := U_t^* U_t - I` of TeX 188–192. -/
noncomputable def A_t (U : ℝ → ℝ → E →L[ℝ] E) (t : ℝ) : E →L[ℝ] E :=
  (U_t U t)† ∘L (U_t U t) - 1

/-- `Σ_t := U_t U_t^*` of TeX 143 and 189–192. -/
noncomputable def Sigma_t (U : ℝ → ℝ → E →L[ℝ] E) (t : ℝ) : E →L[ℝ] E :=
  (U_t U t) ∘L (U_t U t)†

/-- `P^R_{s,t} := I - (U^R_{t,s})^* U^R_{t,s}` of TeX 501–505. -/
noncomputable def P_R (UR : ℝ → ℝ → E →L[ℝ] E) (s t : ℝ) : E →L[ℝ] E :=
  1 - (UR t s)† ∘L (UR t s)

/-- `A_t^R := -P^R_{0,t}` of TeX 501–505. -/
noncomputable def A_t_R (UR : ℝ → ℝ → E →L[ℝ] E) (t : ℝ) : E →L[ℝ] E :=
  - P_R UR 0 t

/-- The adjoint-symmetrised generator `b_s := T_s + T_s^*` of
TeX 376–382. Applied to the regularised family it gives
`b_s^R = T_s^R + (T_s^R)^*` of TeX 501–505. -/
noncomputable def b_s (T : ℝ → E →L[ℝ] E) (s : ℝ) : E →L[ℝ] E :=
  T s + (T s)†

/-- `J_t := ∫_0^t b_s ds` of TeX 376–379, as a genuine Bochner interval
integral in the Banach space `E →L[ℝ] E`; its integrability is recorded
in `intervalIntegrable_b_s` below. -/
noncomputable def J_t (T : ℝ → E →L[ℝ] E) (t : ℝ) : E →L[ℝ] E :=
  ∫ s in (0 : ℝ)..t, b_s T s

/-- If the generator family `T_s` is continuous in operator norm, then
`b_s = T_s + T_s^*` is interval integrable, so `J_t = ∫_0^t b_s ds`
is a genuine Bochner integral (TeX 376–382). -/
theorem intervalIntegrable_b_s {T : ℝ → E →L[ℝ] E} (hT : Continuous T)
    (a b : ℝ) : IntervalIntegrable (fun s : ℝ => b_s T s) volume a b := by
  unfold b_s
  exact (hT.add (ContinuousLinearMap.adjoint.continuous.comp hT)).intervalIntegrable a b

/-- `J_t` at `t = 0` is the zero operator (TeX 376–379). -/
@[simp] lemma J_t_zero (T : ℝ → E →L[ℝ] E) : J_t T 0 = 0 := by
  simp [J_t]

/-- Kernel-level form of `J_t = ∫_0^t b_s ds` of TeX 376–379:
`J_t(z,z') = ∫_0^t (K_s(z,z') + K_s(z',z)) ds`. -/
noncomputable def J_kernel (K : ℝ → Phase → Phase → ℝ) (t : ℝ) (z z' : Phase) : ℝ :=
  ∫ s in (0 : ℝ)..t, bKernel K s z z'

end OperatorAlgebra

/-! ## Integral-operator and propagator interface on `Lp ℝ 2 μ` (TeX 172–180, 484–494) -/

/-- On a time set `S`, `T` is represented by the pulled-back linearised
kernels `T_t(z,z') = T_t^{phys}(Φ_{t,0} z, Φ_{t,0} z')` with respect to
`μ` (TeX 168–180):
`RepresentsIntegralOperator (pulledBackKernel α f Φ t) (T t)` for every
`t ∈ S`. -/
def RepresentsPulledBackKernelsOn (α : ℝ) (f : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (S : Set ℝ) {μ : Measure Phase}
    (T : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)) : Prop :=
  ∀ t ∈ S, RepresentsIntegralOperator (pulledBackKernel α f Φ t) (T t)

/-- `T` is represented by the pulled-back linearised kernels on all real
times (TeX 168–180); this is `RepresentsPulledBackKernelsOn` with
`S = Set.univ`. -/
def RepresentsPulledBackKernels (α : ℝ) (f : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) {μ : Measure Phase}
    (T : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)) : Prop :=
  RepresentsPulledBackKernelsOn α f Φ Set.univ T

/-- On a time set `S`, `T` is represented by the regularised pulled-back
kernels `T_t^R(z,z') = T_t^{R,phys}(Φ_{t,0} z, Φ_{t,0} z')` with respect
to `μ` (TeX 389–393). -/
def RepresentsRegularisedPulledBackKernelsOn (α : ℝ) (χ : ℝ → ℝ) (R : ℝ)
    (f : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase) (S : Set ℝ)
    {μ : Measure Phase} (T : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)) : Prop :=
  ∀ t ∈ S, RepresentsIntegralOperator (regularisedPulledBackKernel α χ R f Φ t) (T t)

/-- Version of `RepresentsRegularisedPulledBackKernelsOn` on all real
times (TeX 389–393). -/
def RepresentsRegularisedPulledBackKernels (α : ℝ) (χ : ℝ → ℝ) (R : ℝ)
    (f : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase) {μ : Measure Phase}
    (T : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)) : Prop :=
  RepresentsRegularisedPulledBackKernelsOn α χ R f Φ Set.univ T

/-- Interface for a bounded two-parameter propagator `U_{t,s}` on real
`L²(μ)` over a time set `S`, solving the forward integral equation of
the linearised Vlasov equation `eq:linear` (TeX 172–180, 484–494), with
generator `T_t` represented by the integral kernels `K_t`
(TeX 176–180). The paper uses `S = profileTimeInterval T` (TeX 168–171,
496–505); the global version is `S = Set.univ`.

The forward equation `∂_t U = -T_t U` is stated in its equivalent
integral form `U_{t,s} = I - ∫_s^t T_r U_{r,s} dr`; the field
`integrable` records that this is a genuine Bochner interval integral.
Two-parameter composition and the identity at equal times imply that
`U_{s,t}` is a bounded inverse of `U_{t,s}` (see
`IsLinearisedPropagator.inverse`). -/
structure IsLinearisedPropagator {μ : Measure Phase} (S : Set ℝ)
    (K : ℝ → Phase → Phase → ℝ)
    (T : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ))
    (U : ℝ → ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)) : Prop where
  /-- `U_{s,s} = I` for `s ∈ S` (TeX 172–175). -/
  identity : ∀ s ∈ S, U s s = 1
  /-- Two-parameter composition `U_{t,s} ∘ U_{s,r} = U_{t,r}` for
  `t,s,r ∈ S` (TeX 158–166, 172–175). -/
  composition : ∀ t ∈ S, ∀ s ∈ S, ∀ r ∈ S, U t s ∘L U s r = U t r
  /-- Forward integral equation `U_{t,s} = I - ∫_s^t T_r U_{r,s} dr` for
  `s,t ∈ S` (TeX 172–175, 490–494). -/
  integral_eq : ∀ s ∈ S, ∀ t ∈ S, ∀ f : Lp ℝ 2 μ,
    U t s f = f - ∫ r in s..t, T r (U r s f)
  /-- Genuine Bochner integrability of the integrand in the forward
  integral equation for `s,t ∈ S` (TeX 376–379, 490–494). -/
  integrable : ∀ s ∈ S, ∀ t ∈ S, ∀ f : Lp ℝ 2 μ,
    IntervalIntegrable (fun r : ℝ => T r (U r s f)) volume s t
  /-- `T_t` is represented by the kernel `K_t` for `μ` and `t ∈ S`
  (TeX 176–180). -/
  represents : ∀ t ∈ S, RepresentsIntegralOperator (K t) (T t)

/-- Under the propagator interface, for `s,t ∈ S`, `U_{t,s}` has the
bounded inverse `U_{s,t}` (TeX 158–166 and 469–470: all propagators and
their inverses are bounded in operator norm). -/
theorem IsLinearisedPropagator.inverse {μ : Measure Phase} {S : Set ℝ}
    {K : ℝ → Phase → Phase → ℝ}
    {T : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    {U : ℝ → ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hU : IsLinearisedPropagator S K T U) {s t : ℝ} (hs : s ∈ S) (ht : t ∈ S) :
    U t s ∘L U s t = 1 ∧ U s t ∘L U t s = 1 := by
  constructor
  · rw [hU.composition t ht s hs t ht, hU.identity t ht]
  · rw [hU.composition s hs t ht s hs, hU.identity s hs]

/-- Left-inverse form of `IsLinearisedPropagator.inverse` (TeX 158–166,
172–175). -/
lemma IsLinearisedPropagator.inverse_left {μ : Measure Phase} {S : Set ℝ}
    {K : ℝ → Phase → Phase → ℝ}
    {T : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    {U : ℝ → ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hU : IsLinearisedPropagator S K T U) {s t : ℝ} (hs : s ∈ S) (ht : t ∈ S) :
    U t s ∘L U s t = 1 :=
  (hU.inverse hs ht).1

/-- Right-inverse form of `IsLinearisedPropagator.inverse` (TeX 158–166,
172–175). -/
lemma IsLinearisedPropagator.inverse_right {μ : Measure Phase} {S : Set ℝ}
    {K : ℝ → Phase → Phase → ℝ}
    {T : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    {U : ℝ → ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hU : IsLinearisedPropagator S K T U) {s t : ℝ} (hs : s ∈ S) (ht : t ∈ S) :
    U s t ∘L U t s = 1 :=
  (hU.inverse hs ht).2

/-! ## Uniqueness of the propagator -/

/-- Two propagators on a closed interval with the same norm-continuous
operator family coincide.  The proof differentiates the two Picard integrals
and applies Gronwall to their difference; the two inverse identities extend
the result to either time order. -/
theorem IsLinearisedPropagator.unique {μ : Measure Phase} {a b : ℝ}
    {K : ℝ → Phase → Phase → ℝ}
    {T : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    {U V : ℝ → ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hU : IsLinearisedPropagator (Set.Icc a b) K T U)
    (hV : IsLinearisedPropagator (Set.Icc a b) K T V)
    (hT : ContinuousOn T (Set.Icc a b)) :
    ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, U t s = V t s := by
  have hforward : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, s ≤ t →
      ∀ x : Lp ℝ 2 μ, U t s x = V t s x := by
    intro s hs t ht hst x
    have hsub : Set.Icc s t ⊆ Set.Icc a b := Set.Icc_subset_Icc hs.1 ht.2
    have hs' : s ∈ Set.Icc s t := ⟨le_rfl, hst⟩
    have hcontT : ContinuousOn T (Set.Icc s t) := hT.mono hsub
    have hUcont : ContinuousOn (fun r : ℝ => U r s x) (Set.Icc s t) := by
      have hprim := intervalIntegral.continuousOn_primitive_interval'
        (hU.integrable s (hsub hs') t ht x) Set.left_mem_uIcc
      rw [Set.uIcc_of_le hst] at hprim
      refine ((continuousOn_const (c := x)).sub hprim).congr ?_
      intro r hr
      exact hU.integral_eq s (hsub hs') r (hsub hr) x
    have hVcont : ContinuousOn (fun r : ℝ => V r s x) (Set.Icc s t) := by
      have hprim := intervalIntegral.continuousOn_primitive_interval'
        (hV.integrable s (hsub hs') t ht x) Set.left_mem_uIcc
      rw [Set.uIcc_of_le hst] at hprim
      refine ((continuousOn_const (c := x)).sub hprim).congr ?_
      intro r hr
      exact hV.integral_eq s (hsub hs') r (hsub hr) x
    have hcompU : ContinuousOn (fun r : ℝ => T r (U r s x)) (Set.Icc s t) :=
      hcontT.clm_apply hUcont
    have hcompV : ContinuousOn (fun r : ℝ => T r (V r s x)) (Set.Icc s t) :=
      hcontT.clm_apply hVcont
    let w : ℝ → Lp ℝ 2 μ := fun r =>
      (x - ∫ u in s..r, T u (U u s x)) - (x - ∫ u in s..r, T u (V u s x))
    let w' : ℝ → Lp ℝ 2 μ := fun r => -(T r) (U r s x - V r s x)
    have hwcont : ContinuousOn w (Set.Icc s t) := by
      have hprimU := intervalIntegral.continuousOn_primitive_interval'
        (hU.integrable s (hsub hs') t ht x) Set.left_mem_uIcc
      have hprimV := intervalIntegral.continuousOn_primitive_interval'
        (hV.integrable s (hsub hs') t ht x) Set.left_mem_uIcc
      rw [Set.uIcc_of_le hst] at hprimU hprimV
      exact ((continuousOn_const (c := x)).sub hprimU).sub ((continuousOn_const (c := x)).sub hprimV)
    have hwderiv : ∀ r ∈ Set.Ico s t, HasDerivWithinAt w (w' r) (Set.Ici r) r := by
      intro r hr
      have hrIcc : r ∈ Set.Icc s t := Set.Ico_subset_Icc_self hr
      let _ : Fact (r ∈ Set.Icc s t) := ⟨hrIcc⟩
      have hderivU : HasDerivWithinAt (fun r : ℝ => x - ∫ u in s..r, T u (U u s x))
          (-(T r) (U r s x)) (Set.Ici r) r := by
        apply HasDerivWithinAt.mono_of_mem_nhdsWithin _
          (Icc_mem_nhdsGE_of_mem hr)
        exact (intervalIntegral.integral_hasDerivWithinAt_right
          (hU.integrable s (hsub hs') r (hsub hrIcc) x)
          (hcompU.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc r)
          (hcompU.continuousWithinAt hrIcc)).const_sub x
      have hderivV : HasDerivWithinAt (fun r : ℝ => x - ∫ u in s..r, T u (V u s x))
          (-(T r) (V r s x)) (Set.Ici r) r := by
        apply HasDerivWithinAt.mono_of_mem_nhdsWithin _
          (Icc_mem_nhdsGE_of_mem hr)
        exact (intervalIntegral.integral_hasDerivWithinAt_right
          (hV.integrable s (hsub hs') r (hsub hrIcc) x)
          (hcompV.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc r)
          (hcompV.continuousWithinAt hrIcc)).const_sub x
      convert hderivU.sub hderivV using 1 <;> (simp only [w', map_sub]; abel)
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcontT
    let K : ℝ := max C 0
    have hK : ∀ r ∈ Set.Icc s t, ‖T r‖ ≤ K := by
      intro r hr
      exact (hC r hr).trans (le_max_left _ _)
    have hw_eq : ∀ r ∈ Set.Icc s t, w r = U r s x - V r s x := by
      intro r hr
      simp only [w]
      rw [hU.integral_eq s (hsub hs') r (hsub hr) x,
        hV.integral_eq s (hsub hs') r (hsub hr) x]
    have hwbound : ∀ r ∈ Set.Ico s t, ‖w' r‖ ≤ K * ‖w r‖ := by
      intro r hr
      calc
        ‖w' r‖ = ‖T r (U r s x - V r s x)‖ := by simp only [w', norm_neg]
        _ ≤ ‖T r‖ * ‖U r s x - V r s x‖ := (T r).le_opNorm _
        _ ≤ K * ‖U r s x - V r s x‖ :=
          mul_le_mul_of_nonneg_right (hK r (Set.Ico_subset_Icc_self hr)) (norm_nonneg _)
        _ = K * ‖w r‖ := by rw [hw_eq r (Set.Ico_subset_Icc_self hr)]
    have hwzero : w t = 0 := by
      apply eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
        (f := w) (f' := w') (K := K) hwcont hwderiv
      · simp [w]
      · exact hwbound
      · exact ⟨hst, le_rfl⟩
    calc
      U t s x = x - ∫ u in s..t, T u (U u s x) := hU.integral_eq s (hsub hs') t ht x
      _ = x - ∫ u in s..t, T u (V u s x) := sub_eq_zero.mp hwzero
      _ = V t s x := (hV.integral_eq s (hsub hs') t ht x).symm
  intro s hs t ht
  by_cases hst : s ≤ t
  · apply ContinuousLinearMap.ext
    exact hforward s hs t ht hst
  · have hts : t ≤ s := le_of_not_ge hst
    have hrev : U s t = V s t := by
      apply ContinuousLinearMap.ext
      exact hforward t ht s hs hts
    calc
      U t s = 1 ∘L U t s := by ext x; simp
      _ = (V t s ∘L V s t) ∘L U t s := by rw [hV.inverse_right ht hs]
      _ = V t s ∘L (V s t ∘L U t s) := by rw [ContinuousLinearMap.comp_assoc]
      _ = V t s ∘L (U s t ∘L U t s) := by rw [← hrev]
      _ = V t s ∘L 1 := by rw [hU.inverse_left ht hs]
      _ = V t s := by ext x; simp

/-! ## Propagator-only data, without a spectral Hilbert–Schmidt hypothesis -/

/-- A real kernel with measurability and the two Schur row/column bounds.
The bounds use lintegrals, so a nonintegrable kernel cannot pass through the
real-integral junk convention. -/
structure IsSchurKernel (μ : Measure Phase) (K : Phase → Phase → ℝ) : Prop where
  measurable : Measurable (Function.uncurry K)
  row : ∃ C : ℝ≥0, ∀ᵐ z ∂μ, ∫⁻ z' : Phase, ‖K z z'‖ₑ ∂μ ≤ C
  column : ∃ C : ℝ≥0, ∀ᵐ z' ∂μ, ∫⁻ z : Phase, ‖K z z'‖ₑ ∂μ ≤ C

/-- The zero kernel satisfies both Schur bounds. -/
theorem isSchurKernel_zero (μ : Measure Phase) :
    IsSchurKernel μ (fun (_ _ : Phase) => (0 : ℝ)) where
  measurable := measurable_const
  row := ⟨0, by simp⟩
  column := ⟨0, by simp⟩

/-- A non-example showing that the finite `ℝ≥0` bounds have content: the
constant-one kernel has infinite row mass under counting measure. -/
example : ¬ IsSchurKernel Measure.count (fun (_ _ : Phase) => (1 : ℝ)) := by
  intro h
  rcases h.row with ⟨C, hC⟩
  have hbound := (MeasureTheory.Measure.ae_count_iff.mp hC) (0 : Phase)
  have htop : (∫⁻ z' : Phase, ‖(1 : ℝ)‖ₑ ∂Measure.count) = ⊤ := by
    simp [Measure.count_apply_infinite Set.infinite_univ]
  rw [htop] at hbound
  exact ENNReal.not_top_le_coe hbound

/-- The Vlasov frame and linearised propagator under `eq:base`, without the
spectral-resolution field needed only for the Gaussian scalar terms.  This
lighter package remains valid at `α = 2`, where the covariance defect need
not be Hilbert–Schmidt. -/
structure LinearisedPropagatorData (α T : ℝ) (f : ℝ → Phase → ℝ) where
  [finiteMeasure : IsFiniteMeasure (vlasovMeasure f 0)]
  Φ : ℝ → ℝ → Phase → Phase
  Tfam : ℝ → (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0))
  Ufam : ℝ → ℝ → (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0))
  frame : IsVlasovFrame α T f Φ
  T_continuous : ContinuousOn Tfam (profileTimeInterval T)
  propagator : IsLinearisedPropagator (profileTimeInterval T)
    (pulledBackKernel α f Φ) Tfam Ufam
  /-- The pulled-back kernel is separately centred with respect to the fixed
  initial Vlasov measure `f_0 dz` (TeX 168–180, 380–382). -/
  kernel_centred : ∀ t ∈ profileTimeInterval T,
    IsSeparatelyCentredKernel (vlasovMeasure f 0) (pulledBackKernel α f Φ t)
  /-- The pulled-back kernel satisfies the finite Schur row/column bounds on
  `[0,T+1]` (TeX 176–181). -/
  kernel_schur : ∀ t ∈ profileTimeInterval T,
    IsSchurKernel (vlasovMeasure f 0) (pulledBackKernel α f Φ t)

/-- **Open existence node (propagator-only linearised data).** Under
`eq:base` and `1 < α < 3`, the Vlasov frame, pulled-back generator and
bounded propagator exist, with fixed-frame separate centring and finite
Schur bounds. No spectral resolution or Hilbert–Schmidt assertion is included
(TeX 88–92, 106–114, 168–180, 380–382, 475–482). -/
theorem exists_linearisedPropagatorData {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hbase : BaseProfile α T f) :
    Nonempty (LinearisedPropagatorData α T f) := by
  sorry

/-! ## Centring, constants and the centred `L²₀` frame (TeX 134–138, 176–180, 380–382) -/

/-- Under `eq:base`, the initial measure `f_0 dz` is a probability measure
(initial mass one, TeX 85, 106–114). -/
theorem isProbabilityMeasure_vlasovMeasure_zero {α T : ℝ} {f : ℝ → Phase → ℝ}
    (h : BaseProfile α T f) : IsProbabilityMeasure (vlasovMeasure f 0) := by
  constructor
  rw [vlasovMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := by
    unfold profileTimeInterval
    exact ⟨le_rfl, by linarith [h.hT]⟩
  have hint : Integrable (f 0) (volume : Measure Phase) := h.classical.integrable 0 h0
  have hnn : 0 ≤ᵐ[volume] f 0 := by
    filter_upwards with z
    exact le_of_lt (h.positive 0 h0 z)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, h.initial_mass_one]
  simp

/-- If `f_0 dz` is a probability measure, every pushforward `f_t dz` along
the Vlasov frame `Φ_{t,0}` is again a probability measure (TeX 88–92,
168–178). -/
theorem IsVlasovFrame.isProbabilityMeasure_vlasovMeasure {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame α T f Φ)
    (hprob : IsProbabilityMeasure (vlasovMeasure f 0)) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) : IsProbabilityMeasure (vlasovMeasure f t) := by
  rw [← (hframe.pushes_measure t ht).map_eq]
  infer_instance

/-- Under `eq:base`, every time-`t` density measure `f_t dz` along the
Vlasov frame is a probability measure (TeX 85, 88–92, 106–114,
168–178). -/
theorem BaseProfile.isProbabilityMeasure_vlasovMeasure {α T : ℝ} {f : ℝ → Phase → ℝ}
    (h : BaseProfile α T f) {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : IsVlasovFrame α T f Φ) {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    IsProbabilityMeasure (vlasovMeasure f t) :=
  hframe.isProbabilityMeasure_vlasovMeasure (isProbabilityMeasure_vlasovMeasure_zero h) ht

/-- A bounded operator on `Lp ℝ 2 μ` kills constants if it sends every
constant function to zero (TeX 134–138, 176–180, 380–382). -/
def KillsConstants {μ : Measure Phase} [IsFiniteMeasure μ]
    (A : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) : Prop :=
  ∀ c : ℝ, A (Lp.const 2 μ c) = 0

/-- A bounded operator on `Lp ℝ 2 μ` fixes constants if it acts as the
identity on the constant functions; this is the constant extension which
does not alter the centred subspace `L²₀` (TeX 134–138, 169–171). -/
def FixesConstants {μ : Measure Phase} [IsFiniteMeasure μ]
    (A : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) : Prop :=
  ∀ c : ℝ, A (Lp.const 2 μ c) = Lp.const 2 μ c

/-- If a kernel is separately centred, then any bounded integral operator
representing it kills constants (TeX 134–138, 176–180, 380–382). -/
theorem RepresentsIntegralOperator.killsConstants {μ : Measure Phase}
    [IsFiniteMeasure μ] {K : Phase → Phase → ℝ} (hK : IsSeparatelyCentredKernel μ K)
    {T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} (hT : RepresentsIntegralOperator K T) :
    KillsConstants T := by
  intro c
  symm
  rw [Lp.ext_iff]
  filter_upwards [hT (Lp.const 2 μ c), Lp.coeFn_zero ℝ 2 μ] with z hz hzero
  rw [hz, hzero]
  change (0 : ℝ) = ∫ y : Phase, K z y * ((Lp.const 2 μ c : Lp ℝ 2 μ) : Phase → ℝ) y ∂μ
  have h1 : (fun y : Phase => K z y * ((Lp.const 2 μ c : Lp ℝ 2 μ) : Phase → ℝ) y)
      =ᵐ[μ] (fun y : Phase => K z y * c) := by
    filter_upwards [Lp.coeFn_const 2 μ c] with y hy
    rw [show ((Lp.const 2 μ c : Lp ℝ 2 μ) : Phase → ℝ) y = c by simpa using hy]
  rw [integral_congr_ae h1, integral_mul_const, hK.1 z, zero_mul]

/-- If `U_t` and its adjoint fix constants, then
`A_t = U_t^* U_t - I` kills constants (TeX 134–138, 189–192). -/
lemma A_t_killsConstants {μ : Measure Phase} [IsFiniteMeasure μ]
    {U : ℝ → ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)} (t : ℝ)
    (hU : FixesConstants (U t 0)) (hUstar : FixesConstants ((U t 0)†)) :
    KillsConstants (A_t U t) := by
  intro c
  simp [A_t, U_t, hU c, hUstar c]

/-- If `U_t` and its adjoint fix constants, then
`Σ_t = U_t U_t^*` fixes constants (TeX 134–138, 189–192). -/
lemma Sigma_t_fixesConstants {μ : Measure Phase} [IsFiniteMeasure μ]
    {U : ℝ → ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)} (t : ℝ)
    (hU : FixesConstants (U t 0)) (hUstar : FixesConstants ((U t 0)†)) :
    FixesConstants (Sigma_t U t) := by
  intro c
  simp [Sigma_t, U_t, hU c, hUstar c]

/-- If `U^R_{t,s}` and its adjoint fix constants, then
`P^R_{s,t} = I - (U^R_{t,s})^* U^R_{t,s}` kills constants (TeX 134–138,
501–505). -/
lemma P_R_killsConstants {μ : Measure Phase} [IsFiniteMeasure μ]
    {UR : ℝ → ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)} (s t : ℝ)
    (hU : FixesConstants (UR t s)) (hUstar : FixesConstants ((UR t s)†)) :
    KillsConstants (P_R UR s t) := by
  intro c
  simp [P_R, hU c, hUstar c]

/-- If `U^R_{t,0}` and its adjoint fix constants, then
`A_t^R = -P^R_{0,t}` kills constants (TeX 134–138, 501–505). -/
lemma A_t_R_killsConstants {μ : Measure Phase} [IsFiniteMeasure μ]
    {UR : ℝ → ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)} (t : ℝ)
    (hU : FixesConstants (UR t 0)) (hUstar : FixesConstants ((UR t 0)†)) :
    KillsConstants (A_t_R UR t) := by
  intro c
  simp [A_t_R, P_R, hU c, hUstar c]

/-- **Open proof node (adjoint kernel representation through Schur bounds,
Phase 3).** If `K` satisfies the two Schur bounds and `T` is represented by
`K`, then `T†` is represented by the transposed kernel (TeX 176–188,
376–382). -/
theorem representsIntegralOperator_adjoint {μ : Measure Phase} [SFinite μ]
    {K : Phase → Phase → ℝ} (hK : IsSchurKernel μ K)
    {T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} (hT : RepresentsIntegralOperator K T) :
    RepresentsIntegralOperator (transposedKernel K) (T†) := by
  sorry

/-- **Open proof node (adjoint kernel representation, Hilbert–Schmidt form,
Phase 3).** If `K` is a Hilbert–Schmidt kernel on `μ × μ` and `T` is a
bounded operator on `L²(μ)` represented by `K`, then the `L²(μ)`-adjoint
`T†` is represented by the transposed kernel `K^*(z,z') = K(z',z)`
(TeX 176–188, 376–382). -/
theorem representsIntegralOperator_adjoint_of_hilbertSchmidt {μ : Measure Phase} [SFinite μ]
    {K : Phase → Phase → ℝ} (hK : IsHilbertSchmidtKernel μ K)
    {T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} (hT : RepresentsIntegralOperator K T) :
    RepresentsIntegralOperator (transposedKernel K) (T†) := by
  sorry

/-- The transposed of a separately centred kernel is separately centred
(TeX 376–382). -/
theorem IsSeparatelyCentredKernel.transposed {μ : Measure Phase}
    {K : Phase → Phase → ℝ} (hK : IsSeparatelyCentredKernel μ K) :
    IsSeparatelyCentredKernel μ (transposedKernel K) := by
  constructor
  · intro z
    simpa [transposedKernel] using hK.2 z
  · intro z'
    simpa [transposedKernel] using hK.1 z'

/-- **Open proof node (physical centring, Phase 3).** Under `eq:base`, the
physical linearised kernel `T_t` is separately centred with respect to
`f_t dz` (TeX 176–180, 380–382): the mean in `z'` vanishes by the
definition `E_t = K * ρ_t` of `rieszField`, and the mean in `z` vanishes
by integration in velocity using `ψ_t = ∇_v log f_t`. -/
theorem linearisedKernel_separatelyCentred {α T : ℝ} {f : ℝ → Phase → ℝ}
    (h : BaseProfile α T f) (hα : IsRieszExponent α) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) :
    IsSeparatelyCentredKernel (vlasovMeasure f t) (linearisedKernel α f t) := by
  sorry

/-- **Open proof node (regularised physical centring, Phase 3).** Under
`eq:base`, the regularised kernel `T_t^R` is separately centred with
respect to `f_t dz`, now using its own centring field
`E_t^R = K^R * ρ_t` and integration in velocity (TeX 389–393). -/
theorem regularisedLinearisedKernel_separatelyCentred {α T : ℝ} {f : ℝ → Phase → ℝ}
    (h : BaseProfile α T f) (hα : IsRieszExponent α) {χ : ℝ → ℝ}
    (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) :
    IsSeparatelyCentredKernel (vlasovMeasure f t)
      (regularisedLinearisedKernel α χ R f t) := by
  sorry

/-- **Open proof node (fixed-frame centring, Phase 3).** In the fixed
initial Vlasov frame, the pulled-back kernel is separately centred with
respect to `f_0 dz`, by `IsVlasovFrame.pushes_measure` and the physical
centring (TeX 168–180, 380–382). -/
theorem pulledBackKernel_separatelyCentred {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame α T f Φ)
    (hcentred : ∀ t ∈ profileTimeInterval T,
      IsSeparatelyCentredKernel (vlasovMeasure f t) (linearisedKernel α f t))
    {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    IsSeparatelyCentredKernel (vlasovMeasure f 0) (pulledBackKernel α f Φ t) := by
  sorry

/-! ## Existence nodes and non-vacuity (TeX 88–92, 168–181, 389–393, 484–494) -/

/-- **Open proof node (Vlasov characteristic frame, Phase 3).** Under
`eq:base`, the characteristic ODE of `eq:vlasov` has a two-time flow
`Φ_{t,s}` on `[0,T+1]`, and the forward map `Φ_{t,0}` pushes `f_0 dz` to
`f_t dz` (TeX 88–92, 168–178). -/
theorem exists_vlasovFrame {α T : ℝ} {f : ℝ → Phase → ℝ}
    (h : BaseProfile α T f) (hα : IsRieszExponent α) :
    ∃ Φ : ℝ → ℝ → Phase → Phase, IsVlasovFrame α T f Φ := by
  sorry

/-- **Open proof node (Schur boundedness of the pulled-back operator,
Phase 3).** Under `eq:base` with `1 < α < 3`, on `t ∈ [0,T+1]` the
pulled-back kernel defines a bounded integral operator `T_t` on
`L²(f_0 dz)` by Schur's test (TeX 176–181). -/
theorem exists_pulledBackOperator {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : BaseProfile α T f) (hα : IsRieszExponent α)
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame α T f Φ) :
    ∃ Tfam : ℝ → (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0)),
      RepresentsPulledBackKernelsOn α f Φ (profileTimeInterval T) Tfam := by
  sorry

/-- **Open proof node (norm continuity of the pulled-back generator, Phase 3).**
Under `eq:base`, the pulled-back integral operator `T_t` is norm-continuous
on `[0,T+1]` (TeX 176–181 and the review's Schur/dominated-convergence
argument). -/
theorem continuousOn_pulledBackOperator {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : BaseProfile α T f) (hα : IsRieszExponent α)
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame α T f Φ)
    (Tfam : ℝ → (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0)))
    (hrep : RepresentsPulledBackKernelsOn α f Φ (profileTimeInterval T) Tfam) :
    ContinuousOn Tfam (profileTimeInterval T) := by
  sorry

/-- **Open proof node (bounded regularised operator, Phase 3).** For
`χ` a smooth cutoff, `R > 0` and `t ∈ [0,T+1]`, the regularised
pulled-back kernel defines a bounded integral operator on `L²(f_0 dz)`
(TeX 389–393). -/
theorem exists_regularisedPulledBackOperator {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : BaseProfile α T f) (hα : IsRieszExponent α) {χ : ℝ → ℝ}
    (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R)
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame α T f Φ) :
    ∃ Tfam : ℝ → (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0)),
      RepresentsRegularisedPulledBackKernelsOn α χ R f Φ (profileTimeInterval T) Tfam := by
  sorry

/-- **Open proof node (propagator existence on an interval, Phase 3).** If
`T_s` is norm-continuous on `S = [a,b]` and represented by kernels `K_s`,
then the forward integral equation has a bounded two-parameter propagator on
`L²(μ)` for all `s,t ∈ S` (TeX 172–175, 484–494). -/
theorem exists_isLinearisedPropagator {μ : Measure Phase} {a b : ℝ}
    {K : ℝ → Phase → Phase → ℝ}
    {T : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hrep : ∀ t ∈ Set.Icc a b, RepresentsIntegralOperator (K t) (T t))
    (hcont : ContinuousOn T (Set.Icc a b)) :
    ∃ U : ℝ → ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ),
      IsLinearisedPropagator (Set.Icc a b) K T U := by
  sorry

/-- The zero operator kills constants (TeX 134–138, 176–180). -/
theorem exists_killsConstants {μ : Measure Phase} [IsFiniteMeasure μ] :
    ∃ A : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ, KillsConstants A :=
  ⟨0, by intro c; simp⟩

/-- The identity operator fixes constants, giving a non-vacuous constant
extension (TeX 134–138, 169–171). -/
theorem exists_fixesConstants {μ : Measure Phase} [IsFiniteMeasure μ] :
    ∃ A : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ, FixesConstants A :=
  ⟨1, by intro c; rfl⟩

/-- The zero generator and the identity propagator satisfy the
propagator interface (non-vacuity check; TeX 172–180). -/
theorem isLinearisedPropagator_zero {μ : Measure Phase} (S : Set ℝ) :
    IsLinearisedPropagator S (fun (_ : ℝ) (_ : Phase) (_ : Phase) => (0 : ℝ))
      (fun (_ : ℝ) => (0 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ))
      (fun (_ : ℝ) (_ : ℝ) => (1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro s hs
    rfl
  · intro t ht s hs r hr
    ext x
    rfl
  · intro s hs t ht f
    simp
  · intro s hs t ht f
    exact continuous_const.intervalIntegrable s t
  · intro t ht f
    filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx
    change ((0 : Lp ℝ 2 μ) : Phase → ℝ) x =
      ∫ y : Phase, (0 : ℝ) * (f : Phase → ℝ) y ∂μ
    rw [hx]
    simp

/-- The zero generator and identity propagator give a non-vacuous
`IsLinearisedPropagator` instance (TeX 172–180). -/
theorem exists_isLinearisedPropagator_zero {μ : Measure Phase} (S : Set ℝ) :
    ∃ (K : ℝ → Phase → Phase → ℝ)
      (T : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ))
      (U : ℝ → ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)),
      IsLinearisedPropagator S K T U := by
  refine ⟨fun (_ : ℝ) (_ : Phase) (_ : Phase) => (0 : ℝ),
    (fun (_ : ℝ) => (0 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)),
    (fun (_ : ℝ) (_ : ℝ) => (1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)), ?_⟩
  exact isLinearisedPropagator_zero S


end RieszChaos
