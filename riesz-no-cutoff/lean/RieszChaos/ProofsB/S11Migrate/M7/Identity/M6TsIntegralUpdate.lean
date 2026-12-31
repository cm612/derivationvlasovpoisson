module

public import RieszChaos.ProofsB.S11Migrate.M7.Identity.M6TsLinear
public import RieszChaos.ProofsB.S11Migrate.M7.Identity.M6TsRegular
public import RieszChaos.ProofsB.S10.Corrected.Commutation

/-!
# `mathcalTsGen` on an integral-update path

Generic, M7-independent consequences of `mathcalTsGen_integral_comm` for a
path obtained from an integral update
`σ, r ↦ integralUpdate (rhs σ ·) (Z k) r`.

The velocity theorem is the single-integral case; the position theorem is
the double-integral/FTC relation.  Both are stated with explicit
commutation hypotheses so callers can discharge them from concrete path
regularity without repeating the transport algebra.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Topology
open scoped BigOperators ContDiff InnerProductSpace

namespace RieszChaos.ProofsB.S10Corrected
namespace M7Infra

open RieszChaos
open RieszChaos.ProofsB.S10

/-- Velocity of an integral update is the initial velocity plus the integral
of the forcing. -/
lemma integralUpdate_velocity_eq (rhs : ℝ → Pos) (z0 : Phase) (u : ℝ) :
    velocity (integralUpdate rhs z0 u) =
      velocity z0 + ∫ r in (0 : ℝ)..u, rhs r := rfl

/-- Position of an integral update is the initial position plus the integral
of its velocity. -/
lemma integralUpdate_position_eq (rhs : ℝ → Pos) (z0 : Phase) (u : ℝ) :
    position (integralUpdate rhs z0 u) =
      position z0 + ∫ q in (0 : ℝ)..u, velocity (integralUpdate rhs z0 q) := rfl

/-- `mathcalTsGen` distributes over addition when both families carry
`TsRegular`. -/
lemma mathcalTsGen_add_of_regular {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α T : ℝ} {N : ℕ} {Z : Config N} {s u : ℝ}
    (huniq : UniqueDiffWithinAt ℝ (profileTimeInterval T) s)
    {A B : ℝ → ℝ → Config N → E}
    (hA : TsRegular T N s u Z A) (hB : TsRegular T N s u Z B) :
    mathcalTsGen α T N s u Z (fun σ r Z' => A σ r Z' + B σ r Z') =
      mathcalTsGen α T N s u Z A + mathcalTsGen α T N s u Z B :=
  mathcalTsGen_add huniq hA.mark hB.mark hA.sigma hB.sigma hA.offset hB.offset

/-- Velocity component of `mathcalTsGen` on an integral-update path:
`velocity 𝒯P = a_k - rhs(s,0) + ∫ 𝒯 rhs`.

This is the exact algebraic normal form consumed by the M7 background and
tested velocity identities. -/
theorem mathcalTsGen_integralUpdate_velocity_eq
    {α T : ℝ} {N : ℕ} {Z : Config N} {s u : ℝ} {k : Fin N}
    {rhs : ℝ → ℝ → Config N → Pos}
    (huniq : UniqueDiffWithinAt ℝ (profileTimeInterval T) s)
    (hGmark : ∀ j : Fin N, DifferentiableAt ℝ
      (fun z : Phase =>
        ∫ q in (0 : ℝ)..u, rhs s q (Function.update Z j z)) (Z j))
    (hDN : phaseNewtonGen α N Z
        (fun Z' => ∫ q in (0 : ℝ)..u, rhs s q Z') =
      ∫ q in (0 : ℝ)..u, phaseNewtonGen α N Z (rhs s q))
    (hDNint : IntervalIntegrable
      (fun q => phaseNewtonGen α N Z (rhs s q)) volume (0 : ℝ) u)
    (hσ : HasDerivWithinAt (fun σ => ∫ q in (0 : ℝ)..u, rhs σ q Z)
      (∫ q in (0 : ℝ)..u,
        derivWithin (fun σ' => rhs σ' q Z) (profileTimeInterval T) s)
      (profileTimeInterval T) s)
    (hσint : IntervalIntegrable
      (fun q => derivWithin (fun σ' => rhs σ' q Z)
        (profileTimeInterval T) s) volume (0 : ℝ) u)
    (huFTC : HasDerivAt (fun v => ∫ q in (0 : ℝ)..v, rhs s q Z)
      (rhs s u Z) u)
    (hrderiv : ∀ r ∈ Set.uIcc (0 : ℝ) u,
      HasDerivAt (fun r' => rhs s r' Z)
        (deriv (fun r' => rhs s r' Z) r) r)
    (hrint : IntervalIntegrable
      (fun r => deriv (fun r' => rhs s r' Z) r) volume (0 : ℝ) u)
    (hP : TsRegular T N s u Z (fun σ r Z' =>
      integralUpdate (fun q => rhs σ q Z') (Z' k) r)) :
    velocity (mathcalTsGen α T N s u Z (fun σ r Z' =>
        integralUpdate (fun q => rhs σ q Z') (Z' k) r)) =
      newtonAccel α N Z k - rhs s 0 Z +
        ∫ q in (0 : ℝ)..u, mathcalTsGen α T N s q Z rhs := by
  let P : ℝ → ℝ → Config N → Phase := fun σ r Z' =>
    integralUpdate (fun q => rhs σ q Z') (Z' k) r
  let G : ℝ → ℝ → Config N → Pos := fun σ r Z' =>
    ∫ q in (0 : ℝ)..r, rhs σ q Z'
  let C : ℝ → ℝ → Config N → Pos := fun _ _ Z' => velocity (Z' k)
  have hG : TsRegular T N s u Z G := by
    refine ⟨hGmark, ?_, ?_⟩
    · have heq : derivWithin (fun σ => ∫ q in (0 : ℝ)..u, rhs σ q Z)
          (profileTimeInterval T) s =
          ∫ q in (0 : ℝ)..u,
            derivWithin (fun σ' => rhs σ' q Z) (profileTimeInterval T) s :=
        hσ.derivWithin huniq
      rw [heq]
      exact hσ
    · have heq : deriv (fun r => ∫ q in (0 : ℝ)..r, rhs s q Z) u = rhs s u Z :=
        huFTC.deriv
      rw [heq]
      exact huFTC
  have hC : TsRegular T N s u Z C := TsRegular.mark_velocity_fun huniq k
  have hGcomm := mathcalTsGen_integral_comm (α := α) (T := T) (N := N)
    (s := s) (u := u) (Z := Z) (g := rhs)
    huniq hDN hDNint hσ hσint huFTC hrderiv hrint
  have hvelP : velocity (mathcalTsGen α T N s u Z P) =
      mathcalTsGen α T N s u Z (fun σ r Z' => velocity (P σ r Z')) := by
    have h := velocity_mathcalTsGen (α := α) (T := T) (N := N)
      (s := s) (u := u) (Z := Z) (A := P) huniq hP.mark hP.sigma hP.offset
    exact h.symm
  rw [hvelP]
  have hVeq : (fun σ r Z' => velocity (P σ r Z')) =
      fun σ r Z' => C σ r Z' + G σ r Z' := by
    funext σ r Z'
    dsimp [P, C, G]
    exact integralUpdate_velocity_eq (fun q => rhs σ q Z') (Z' k) r
  rw [hVeq]
  have hsum := mathcalTsGen_add_of_regular (α := α) (T := T) (N := N)
    (s := s) (u := u) (Z := Z) huniq (A := C) (B := G) hC hG
  rw [hsum]
  have hCval : mathcalTsGen α T N s u Z C = newtonAccel α N Z k := by
    have h := mathcalTsGen_of_const_fn (α := α) (T := T) (N := N) (Z := Z)
      (s := s) (u := u) (c := fun Z' : Config N => velocity (Z' k)) huniq
    dsimp [C]
    rw [h, phaseNewtonGen_mark_velocity]
  rw [hCval, hGcomm]
  abel

/-- Position component of `mathcalTsGen` on an integral-update path:
`position 𝒯P = ∫ velocity (𝒯P)` on `[0,u]`.

The hypotheses are the second-layer commutation data for the velocity field
`V σ r Z' = velocity (P σ r Z')`. -/
theorem mathcalTsGen_integralUpdate_position_eq
    {α T : ℝ} {N : ℕ} {Z : Config N} {s u : ℝ} {k : Fin N}
    {rhs : ℝ → ℝ → Config N → Pos}
    (huniq : UniqueDiffWithinAt ℝ (profileTimeInterval T) s)
    (hu0 : 0 ≤ u)
    (hPall : ∀ v ∈ Set.Icc (0 : ℝ) u,
      TsRegular T N s v Z (fun σ r Z' =>
        integralUpdate (fun q => rhs σ q Z') (Z' k) r))
    (hVintmark : ∀ j : Fin N, DifferentiableAt ℝ
      (fun z : Phase => ∫ q in (0 : ℝ)..u,
        velocity (integralUpdate (fun p => rhs s p (Function.update Z j z))
          ((Function.update Z j z) k) q)) (Z j))
    (hVDN : phaseNewtonGen α N Z
        (fun Z' => ∫ q in (0 : ℝ)..u,
          velocity (integralUpdate (fun p => rhs s p Z') (Z' k) q)) =
      ∫ q in (0 : ℝ)..u, phaseNewtonGen α N Z
        (fun Z' => velocity (integralUpdate (fun p => rhs s p Z') (Z' k) q)))
    (hVDNint : IntervalIntegrable
      (fun q => phaseNewtonGen α N Z
        (fun Z' => velocity (integralUpdate (fun p => rhs s p Z') (Z' k) q)))
      volume (0 : ℝ) u)
    (hVσ : HasDerivWithinAt
        (fun σ => ∫ q in (0 : ℝ)..u,
          velocity (integralUpdate (fun p => rhs σ p Z) (Z k) q))
        (∫ q in (0 : ℝ)..u, derivWithin
          (fun σ' => velocity (integralUpdate (fun p => rhs σ' p Z) (Z k) q))
          (profileTimeInterval T) s) (profileTimeInterval T) s)
    (hVσint : IntervalIntegrable
      (fun q => derivWithin
        (fun σ' => velocity (integralUpdate (fun p => rhs σ' p Z) (Z k) q))
        (profileTimeInterval T) s) volume (0 : ℝ) u)
    (hVFTC : HasDerivAt
        (fun v => ∫ q in (0 : ℝ)..v,
          velocity (integralUpdate (fun p => rhs s p Z) (Z k) q))
        (velocity (integralUpdate (fun p => rhs s p Z) (Z k) u)) u)
    (hVrderiv : ∀ r ∈ Set.uIcc (0 : ℝ) u,
      HasDerivAt (fun r' => velocity (integralUpdate (fun p => rhs s p Z) (Z k) r'))
        (deriv (fun r' => velocity (integralUpdate (fun p => rhs s p Z) (Z k) r')) r) r)
    (hVrint : IntervalIntegrable
      (fun r => deriv (fun r' =>
        velocity (integralUpdate (fun p => rhs s p Z) (Z k) r')) r)
      volume (0 : ℝ) u) :
    position (mathcalTsGen α T N s u Z (fun σ r Z' =>
        integralUpdate (fun q => rhs σ q Z') (Z' k) r)) =
      ∫ r in (0 : ℝ)..u, velocity (mathcalTsGen α T N s r Z (fun σ r Z' =>
        integralUpdate (fun q => rhs σ q Z') (Z' k) r)) := by
  let P : ℝ → ℝ → Config N → Phase := fun σ r Z' =>
    integralUpdate (fun q => rhs σ q Z') (Z' k) r
  let V : ℝ → ℝ → Config N → Pos := fun σ r Z' => velocity (P σ r Z')
  let G : ℝ → ℝ → Config N → Pos := fun σ r Z' =>
    ∫ q in (0 : ℝ)..r, V σ q Z'
  let C : ℝ → ℝ → Config N → Pos := fun _ _ Z' => position (Z' k)
  -- regularity at upper endpoint
  have hP_u : TsRegular T N s u Z P := hPall u ⟨hu0, le_rfl⟩
  -- integral family G regularity at (s,u)
  have hGmark : ∀ j : Fin N, DifferentiableAt ℝ
      (fun z : Phase => (∫ q in (0 : ℝ)..u, V s q (Function.update Z j z)))
      (Z j) := by
    intro j
    simpa [V, P, Function.update_apply] using hVintmark j
  have hG : TsRegular T N s u Z G := by
    refine ⟨hGmark, ?_, ?_⟩
    · have heq : derivWithin (fun σ => ∫ q in (0 : ℝ)..u, V σ q Z)
          (profileTimeInterval T) s =
          ∫ q in (0 : ℝ)..u,
            derivWithin (fun σ' => V σ' q Z) (profileTimeInterval T) s :=
        hVσ.derivWithin huniq
      rw [heq]
      exact hVσ
    · have heq : deriv (fun r => ∫ q in (0 : ℝ)..r, V s q Z) u = V s u Z :=
        hVFTC.deriv
      rw [heq]
      exact hVFTC
  have hC : TsRegular T N s u Z C := TsRegular.mark_position_fun huniq k
  -- transport commutation on V
  have hGcomm := mathcalTsGen_integral_comm (α := α) (T := T) (N := N)
    (s := s) (u := u) (Z := Z) (g := V)
    huniq hVDN hVDNint hVσ hVσint hVFTC hVrderiv hVrint
  -- position of P is C + G
  have hXeq : (fun σ r Z' => position (P σ r Z')) =
      fun σ r Z' => C σ r Z' + G σ r Z' := by
    funext σ r Z'
    dsimp [P, C, G, V]
    exact integralUpdate_position_eq (fun q => rhs σ q Z') (Z' k) r
  -- compare position mathcalTsGen P with mathcalTsGen of its position component
  have hposP : position (mathcalTsGen α T N s u Z P) =
      mathcalTsGen α T N s u Z (fun σ r Z' => position (P σ r Z')) := by
    have h := position_mathcalTsGen (α := α) (T := T) (N := N)
      (s := s) (u := u) (Z := Z) (A := P) huniq hP_u.mark hP_u.sigma hP_u.offset
    exact h.symm
  rw [hposP, hXeq]
  have hsum := mathcalTsGen_add_of_regular (α := α) (T := T) (N := N)
    (s := s) (u := u) (Z := Z) huniq (A := C) (B := G) hC hG
  rw [hsum]
  have hCval : mathcalTsGen α T N s u Z C = velocity (Z k) := by
    have h := mathcalTsGen_of_const_fn (α := α) (T := T) (N := N) (Z := Z)
      (s := s) (u := u) (c := fun Z' : Config N => position (Z' k)) huniq
    dsimp [C]
    rw [h, phaseNewtonGen_mark_position]
  rw [hCval, hGcomm]
  -- identify each endpoint `𝒯 V` with the velocity of `𝒯 P`
  have hVpoint : ∀ r ∈ Set.Icc (0 : ℝ) u,
      mathcalTsGen α T N s r Z V =
        velocity (mathcalTsGen α T N s r Z P) := by
    intro r hr
    have hPr : TsRegular T N s r Z P := hPall r hr
    have h := velocity_mathcalTsGen (α := α) (T := T) (N := N)
      (s := s) (u := r) (Z := Z) (A := P) huniq hPr.mark hPr.sigma hPr.offset
    exact h
  have hV0 : V s 0 Z = velocity (Z k) := by
    dsimp [V, P]
    rw [integralUpdate_zero]
  rw [show (∫ r in (0 : ℝ)..u, mathcalTsGen α T N s r Z V) =
      ∫ r in (0 : ℝ)..u, velocity (mathcalTsGen α T N s r Z P) from by
    refine intervalIntegral.integral_congr ?_
    intro r hr
    rw [Set.uIcc_of_le hu0] at hr
    exact hVpoint r hr]
  rw [hV0]
  abel


lemma mathcalTsGen_sub_of_regular {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α T : ℝ} {N : ℕ} {Z : Config N} {s u : ℝ}
    (huniq : UniqueDiffWithinAt ℝ (profileTimeInterval T) s)
    {A B : ℝ → ℝ → Config N → E}
    (hA : TsRegular T N s u Z A) (hB : TsRegular T N s u Z B) :
    mathcalTsGen α T N s u Z (fun σ r Z' => A σ r Z' - B σ r Z') =
      mathcalTsGen α T N s u Z A - mathcalTsGen α T N s u Z B :=
  mathcalTsGen_sub huniq hA.mark hB.mark hA.sigma hB.sigma hA.offset hB.offset

lemma mathcalTsGen_const_smul_of_regular {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α T : ℝ} {N : ℕ} {Z : Config N} {s u : ℝ}
    (huniq : UniqueDiffWithinAt ℝ (profileTimeInterval T) s) (c : ℝ)
    {A : ℝ → ℝ → Config N → E} (hA : TsRegular T N s u Z A) :
    mathcalTsGen α T N s u Z (fun σ r Z' => c • A σ r Z') =
      c • mathcalTsGen α T N s u Z A :=
  mathcalTsGen_const_smul c huniq hA.mark hA.sigma hA.offset

lemma mathcalTsGen_finset_sum_of_regular {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α T : ℝ} {N : ℕ} {Z : Config N} {s u : ℝ} {ι : Type*}
    (huniq : UniqueDiffWithinAt ℝ (profileTimeInterval T) s)
    (S : Finset ι) {F : ι → ℝ → ℝ → Config N → E}
    (hF : ∀ i ∈ S, TsRegular T N s u Z (F i)) :
    mathcalTsGen α T N s u Z (fun σ r Z' => ∑ i ∈ S, F i σ r Z') =
      ∑ i ∈ S, mathcalTsGen α T N s u Z (F i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      have h0 := mathcalTsGen_of_const_fn (α := α) (T := T) (N := N) (Z := Z)
        (s := s) (u := u) (c := fun _ : Config N => (0 : E)) huniq
      have hzero : phaseNewtonGen α N Z (fun _ : Config N => (0 : E)) = 0 := by
        unfold phaseNewtonGen
        simp
      have hfun : (fun σ r Z' => ∑ i ∈ (∅ : Finset ι), F i σ r Z') =
          fun _ _ Z' => (fun _ : Config N => (0 : E)) Z' := by
        funext σ r Z'; simp
      rw [hfun, h0, hzero]
      simp
  | insert a S ha ih =>
      have haF : TsRegular T N s u Z (F a) :=
        hF a (Finset.mem_insert_self a S)
      have hSF : ∀ i ∈ S, TsRegular T N s u Z (F i) :=
        fun i hi => hF i (Finset.mem_insert_of_mem hi)
      have hsum := ih hSF
      have hsumreg := TsRegular.finset_sum (T := T) (N := N) (s := s) (u := u) (Z := Z)
        (E := E) huniq S hSF
      have hfun : (fun σ r Z' => ∑ i ∈ insert a S, F i σ r Z') =
          fun σ r Z' => F a σ r Z' + ∑ i ∈ S, F i σ r Z' := by
        funext σ r Z'
        exact Finset.sum_insert ha
      rw [hfun, mathcalTsGen_add_of_regular (T := T) (N := N) (s := s) (u := u)
        (Z := Z) (α := α) huniq haF hsumreg, hsum]
      rw [Finset.sum_insert ha]

lemma mathcalTsGen_comp_sub_of_regular {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α T : ℝ} {N : ℕ} {Z : Config N} {s u : ℝ}
    {Q : Phase → E} {A B : ℝ → ℝ → Config N → Phase}
    (huniq : UniqueDiffWithinAt ℝ (profileTimeInterval T) s)
    (hQ : DifferentiableAt ℝ Q (A s u Z - B s u Z))
    (hA : TsRegular T N s u Z A) (hB : TsRegular T N s u Z B) :
    mathcalTsGen α T N s u Z (fun σ r Z' => Q (A σ r Z' - B σ r Z')) =
      fderiv ℝ Q (A s u Z - B s u Z)
        (mathcalTsGen α T N s u Z A - mathcalTsGen α T N s u Z B) := by
  have hD : TsRegular T N s u Z (fun σ r Z' => A σ r Z' - B σ r Z') :=
    hA.sub huniq hB
  have hcomp := mathcalTsGen_comp (α := α) (T := T) (N := N) (s := s) (u := u) (Z := Z)
    (A := fun σ r Z' => A σ r Z' - B σ r Z') (Q := Q) huniq hQ
    hD.mark hD.sigma hD.offset
  rw [hcomp, mathcalTsGen_sub_of_regular huniq hA hB]


/-- `mathcalTsGen` of a finite sum of a differentiable map `Q` applied to
relative path differences.  This is the formal chain-rule normal form for
the background and tested forcing terms. -/
lemma mathcalTsGen_predictionQ_finset_sum
    {α T : ℝ} {N : ℕ} {Z : Config N} {s u : ℝ} {ι : Type*}
    (S : Finset ι) {Q : Phase → Pos}
    {A B : ι → ℝ → ℝ → Config N → Phase}
    (huniq : UniqueDiffWithinAt ℝ (profileTimeInterval T) s)
    (hQ : ∀ i ∈ S, DifferentiableAt ℝ Q (A i s u Z - B i s u Z))
    (hA : ∀ i ∈ S, TsRegular T N s u Z (A i))
    (hB : ∀ i ∈ S, TsRegular T N s u Z (B i)) :
    mathcalTsGen α T N s u Z
        (fun σ r Z' => ∑ i ∈ S, Q (A i σ r Z' - B i σ r Z')) =
      ∑ i ∈ S, fderiv ℝ Q (A i s u Z - B i s u Z)
        (mathcalTsGen α T N s u Z (A i) - mathcalTsGen α T N s u Z (B i)) := by
  classical
  have hreg : ∀ i ∈ S, TsRegular T N s u Z
      (fun σ r Z' => Q (A i σ r Z' - B i σ r Z')) := by
    intro i hi
    have hD : TsRegular T N s u Z (fun σ r Z' => A i σ r Z' - B i σ r Z') :=
      (hA i hi).sub huniq (hB i hi)
    exact TsRegular.comp (T := T) (N := N) (s := s) (u := u) (Z := Z)
      (E := Phase) (F := Pos) huniq (hQ i hi) hD
  have hsum := mathcalTsGen_finset_sum_of_regular (α := α) (T := T) (N := N)
    (Z := Z) (s := s) (u := u) huniq S hreg
  rw [hsum]
  refine Finset.sum_congr rfl ?_
  intro i hi
  exact mathcalTsGen_comp_sub_of_regular (T := T) (N := N) (Z := Z)
    (s := s) (u := u) (α := α) huniq (hQ i hi) (hA i hi) (hB i hi)

/-- Scalar-multiplied version of `mathcalTsGen_predictionQ_finset_sum`,
matching the `(1/N) • ∑` forcing in `backgroundPath` and `testedPath`. -/
lemma mathcalTsGen_predictionQ_scaled_finset_sum
    {α T : ℝ} {N : ℕ} {Z : Config N} {s u : ℝ} {ι : Type*}
    (c : ℝ) (S : Finset ι) {Q : Phase → Pos}
    {A B : ι → ℝ → ℝ → Config N → Phase}
    (huniq : UniqueDiffWithinAt ℝ (profileTimeInterval T) s)
    (hQ : ∀ i ∈ S, DifferentiableAt ℝ Q (A i s u Z - B i s u Z))
    (hA : ∀ i ∈ S, TsRegular T N s u Z (A i))
    (hB : ∀ i ∈ S, TsRegular T N s u Z (B i)) :
    mathcalTsGen α T N s u Z
        (fun σ r Z' => c • ∑ i ∈ S, Q (A i σ r Z' - B i σ r Z')) =
      c • ∑ i ∈ S, fderiv ℝ Q (A i s u Z - B i s u Z)
        (mathcalTsGen α T N s u Z (A i) - mathcalTsGen α T N s u Z (B i)) := by
  classical
  have hreg : ∀ i ∈ S, TsRegular T N s u Z
      (fun σ r Z' => Q (A i σ r Z' - B i σ r Z')) := by
    intro i hi
    have hD : TsRegular T N s u Z (fun σ r Z' => A i σ r Z' - B i σ r Z') :=
      (hA i hi).sub huniq (hB i hi)
    exact TsRegular.comp (T := T) (N := N) (s := s) (u := u) (Z := Z)
      (E := Phase) (F := Pos) huniq (hQ i hi) hD
  have hsumreg : TsRegular T N s u Z
      (fun σ r Z' => ∑ i ∈ S, Q (A i σ r Z' - B i σ r Z')) :=
    TsRegular.finset_sum (T := T) (N := N) (s := s) (u := u) (Z := Z)
      (E := Pos) huniq S hreg
  rw [mathcalTsGen_const_smul_of_regular (α := α) (T := T) (N := N)
    (Z := Z) (s := s) (u := u) huniq c hsumreg]
  rw [mathcalTsGen_predictionQ_finset_sum (T := T) (N := N) (Z := Z)
    (s := s) (u := u) (α := α) S huniq hQ hA hB]

end M7Infra
end RieszChaos.ProofsB.S10Corrected
