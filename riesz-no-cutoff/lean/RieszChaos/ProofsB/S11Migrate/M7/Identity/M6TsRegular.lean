module

public import RieszChaos.ProofsB.S10.Corrected.Commutation
public import RieszChaos.ProofsB.S5.Variation.S5InitialVariation

/-!
Reusable regularity bundles for families entering `mathcalTsGen`.

`TsRegular` bundles the mark differentiability, the base-time within-interval
differentiability, and the offset differentiability needed to form
`mathcalTsGen`.  It is closed under linear operations and post-composition
with continuous linear maps, so instantiations for concrete paths can focus
only on proving the three differentiability facts once.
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

/-- Bundled differentiability for a family `A : ℝ → ℝ → Config N → E` at
`(s,u,Z)`: mark differentiability, base-time derivative within
`profileTimeInterval T`, and offset derivative. -/
structure TsRegular {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℝ) (N : ℕ) (s u : ℝ) (Z : Config N)
    (A : ℝ → ℝ → Config N → E) : Prop where
  mark : ∀ k : Fin N,
    DifferentiableAt ℝ (fun z : Phase => A s u (Function.update Z k z)) (Z k)
  sigma : HasDerivWithinAt (fun σ => A σ u Z)
    (derivWithin (fun σ => A σ u Z) (profileTimeInterval T) s)
    (profileTimeInterval T) s
  offset : HasDerivAt (fun r => A s r Z)
    (deriv (fun r => A s r Z) u) u

section Operations

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {T : ℝ} {N : ℕ} {s u : ℝ} {Z : Config N}

lemma TsRegular.zero (T : ℝ) (N : ℕ) (s u : ℝ) (Z : Config N) :
    TsRegular (E := E) T N s u Z (fun _ _ _ => 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k
    exact differentiableAt_const (0 : E)
  · have h := hasDerivWithinAt_const s (profileTimeInterval T) (0 : E)
    simpa using h
  · have h := hasDerivAt_const u (0 : E)
    simpa using h

lemma TsRegular.of_const (huniq : UniqueDiffWithinAt ℝ (profileTimeInterval T) s)
    {c : Config N → E}
    (hc : ∀ k : Fin N,
      DifferentiableAt ℝ (fun z : Phase => c (Function.update Z k z)) (Z k)) :
    TsRegular T N s u Z (fun _ _ Z' => c Z') := by
  refine ⟨?_, ?_, ?_⟩
  · intro k
    exact hc k
  · have hconst := hasDerivWithinAt_const s (profileTimeInterval T) (c Z)
    have heq : derivWithin (fun _ : ℝ => c Z) (profileTimeInterval T) s = 0 :=
      hconst.derivWithin huniq
    rw [heq]
    exact hconst
  · have hconst := hasDerivAt_const u (c Z)
    have heq : deriv (fun _ : ℝ => c Z) u = 0 := hconst.deriv
    rw [heq]
    exact hconst

lemma TsRegular.add (huniq : UniqueDiffWithinAt ℝ (profileTimeInterval T) s)
    {A B : ℝ → ℝ → Config N → E}
    (hA : TsRegular T N s u Z A) (hB : TsRegular T N s u Z B) :
    TsRegular T N s u Z (fun σ r Z' => A σ r Z' + B σ r Z') := by
  refine ⟨?_, ?_, ?_⟩
  · intro k
    exact (hA.mark k).add (hB.mark k)
  · have h := hA.sigma.add hB.sigma
    have heq : derivWithin (fun σ => A σ u Z + B σ u Z)
        (profileTimeInterval T) s =
        derivWithin (fun σ => A σ u Z) (profileTimeInterval T) s +
          derivWithin (fun σ => B σ u Z) (profileTimeInterval T) s :=
      h.derivWithin huniq
    rw [heq]
    exact h
  · have h := hA.offset.add hB.offset
    have heq : deriv (fun r => A s r Z + B s r Z) u =
        deriv (fun r => A s r Z) u + deriv (fun r => B s r Z) u := h.deriv
    rw [heq]
    exact h

lemma TsRegular.neg (huniq : UniqueDiffWithinAt ℝ (profileTimeInterval T) s)
    {A : ℝ → ℝ → Config N → E} (hA : TsRegular T N s u Z A) :
    TsRegular T N s u Z (fun σ r Z' => -A σ r Z') := by
  refine ⟨?_, ?_, ?_⟩
  · intro k
    exact (hA.mark k).neg
  · have h := hA.sigma.neg
    have heq : derivWithin (fun σ => -A σ u Z) (profileTimeInterval T) s =
        -derivWithin (fun σ => A σ u Z) (profileTimeInterval T) s :=
      h.derivWithin huniq
    rw [heq]
    exact h
  · have h := hA.offset.neg
    have heq : deriv (fun r => -A s r Z) u = -deriv (fun r => A s r Z) u := h.deriv
    rw [heq]
    exact h

lemma TsRegular.sub (huniq : UniqueDiffWithinAt ℝ (profileTimeInterval T) s)
    {A B : ℝ → ℝ → Config N → E}
    (hA : TsRegular T N s u Z A) (hB : TsRegular T N s u Z B) :
    TsRegular T N s u Z (fun σ r Z' => A σ r Z' - B σ r Z') := by
  have h := hA.add huniq (TsRegular.neg huniq hB)
  simpa [sub_eq_add_neg] using h

lemma TsRegular.const_smul (huniq : UniqueDiffWithinAt ℝ (profileTimeInterval T) s)
    (c : ℝ) {A : ℝ → ℝ → Config N → E} (hA : TsRegular T N s u Z A) :
    TsRegular T N s u Z (fun σ r Z' => c • A σ r Z') := by
  refine ⟨?_, ?_, ?_⟩
  · intro k
    exact (hA.mark k).const_smul c
  · have h := hA.sigma.const_smul c
    have heq : derivWithin (fun σ => c • A σ u Z) (profileTimeInterval T) s =
        c • derivWithin (fun σ => A σ u Z) (profileTimeInterval T) s :=
      h.derivWithin huniq
    rw [heq]
    exact h
  · have h := hA.offset.const_smul c
    have heq : deriv (fun r => c • A s r Z) u =
        c • deriv (fun r => A s r Z) u := h.deriv
    rw [heq]
    exact h

lemma TsRegular.comp_clm (huniq : UniqueDiffWithinAt ℝ (profileTimeInterval T) s)
    (L : E →L[ℝ] F) {A : ℝ → ℝ → Config N → E}
    (hA : TsRegular T N s u Z A) :
    TsRegular T N s u Z (fun σ r Z' => L (A σ r Z')) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k
    exact L.differentiableAt.comp (Z k) (hA.mark k)
  · have hL : HasFDerivAt L L (A s u Z) := L.hasFDerivAt
    have h := hL.comp_hasDerivWithinAt s hA.sigma
    have heq : derivWithin (fun σ => L (A σ u Z)) (profileTimeInterval T) s =
        L (derivWithin (fun σ => A σ u Z) (profileTimeInterval T) s) :=
      h.derivWithin huniq
    rw [heq]
    exact h
  · have hL : HasFDerivAt L L (A s u Z) := L.hasFDerivAt
    have h := hL.comp_hasDerivAt u hA.offset
    have heq : deriv (fun r => L (A s r Z)) u =
        L (deriv (fun r => A s r Z) u) := h.deriv
    rw [heq]
    exact h

lemma TsRegular.comp (huniq : UniqueDiffWithinAt ℝ (profileTimeInterval T) s)
    {A : ℝ → ℝ → Config N → E} {Q : E → F}
    (hQ : DifferentiableAt ℝ Q (A s u Z)) (hA : TsRegular T N s u Z A) :
    TsRegular T N s u Z (fun σ r Z' => Q (A σ r Z')) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k
    have hupd : Function.update Z k (Z k) = Z := by
      funext j
      by_cases hj : j = k
      · subst hj; simp
      · simp [Function.update, hj]
    have hQ' : DifferentiableAt ℝ Q
        (A s u (Function.update Z k (Z k))) := by
      simpa [hupd] using hQ
    exact hQ'.comp (Z k) (hA.mark k)
  · have h := hQ.hasFDerivAt.comp_hasDerivWithinAt s hA.sigma
    have heq : derivWithin (fun σ => Q (A σ u Z)) (profileTimeInterval T) s =
        fderiv ℝ Q (A s u Z)
          (derivWithin (fun σ => A σ u Z) (profileTimeInterval T) s) :=
      h.derivWithin huniq
    rw [heq]
    exact h
  · have h := hQ.hasFDerivAt.comp_hasDerivAt u hA.offset
    have heq : deriv (fun r => Q (A s r Z)) u =
        fderiv ℝ Q (A s u Z) (deriv (fun r => A s r Z) u) := h.deriv
    rw [heq]
    exact h

lemma TsRegular.finset_sum (huniq : UniqueDiffWithinAt ℝ (profileTimeInterval T) s)
    {ι : Type*} (S : Finset ι) {A : ι → ℝ → ℝ → Config N → E}
    (hA : ∀ i ∈ S, TsRegular T N s u Z (A i)) :
    TsRegular T N s u Z (fun σ r Z' => ∑ i ∈ S, A i σ r Z') := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      have h : (fun σ r Z' => ∑ i ∈ (∅ : Finset ι), A i σ r Z') =
          fun _ _ _ => (0 : E) := by
        funext σ r Z'; simp
      rw [h]
      exact TsRegular.zero T N s u Z
  | insert a S ha ih =>
      have haA : TsRegular T N s u Z (A a) :=
        hA a (Finset.mem_insert_self a S)
      have hSA : ∀ i ∈ S, TsRegular T N s u Z (A i) :=
        fun i hi => hA i (Finset.mem_insert_of_mem hi)
      have hsum := ih hSA
      have hadd := haA.add huniq hsum
      have hfun : (fun σ r Z' => ∑ i ∈ insert a S, A i σ r Z') =
          fun σ r Z' => A a σ r Z' + ∑ i ∈ S, A i σ r Z' := by
        funext σ r Z'
        exact Finset.sum_insert ha
      rw [hfun]
      exact hadd

end Operations

section MarkValues

variable {α : ℝ} {N : ℕ} {Z : Config N} {T : ℝ} {s u : ℝ}

/-- The Newton mark derivative of the velocity projection of a single mark. -/
lemma phaseNewtonGen_mark_velocity (k : Fin N) :
    phaseNewtonGen α N Z (fun Z' : Config N => velocity (Z' k)) =
      newtonAccel α N Z k := by
  classical
  unfold phaseNewtonGen
  rw [Finset.sum_eq_single k]
  · have hfun : (fun z : Phase => velocity ((Function.update Z k z) k)) =
        fun z : Phase => velocity z := by
      funext z
      simp
    have hder : HasFDerivAt (fun z : Phase => velocity z)
        (ContinuousLinearMap.snd ℝ Pos Pos : Phase →L[ℝ] Pos) (Z k) :=
      hasFDerivAt_snd
    have hfd : fderiv ℝ (fun z : Phase => velocity ((Function.update Z k z) k)) (Z k) =
        ContinuousLinearMap.snd ℝ Pos Pos := by
      rw [hfun]
      exact hder.fderiv
    rw [hfd]
    rfl
  · intro l _ hl
    have hconst : (fun z : Phase => velocity ((Function.update Z l z) k)) =
        fun _ => velocity (Z k) := by
      funext z
      rw [Function.update_of_ne (Ne.symm hl)]
    simp [hconst]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

/-- The Newton mark derivative of the position projection of a single mark. -/
lemma phaseNewtonGen_mark_position (k : Fin N) :
    phaseNewtonGen α N Z (fun Z' : Config N => position (Z' k)) =
      velocity (Z k) := by
  classical
  unfold phaseNewtonGen
  rw [Finset.sum_eq_single k]
  · have hfun : (fun z : Phase => position ((Function.update Z k z) k)) =
        fun z : Phase => position z := by
      funext z
      simp
    have hder : HasFDerivAt (fun z : Phase => position z)
        (ContinuousLinearMap.fst ℝ Pos Pos : Phase →L[ℝ] Pos) (Z k) :=
      hasFDerivAt_fst
    have hfd : fderiv ℝ (fun z : Phase => position ((Function.update Z k z) k)) (Z k) =
        ContinuousLinearMap.fst ℝ Pos Pos := by
      rw [hfun]
      exact hder.fderiv
    rw [hfd]
    rfl
  · intro l _ hl
    have hconst : (fun z : Phase => position ((Function.update Z l z) k)) =
        fun _ => position (Z k) := by
      funext z
      rw [Function.update_of_ne (Ne.symm hl)]
    simp [hconst]
  · intro hk
    exact absurd (Finset.mem_univ k) hk


lemma TsRegular.mark_velocity_fun (huniq : UniqueDiffWithinAt ℝ (profileTimeInterval T) s)
    (k : Fin N) :
    TsRegular (E := Pos) T N s u Z
      (fun (_ : ℝ) (_ : ℝ) (Z' : Config N) => velocity (Z' k)) := by
  refine TsRegular.of_const (c := fun Z' : Config N => velocity (Z' k)) huniq ?_
  intro j
  by_cases hjk : j = k
  · subst j
    have hfun : (fun z : Phase => velocity ((Function.update Z k z) k)) =
        fun z : Phase => velocity z := by
      funext z
      simp
    rw [hfun]
    exact hasFDerivAt_snd.differentiableAt
  · have hconst : (fun z : Phase => velocity ((Function.update Z j z) k)) =
        fun _ => velocity (Z k) := by
      funext z
      rw [Function.update_of_ne (Ne.symm hjk)]
    rw [hconst]
    exact differentiableAt_const _

lemma TsRegular.mark_position_fun (huniq : UniqueDiffWithinAt ℝ (profileTimeInterval T) s)
    (k : Fin N) :
    TsRegular (E := Pos) T N s u Z
      (fun (_ : ℝ) (_ : ℝ) (Z' : Config N) => position (Z' k)) := by
  refine TsRegular.of_const (c := fun Z' : Config N => position (Z' k)) huniq ?_
  intro j
  by_cases hjk : j = k
  · subst j
    have hfun : (fun z : Phase => position ((Function.update Z k z) k)) =
        fun z : Phase => position z := by
      funext z
      simp
    rw [hfun]
    exact hasFDerivAt_fst.differentiableAt
  · have hconst : (fun z : Phase => position ((Function.update Z j z) k)) =
        fun _ => position (Z k) := by
      funext z
      rw [Function.update_of_ne (Ne.symm hjk)]
    rw [hconst]
    exact differentiableAt_const _

end MarkValues

end M7Infra
end RieszChaos.ProofsB.S10Corrected
