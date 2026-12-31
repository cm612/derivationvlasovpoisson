module

public import RieszChaos.ProofsB.S10.Corrected.Commutation

/-
Reusable linearity infrastructure for the corrected space-time operator
`mathcalTsGen` and the Newton mark derivative `phaseNewtonGen`.

These lemmas are independent of any M7 predicate: they only convert
differentiability of finitely many summands / scalar multiples into
linearity of `mathcalTsGen`.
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

section GeneralSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {α T : ℝ} {N : ℕ} {Z : Config N}

/-- Linearity of the Newton mark derivative in the summand. -/
lemma phaseNewtonGen_add
    {F G : Config N → E}
    (hF : ∀ k : Fin N,
      DifferentiableAt ℝ (fun z : Phase => F (Function.update Z k z)) (Z k))
    (hG : ∀ k : Fin N,
      DifferentiableAt ℝ (fun z : Phase => G (Function.update Z k z)) (Z k)) :
    phaseNewtonGen α N Z (fun Z' => F Z' + G Z') =
      phaseNewtonGen α N Z F + phaseNewtonGen α N Z G := by
  classical
  unfold phaseNewtonGen
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro k _
  change (fderiv ℝ ((fun z : Phase => F (Function.update Z k z)) +
      (fun z : Phase => G (Function.update Z k z))) (Z k))
        (velocity (Z k), newtonAccel α N Z k) =
    (fderiv ℝ (fun z : Phase => F (Function.update Z k z)) (Z k))
        (velocity (Z k), newtonAccel α N Z k) +
      (fderiv ℝ (fun z : Phase => G (Function.update Z k z)) (Z k))
        (velocity (Z k), newtonAccel α N Z k)
  exact congrArg (fun L : Phase →L[ℝ] E => L (velocity (Z k), newtonAccel α N Z k))
    (fderiv_add (hF k) (hG k))

lemma phaseNewtonGen_sub
    {F G : Config N → E}
    (hF : ∀ k : Fin N,
      DifferentiableAt ℝ (fun z : Phase => F (Function.update Z k z)) (Z k))
    (hG : ∀ k : Fin N,
      DifferentiableAt ℝ (fun z : Phase => G (Function.update Z k z)) (Z k)) :
    phaseNewtonGen α N Z (fun Z' => F Z' - G Z') =
      phaseNewtonGen α N Z F - phaseNewtonGen α N Z G := by
  classical
  unfold phaseNewtonGen
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro k _
  change (fderiv ℝ ((fun z : Phase => F (Function.update Z k z)) -
      (fun z : Phase => G (Function.update Z k z))) (Z k))
        (velocity (Z k), newtonAccel α N Z k) =
    (fderiv ℝ (fun z : Phase => F (Function.update Z k z)) (Z k))
        (velocity (Z k), newtonAccel α N Z k) -
      (fderiv ℝ (fun z : Phase => G (Function.update Z k z)) (Z k))
        (velocity (Z k), newtonAccel α N Z k)
  exact congrArg (fun L : Phase →L[ℝ] E => L (velocity (Z k), newtonAccel α N Z k))
    (fderiv_sub (hF k) (hG k))

lemma phaseNewtonGen_const_smul (c : ℝ) {F : Config N → E}
    (hF : ∀ k : Fin N,
      DifferentiableAt ℝ (fun z : Phase => F (Function.update Z k z)) (Z k)) :
    phaseNewtonGen α N Z (fun Z' => c • F Z') =
      c • phaseNewtonGen α N Z F := by
  classical
  unfold phaseNewtonGen
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl ?_
  intro k _
  change (fderiv ℝ (fun z : Phase => c • F (Function.update Z k z)) (Z k))
        (velocity (Z k), newtonAccel α N Z k) =
    c • (fderiv ℝ (fun z : Phase => F (Function.update Z k z)) (Z k))
        (velocity (Z k), newtonAccel α N Z k)
  exact congrArg (fun L : Phase →L[ℝ] E => L (velocity (Z k), newtonAccel α N Z k))
    (fderiv_const_smul (hF k) c)

/-- Linearity of `mathcalTsGen` under addition. -/
lemma mathcalTsGen_add
    {s u : ℝ} {F G : ℝ → ℝ → Config N → E}
    (huniq : UniqueDiffWithinAt ℝ (profileTimeInterval T) s)
    (hFmark : ∀ k : Fin N,
      DifferentiableAt ℝ (fun z : Phase => F s u (Function.update Z k z)) (Z k))
    (hGmark : ∀ k : Fin N,
      DifferentiableAt ℝ (fun z : Phase => G s u (Function.update Z k z)) (Z k))
    (hFσ : HasDerivWithinAt (fun σ => F σ u Z)
      (derivWithin (fun σ => F σ u Z) (profileTimeInterval T) s)
      (profileTimeInterval T) s)
    (hGσ : HasDerivWithinAt (fun σ => G σ u Z)
      (derivWithin (fun σ => G σ u Z) (profileTimeInterval T) s)
      (profileTimeInterval T) s)
    (hFr : HasDerivAt (fun r => F s r Z)
      (deriv (fun r => F s r Z) u) u)
    (hGr : HasDerivAt (fun r => G s r Z)
      (deriv (fun r => G s r Z) u) u) :
    mathcalTsGen α T N s u Z (fun σ r Z' => F σ r Z' + G σ r Z') =
      mathcalTsGen α T N s u Z F + mathcalTsGen α T N s u Z G := by
  have hmark := phaseNewtonGen_add (α := α) (N := N) (Z := Z)
    (F := F s u) (G := G s u) hFmark hGmark
  have hσsum : HasDerivWithinAt (fun σ => F σ u Z + G σ u Z)
      (derivWithin (fun σ => F σ u Z) (profileTimeInterval T) s +
        derivWithin (fun σ => G σ u Z) (profileTimeInterval T) s)
      (profileTimeInterval T) s := hFσ.add hGσ
  have hσeq : derivWithin (fun σ => F σ u Z + G σ u Z)
      (profileTimeInterval T) s =
      derivWithin (fun σ => F σ u Z) (profileTimeInterval T) s +
        derivWithin (fun σ => G σ u Z) (profileTimeInterval T) s :=
    hσsum.derivWithin huniq
  have hrsum : HasDerivAt (fun r => F s r Z + G s r Z)
      (deriv (fun r => F s r Z) u + deriv (fun r => G s r Z) u) u :=
    hFr.add hGr
  have hreq : deriv (fun r => F s r Z + G s r Z) u =
      deriv (fun r => F s r Z) u + deriv (fun r => G s r Z) u := hrsum.deriv
  unfold mathcalTsGen
  change phaseNewtonGen α N Z (fun Z' => F s u Z' + G s u Z') +
      derivWithin (fun σ => F σ u Z + G σ u Z) (profileTimeInterval T) s -
      deriv (fun r => F s r Z + G s r Z) u =
    (phaseNewtonGen α N Z (F s u) +
      derivWithin (fun σ => F σ u Z) (profileTimeInterval T) s -
      deriv (fun r => F s r Z) u) +
    (phaseNewtonGen α N Z (G s u) +
      derivWithin (fun σ => G σ u Z) (profileTimeInterval T) s -
      deriv (fun r => G s r Z) u)
  rw [hmark, hσeq, hreq]
  abel

/-- Linearity of `mathcalTsGen` under subtraction. -/
lemma mathcalTsGen_sub
    {s u : ℝ} {F G : ℝ → ℝ → Config N → E}
    (huniq : UniqueDiffWithinAt ℝ (profileTimeInterval T) s)
    (hFmark : ∀ k : Fin N,
      DifferentiableAt ℝ (fun z : Phase => F s u (Function.update Z k z)) (Z k))
    (hGmark : ∀ k : Fin N,
      DifferentiableAt ℝ (fun z : Phase => G s u (Function.update Z k z)) (Z k))
    (hFσ : HasDerivWithinAt (fun σ => F σ u Z)
      (derivWithin (fun σ => F σ u Z) (profileTimeInterval T) s)
      (profileTimeInterval T) s)
    (hGσ : HasDerivWithinAt (fun σ => G σ u Z)
      (derivWithin (fun σ => G σ u Z) (profileTimeInterval T) s)
      (profileTimeInterval T) s)
    (hFr : HasDerivAt (fun r => F s r Z)
      (deriv (fun r => F s r Z) u) u)
    (hGr : HasDerivAt (fun r => G s r Z)
      (deriv (fun r => G s r Z) u) u) :
    mathcalTsGen α T N s u Z (fun σ r Z' => F σ r Z' - G σ r Z') =
      mathcalTsGen α T N s u Z F - mathcalTsGen α T N s u Z G := by
  have hmark := phaseNewtonGen_sub (α := α) (N := N) (Z := Z)
    (F := F s u) (G := G s u) hFmark hGmark
  have hσsum : HasDerivWithinAt (fun σ => F σ u Z - G σ u Z)
      (derivWithin (fun σ => F σ u Z) (profileTimeInterval T) s -
        derivWithin (fun σ => G σ u Z) (profileTimeInterval T) s)
      (profileTimeInterval T) s := hFσ.sub hGσ
  have hσeq : derivWithin (fun σ => F σ u Z - G σ u Z)
      (profileTimeInterval T) s =
      derivWithin (fun σ => F σ u Z) (profileTimeInterval T) s -
        derivWithin (fun σ => G σ u Z) (profileTimeInterval T) s :=
    hσsum.derivWithin huniq
  have hrsum : HasDerivAt (fun r => F s r Z - G s r Z)
      (deriv (fun r => F s r Z) u - deriv (fun r => G s r Z) u) u :=
    hFr.sub hGr
  have hreq : deriv (fun r => F s r Z - G s r Z) u =
      deriv (fun r => F s r Z) u - deriv (fun r => G s r Z) u := hrsum.deriv
  unfold mathcalTsGen
  change phaseNewtonGen α N Z (fun Z' => F s u Z' - G s u Z') +
      derivWithin (fun σ => F σ u Z - G σ u Z) (profileTimeInterval T) s -
      deriv (fun r => F s r Z - G s r Z) u =
    (phaseNewtonGen α N Z (F s u) +
      derivWithin (fun σ => F σ u Z) (profileTimeInterval T) s -
      deriv (fun r => F s r Z) u) -
    (phaseNewtonGen α N Z (G s u) +
      derivWithin (fun σ => G σ u Z) (profileTimeInterval T) s -
      deriv (fun r => G s r Z) u)
  rw [hmark, hσeq, hreq]
  abel

/-- Linearity of `mathcalTsGen` under scalar multiplication. -/
lemma mathcalTsGen_const_smul (c : ℝ)
    {s u : ℝ} {F : ℝ → ℝ → Config N → E}
    (huniq : UniqueDiffWithinAt ℝ (profileTimeInterval T) s)
    (hFmark : ∀ k : Fin N,
      DifferentiableAt ℝ (fun z : Phase => F s u (Function.update Z k z)) (Z k))
    (hFσ : HasDerivWithinAt (fun σ => F σ u Z)
      (derivWithin (fun σ => F σ u Z) (profileTimeInterval T) s)
      (profileTimeInterval T) s)
    (hFr : HasDerivAt (fun r => F s r Z)
      (deriv (fun r => F s r Z) u) u) :
    mathcalTsGen α T N s u Z (fun σ r Z' => c • F σ r Z') =
      c • mathcalTsGen α T N s u Z F := by
  have hmark := phaseNewtonGen_const_smul (α := α) (N := N) (Z := Z) c hFmark
  have hσsum : HasDerivWithinAt (fun σ => c • F σ u Z)
      (c • derivWithin (fun σ => F σ u Z) (profileTimeInterval T) s)
      (profileTimeInterval T) s := hFσ.const_smul c
  have hσeq : derivWithin (fun σ => c • F σ u Z)
      (profileTimeInterval T) s =
      c • derivWithin (fun σ => F σ u Z) (profileTimeInterval T) s :=
    hσsum.derivWithin huniq
  have hrsum : HasDerivAt (fun r => c • F s r Z)
      (c • deriv (fun r => F s r Z) u) u := hFr.const_smul c
  have hreq : deriv (fun r => c • F s r Z) u =
      c • deriv (fun r => F s r Z) u := hrsum.deriv
  unfold mathcalTsGen
  change phaseNewtonGen α N Z (fun Z' => c • F s u Z') +
      derivWithin (fun σ => c • F σ u Z) (profileTimeInterval T) s -
      deriv (fun r => c • F s r Z) u =
    c • (phaseNewtonGen α N Z (F s u) +
      derivWithin (fun σ => F σ u Z) (profileTimeInterval T) s -
      deriv (fun r => F s r Z) u)
  rw [hmark, hσeq, hreq]
  simp only [smul_sub, smul_add]

/-- `mathcalTsGen` is unchanged when the family is replaced by one with the
same pointwise values on the relevant slices, and in particular its value is
constant along a family independent of `σ` and `r` with zero `σ,r`
derivatives. -/
lemma mathcalTsGen_of_const_fn (c : Config N → E)
    {s u : ℝ} (huniq : UniqueDiffWithinAt ℝ (profileTimeInterval T) s) :
    mathcalTsGen α T N s u Z (fun _ _ Z' => c Z') =
      phaseNewtonGen α N Z c := by
  have hσsum : HasDerivWithinAt (fun σ : ℝ => c Z) (0 : E)
      (profileTimeInterval T) s := hasDerivWithinAt_const s _ (c Z)
  have hσeq : derivWithin (fun _ : ℝ => c Z) (profileTimeInterval T) s = 0 :=
    hσsum.derivWithin huniq
  have hrsum : HasDerivAt (fun _ : ℝ => c Z) (0 : E) u := hasDerivAt_const u (c Z)
  have hreq : deriv (fun _ : ℝ => c Z) u = 0 := hrsum.deriv
  unfold mathcalTsGen
  change phaseNewtonGen α N Z c + derivWithin (fun _ : ℝ => c Z)
      (profileTimeInterval T) s - deriv (fun _ : ℝ => c Z) u = phaseNewtonGen α N Z c
  rw [hσeq, hreq]
  simp


/-- Continuity in the offset `r` of `mathcalTsGen` from continuity of its
three components. -/
lemma continuousOn_mathcalTsGen_of_components
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α T : ℝ} {N : ℕ} {Z : Config N} {s H : ℝ}
    {A : ℝ → ℝ → Config N → E}
    (hmark : ContinuousOn (fun r => phaseNewtonGen α N Z (fun Z' => A s r Z'))
      (Set.Icc (0 : ℝ) H))
    (hsigma : ContinuousOn
      (fun r => derivWithin (fun σ => A σ r Z) (profileTimeInterval T) s)
      (Set.Icc (0 : ℝ) H))
    (hr : ContinuousOn (fun r => deriv (fun q => A s q Z) r)
      (Set.Icc (0 : ℝ) H)) :
    ContinuousOn (fun r => mathcalTsGen α T N s r Z A) (Set.Icc (0 : ℝ) H) := by
  unfold mathcalTsGen
  exact (hmark.add hsigma).sub hr


lemma intervalIntegrable_mathcalTsGen_of_continuousOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α T : ℝ} {N : ℕ} {Z : Config N} {s H u : ℝ}
    {A : ℝ → ℝ → Config N → E}
    (hcont : ContinuousOn (fun r => mathcalTsGen α T N s r Z A) (Set.Icc (0 : ℝ) H))
    (hu : u ∈ Set.Icc (0 : ℝ) H) :
    IntervalIntegrable (fun r => mathcalTsGen α T N s r Z A) volume (0 : ℝ) u := by
  have hsub : Set.Icc (0 : ℝ) u ⊆ Set.Icc (0 : ℝ) H :=
    fun r hr => ⟨hr.1, le_trans hr.2 hu.2⟩
  have hcont' : ContinuousOn (fun r => mathcalTsGen α T N s r Z A) (Set.Icc (0 : ℝ) u) :=
    hcont.mono hsub
  have hcont'' : ContinuousOn (fun r => mathcalTsGen α T N s r Z A)
      (Set.uIcc (0 : ℝ) u) := by
    rwa [Set.uIcc_of_le hu.1]
  exact hcont''.intervalIntegrable

end GeneralSpace

end M7Infra
end RieszChaos.ProofsB.S10Corrected
