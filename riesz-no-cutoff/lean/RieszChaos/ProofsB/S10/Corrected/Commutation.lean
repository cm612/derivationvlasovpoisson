module

public import RieszChaos.ProofsB.S10.Corrected.Defs
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Differentiation under the interval integral and FTC commutation for B3

The first part proves a one-sided real-parameter differentiation under the
integral for a `C¹` integrand with uniformly bounded derivative.  The
endpoint one-sidedness is what the corrected space-time operator
`mathcalTs` requires (`derivWithin` on `profileTimeInterval T`).

The second part packages the corresponding normed-space parameter
differentiation (for the mark derivatives `phaseNewtonGenerator`) and
the FTC commutation identity
`mathcalTs (∫_0^u g) = ∫_0^u (mathcalTs g) - g(s,0)`
used by job B3.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators ContDiff InnerProductSpace

namespace RieszChaos.ProofsB.S10Corrected

open RieszChaos
open RieszChaos.ProofsB.S10

/-! ## One-sided differentiation under the interval integral -/

/-- Differentiation under the integral for a real parameter, within a convex
set `S` (so one-sided at the endpoints of `S`), for a `C¹` integrand whose
parameter derivative is uniformly bounded by an interval-integrable `M`.
This is the general lemma requested by PLAN-SIGN B3. -/
theorem hasDerivWithinAt_intervalIntegral
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g g' : ℝ → ℝ → E} {a b s : ℝ} {S : Set ℝ}
    (hS : Convex ℝ S) (hs : s ∈ S)
    (hderiv : ∀ r ∈ Set.uIoc a b, ∀ σ ∈ S,
      HasDerivWithinAt (fun σ' => g σ' r) (g' σ r) S σ)
    {M : ℝ → ℝ} (hM : IntervalIntegrable M volume a b)
    (hbound : ∀ r ∈ Set.uIoc a b, ∀ σ ∈ S, ‖g' σ r‖ ≤ M r)
    (hmeas_near : ∀ᶠ σ in 𝓝[S \ {s}] s,
      AEStronglyMeasurable (g σ) (volume.restrict (Set.uIoc a b)))
    (hint_near : ∀ᶠ σ in 𝓝[S \ {s}] s, IntervalIntegrable (g σ) volume a b)
    (hint_s : IntervalIntegrable (g s) volume a b) :
    HasDerivWithinAt (fun σ => ∫ r in a..b, g σ r)
      (∫ r in a..b, g' s r) S s := by
  let l : Filter ℝ := 𝓝[S \ {s}] s
  have hF_meas : ∀ᶠ σ in l,
      AEStronglyMeasurable (fun r => slope (fun σ' => g σ' r) s σ)
        (volume.restrict (Set.uIoc a b)) := by
    filter_upwards [hmeas_near, self_mem_nhdsWithin] with σ hσmeas hσmem
    have hEq : (fun r => slope (fun σ' => g σ' r) s σ) =
        fun r => (σ - s)⁻¹ • (g σ r - g s r) := by
      funext r
      rw [slope_def_module]
    rw [hEq]
    exact (hσmeas.sub hint_s.def'.aestronglyMeasurable).const_smul ((σ - s)⁻¹)
  have hF_bound : ∀ᶠ σ in l, ∀ᵐ r ∂volume, r ∈ Set.uIoc a b →
      ‖slope (fun σ' => g σ' r) s σ‖ ≤ M r := by
    filter_upwards [self_mem_nhdsWithin] with σ hσmem
    refine Filter.Eventually.of_forall ?_
    intro r hr
    have hσS : σ ∈ S := hσmem.1
    have hσne : σ ≠ s := hσmem.2
    have hmvt := hS.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun σ' => g σ' r) (f' := fun σ' => g' σ' r) (x := σ) (y := s)
      (C := M r) (fun x hx => hderiv r hr x hx) (fun x hx => hbound r hr x hx)
      hσS hs
    -- hmvt : ‖g s r - g σ r‖ ≤ M r * ‖s - σ‖
    have hmvt' : ‖g σ r - g s r‖ ≤ M r * ‖σ - s‖ := by
      rw [norm_sub_rev]
      simpa [Real.norm_eq_abs, abs_sub_comm] using hmvt
    have hMnn : 0 ≤ M r := le_trans (norm_nonneg _) (hbound r hr s hs)
    have habs : 0 < |σ - s| := abs_pos.mpr (sub_ne_zero.mpr hσne)
    have hstep : |σ - s|⁻¹ * ‖g σ r - g s r‖ ≤ M r := by
      calc |σ - s|⁻¹ * ‖g σ r - g s r‖
          ≤ |σ - s|⁻¹ * (M r * |σ - s|) := by
            refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (abs_nonneg _))
            simpa [Real.norm_eq_abs] using hmvt'
        _ = M r := by
            field_simp [habs.ne']
    calc ‖slope (fun σ' => g σ' r) s σ‖
        = |σ - s|⁻¹ * ‖g σ r - g s r‖ := by
            rw [slope_def_module, norm_smul, Real.norm_eq_abs, abs_inv]
      _ ≤ M r := hstep
  have hF_lim : ∀ᵐ r ∂volume, r ∈ Set.uIoc a b →
      Tendsto (fun σ => slope (fun σ' => g σ' r) s σ) l (𝓝 (g' s r)) := by
    refine Filter.Eventually.of_forall ?_
    intro r hr
    exact (hasDerivWithinAt_iff_tendsto_slope.mp (hderiv r hr s hs))
  have : l.IsCountablyGenerated := by
    dsimp [l]
    infer_instance
  have htend : Tendsto (fun σ => ∫ r in a..b, slope (fun σ' => g σ' r) s σ) l
      (𝓝 (∫ r in a..b, g' s r)) :=
    intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := volume) (l := l)
      (F := fun σ r => slope (fun σ' => g σ' r) s σ) (f := fun r => g' s r) M
      hF_meas hF_bound hM hF_lim
  have hEq : (fun σ => slope (fun σ' => ∫ r in a..b, g σ' r) s σ) =ᶠ[l]
      fun σ => ∫ r in a..b, slope (fun σ' => g σ' r) s σ := by
    filter_upwards [self_mem_nhdsWithin, hint_near] with σ hσmem hσint
    have hσne : σ ≠ s := hσmem.2
    conv_lhs => rw [slope_def_module (fun σ' => ∫ r in a..b, g σ' r) s σ]
    have hsl : (fun r => slope (fun σ' => g σ' r) s σ) =
        fun r => (σ - s)⁻¹ • (g σ r - g s r) := by
      funext r
      rw [slope_def_module]
    conv_rhs => rw [hsl]
    rw [intervalIntegral.integral_smul, intervalIntegral.integral_sub hσint hint_s]
  have hconv : Tendsto (fun σ => slope (fun σ' => ∫ r in a..b, g σ' r) s σ) l
      (𝓝 (∫ r in a..b, g' s r)) :=
    htend.congr' hEq.symm
  exact hasDerivWithinAt_iff_tendsto_slope.mpr hconv

/-- The `derivWithin` form of `hasDerivWithinAt_intervalIntegral`. -/
theorem derivWithin_intervalIntegral_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g g' : ℝ → ℝ → E} {a b s : ℝ} {S : Set ℝ}
    (hS : Convex ℝ S) (hs : s ∈ S)
    (huniq : UniqueDiffWithinAt ℝ S s)
    (hderiv : ∀ r ∈ Set.uIoc a b, ∀ σ ∈ S,
      HasDerivWithinAt (fun σ' => g σ' r) (g' σ r) S σ)
    {M : ℝ → ℝ} (hM : IntervalIntegrable M volume a b)
    (hbound : ∀ r ∈ Set.uIoc a b, ∀ σ ∈ S, ‖g' σ r‖ ≤ M r)
    (hmeas_near : ∀ᶠ σ in 𝓝[S \ {s}] s,
      AEStronglyMeasurable (g σ) (volume.restrict (Set.uIoc a b)))
    (hint_near : ∀ᶠ σ in 𝓝[S \ {s}] s, IntervalIntegrable (g σ) volume a b)
    (hint_s : IntervalIntegrable (g s) volume a b) :
    derivWithin (fun σ => ∫ r in a..b, g σ r) S s =
      ∫ r in a..b, g' s r :=
  (hasDerivWithinAt_intervalIntegral hS hs hderiv hM hbound hmeas_near hint_near hint_s).derivWithin huniq

/-- Two-sided version of `hasDerivWithinAt_intervalIntegral`. -/
theorem hasDerivAt_intervalIntegral
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g g' : ℝ → ℝ → E} {a b s : ℝ}
    (hderiv : ∀ r ∈ Set.uIoc a b, ∀ σ : ℝ,
      HasDerivAt (fun σ' => g σ' r) (g' σ r) σ)
    {M : ℝ → ℝ} (hM : IntervalIntegrable M volume a b)
    (hbound : ∀ r ∈ Set.uIoc a b, ∀ σ : ℝ, ‖g' σ r‖ ≤ M r)
    (hmeas_near : ∀ᶠ σ in 𝓝 s,
      AEStronglyMeasurable (g σ) (volume.restrict (Set.uIoc a b)))
    (hint_near : ∀ᶠ σ in 𝓝 s, IntervalIntegrable (g σ) volume a b) :
    HasDerivAt (fun σ => ∫ r in a..b, g σ r)
      (∫ r in a..b, g' s r) s := by
  have h := hasDerivWithinAt_intervalIntegral (S := Set.univ) (s := s) convex_univ
    (Set.mem_univ _)
    (fun r hr σ _ => (hderiv r hr σ).hasDerivWithinAt)
    hM (fun r hr σ _ => hbound r hr σ)
    (hmeas_near.filter_mono nhdsWithin_le_nhds)
    (hint_near.filter_mono nhdsWithin_le_nhds)
    (hint_near.self_of_nhds)
  exact hasDerivWithinAt_univ.mp h

/-! ## Mark-derivative commutation with an interval integral -/

/-- Interchange of the Newton mark derivative `phaseNewtonGenerator` with an
interval integral of a phase-valued integrand.  The hypotheses are the
standard parametric-integral ones on a neighbourhood `U k` of each mark
`Z k`: joint measurability, differentiability in the mark variable, and a
uniform interval-integrable bound `M` on the mark derivative. -/
theorem phaseNewtonGenerator_intervalIntegral_comm
    {α : ℝ} {N : ℕ} {Z : Config N} {a b : ℝ}
    {g : ℝ → Config N → Phase}
    (U : Fin N → Set Phase) (hU : ∀ k, U k ∈ 𝓝 (Z k))
    (hFmeas : ∀ k, ∀ᶠ x in 𝓝 (Z k),
      AEStronglyMeasurable (fun r => g r (Function.update Z k x))
        (volume.restrict (Set.uIoc a b)))
    (hFint : ∀ k, IntervalIntegrable
      (fun r => g r (Function.update Z k (Z k))) volume a b)
    (hLmeas : ∀ k, AEStronglyMeasurable
      (fun r => fderiv ℝ (fun z : Phase => g r (Function.update Z k z)) (Z k))
        (volume.restrict (Set.uIoc a b)))
    {M : ℝ → ℝ} (hM : IntervalIntegrable M volume a b)
    (hLbound : ∀ k, ∀ᵐ r ∂volume, r ∈ Set.uIoc a b → ∀ x ∈ U k,
      ‖fderiv ℝ (fun z : Phase => g r (Function.update Z k z)) x‖ ≤ M r)
    (hdiff : ∀ k, ∀ᵐ r ∂volume, r ∈ Set.uIoc a b → ∀ x ∈ U k,
      DifferentiableAt ℝ (fun z : Phase => g r (Function.update Z k z)) x) :
    phaseNewtonGenerator α N Z (fun Z' => ∫ r in a..b, g r Z') =
      ∫ r in a..b, phaseNewtonGenerator α N Z (g r) := by
  classical
  have hderiv_k : ∀ k : Fin N,
      HasFDerivAt (fun x : Phase => ∫ r in a..b, g r (Function.update Z k x))
        (∫ r in a..b,
          fderiv ℝ (fun z : Phase => g r (Function.update Z k z)) (Z k)) (Z k) := by
    intro k
    exact intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
      (μ := volume) (a := a) (b := b) (bound := M)
      (F := fun x r => g r (Function.update Z k x))
      (F' := fun x r => fderiv ℝ (fun z : Phase => g r (Function.update Z k z)) x)
      (x₀ := Z k) (s := U k)
      (hU k) (hFmeas k) (hFint k) (hLmeas k)
      (hLbound k) hM
      (by
        filter_upwards [hdiff k] with r hr
        intro hr_uIoc x hx
        exact (hr hr_uIoc x hx).hasFDerivAt)
  have hLint : ∀ k : Fin N,
      IntervalIntegrable
        (fun r => fderiv ℝ (fun z : Phase => g r (Function.update Z k z)) (Z k))
        volume a b := by
    intro k
    have hMdef : Integrable M (volume.restrict (Set.uIoc a b)) := hM.def'
    have hbound_on : ∀ᵐ r ∂(volume.restrict (Set.uIoc a b)),
        ‖fderiv ℝ (fun z : Phase => g r (Function.update Z k z)) (Z k)‖ ≤ M r := by
      rw [ae_restrict_iff' measurableSet_uIoc]
      filter_upwards [hLbound k] with r hr
      intro hr_uIoc
      exact hr hr_uIoc (Z k) (mem_of_mem_nhds (hU k))
    exact intervalIntegrable_iff.mpr (Integrable.mono' hMdef (hLmeas k) hbound_on)
  have hLHSsum : phaseNewtonGenerator α N Z (fun Z' => ∫ r in a..b, g r Z') =
      ∑ k : Fin N, (∫ r in a..b,
        fderiv ℝ (fun z : Phase => g r (Function.update Z k z)) (Z k))
        (velocity (Z k), newtonAccel α N Z k) := by
    unfold phaseNewtonGenerator
    refine Finset.sum_congr rfl ?_
    intro k hk
    rw [(hderiv_k k).fderiv]
  have hIntTerm : ∀ k : Fin N,
      IntervalIntegrable (fun r : ℝ =>
        (fderiv ℝ (fun z : Phase => g r (Function.update Z k z)) (Z k))
          (velocity (Z k), newtonAccel α N Z k)) volume a b := by
    intro k
    have hIntLk : IntervalIntegrable
        (fun r => fderiv ℝ (fun z : Phase => g r (Function.update Z k z)) (Z k))
        volume a b := hLint k
    have hcomp : Integrable
        (fun r => (ContinuousLinearMap.apply ℝ Phase
          (velocity (Z k), newtonAccel α N Z k))
          (fderiv ℝ (fun z : Phase => g r (Function.update Z k z)) (Z k)))
        (volume.restrict (Set.uIoc a b)) :=
      (ContinuousLinearMap.apply ℝ Phase (velocity (Z k), newtonAccel α N Z k)).integrable_comp
        (φ := fun r => fderiv ℝ (fun z : Phase => g r (Function.update Z k z)) (Z k))
        hIntLk.def'
    refine intervalIntegrable_iff.mpr ?_
    simpa only [IntegrableOn, ContinuousLinearMap.apply_apply] using hcomp
  have hRHS : (∫ r in a..b, phaseNewtonGenerator α N Z (g r)) =
      ∑ k : Fin N, ∫ r in a..b,
        (fderiv ℝ (fun z : Phase => g r (Function.update Z k z)) (Z k))
          (velocity (Z k), newtonAccel α N Z k) := by
    have hfun : (fun r => phaseNewtonGenerator α N Z (g r)) =
        fun r => ∑ k : Fin N,
          (fderiv ℝ (fun z : Phase => g r (Function.update Z k z)) (Z k))
            (velocity (Z k), newtonAccel α N Z k) := by
      funext r
      unfold phaseNewtonGenerator
      rfl
    rw [hfun, intervalIntegral.integral_finsetSum]
    intro k hk
    exact hIntTerm k
  rw [hLHSsum, hRHS]
  refine Finset.sum_congr rfl ?_
  intro k hk
  exact ContinuousLinearMap.intervalIntegral_apply (hLint k)
    (velocity (Z k), newtonAccel α N Z k)

/-! ## FTC commutation identity for `mathcalTs` -/

/-- Commutation of the corrected space-time operator `mathcalTs` with an
interval integral `G(σ,u,Z) = ∫_0^u g(σ,r,Z) dr`:
`mathcalTs G = ∫_0^u (mathcalTs g) dr - g(s,0)`.

The analytic inputs are separated: `hDN` is the mark-derivative
commutation (e.g. from `phaseNewtonGenerator_intervalIntegral_comm`),
`hσ` is differentiation under the integral in the base time (e.g. from
`hasDerivWithinAt_intervalIntegral`), `huFTC` is the upper-limit FTC for
`g`, and `hrderiv`/`hrint` are the `C¹`-in-`r` FTC data for `g`. -/
theorem mathcalTs_integral_comm
    {α T : ℝ} {N : ℕ} {s u : ℝ} {Z : Config N}
    {g : ℝ → ℝ → Config N → Phase}
    (huniq : UniqueDiffWithinAt ℝ (profileTimeInterval T) s)
    (hDN : phaseNewtonGenerator α N Z
        (fun Z' => ∫ q in (0 : ℝ)..u, g s q Z') =
      ∫ q in (0 : ℝ)..u, phaseNewtonGenerator α N Z (g s q))
    (hDNint : IntervalIntegrable
      (fun q => phaseNewtonGenerator α N Z (g s q)) volume (0 : ℝ) u)
    (hσ : HasDerivWithinAt (fun σ => ∫ q in (0 : ℝ)..u, g σ q Z)
      (∫ q in (0 : ℝ)..u,
        derivWithin (fun σ' => g σ' q Z) (profileTimeInterval T) s)
      (profileTimeInterval T) s)
    (hσint : IntervalIntegrable
      (fun q => derivWithin (fun σ' => g σ' q Z) (profileTimeInterval T) s)
      volume (0 : ℝ) u)
    (huFTC : HasDerivAt (fun v => ∫ q in (0 : ℝ)..v, g s q Z) (g s u Z) u)
    (hrderiv : ∀ r ∈ Set.uIcc (0 : ℝ) u,
      HasDerivAt (fun r' => g s r' Z) (deriv (fun r' => g s r' Z) r) r)
    (hrint : IntervalIntegrable
      (fun r => deriv (fun r' => g s r' Z) r) volume (0 : ℝ) u) :
    mathcalTs α T N s u Z (fun σ r Z' => ∫ q in (0 : ℝ)..r, g σ q Z') =
      (∫ r in (0 : ℝ)..u, mathcalTs α T N s r Z g) - g s 0 Z := by
  -- Unfold the outer operator and beta-reduce the integral upper limit.
  unfold mathcalTs
  change phaseNewtonGenerator α N Z (fun Z' => ∫ q in (0 : ℝ)..u, g s q Z') +
      derivWithin (fun σ => ∫ q in (0 : ℝ)..u, g σ q Z)
        (profileTimeInterval T) s -
      deriv (fun r => ∫ q in (0 : ℝ)..r, g s q Z) u =
    (∫ r in (0 : ℝ)..u,
      (phaseNewtonGenerator α N Z (g s r) +
        derivWithin (fun σ => g σ r Z) (profileTimeInterval T) s -
        deriv (fun q => g s q Z) r)) - g s 0 Z
  rw [hDN, hσ.derivWithin huniq, huFTC.deriv]
  -- Expand the right-hand side integral into three pieces.
  have hsumint : IntervalIntegrable
      (fun r => phaseNewtonGenerator α N Z (g s r) +
        derivWithin (fun σ => g σ r Z) (profileTimeInterval T) s)
      volume (0 : ℝ) u := hDNint.add hσint
  rw [intervalIntegral.integral_sub hsumint hrint,
    intervalIntegral.integral_add hDNint hσint]
  -- FTC in the offset variable.
  have hFTCr : (∫ r in (0 : ℝ)..u, deriv (fun r' => g s r' Z) r) =
      g s u Z - g s 0 Z :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hrderiv hrint
  rw [hFTCr]
  abel


/-! ## Generic normed-space form of the FTC commutation identity -/

/-- Normed-space-valued version of `mathcalTs_integral_comm`, for use with
component functions such as the velocity or position variation. -/
theorem mathcalTsGen_integral_comm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {α T : ℝ} {N : ℕ} {s u : ℝ} {Z : Config N}
    {g : ℝ → ℝ → Config N → E}
    (huniq : UniqueDiffWithinAt ℝ (profileTimeInterval T) s)
    (hDN : phaseNewtonGen α N Z
        (fun Z' => ∫ q in (0 : ℝ)..u, g s q Z') =
      ∫ q in (0 : ℝ)..u, phaseNewtonGen α N Z (g s q))
    (hDNint : IntervalIntegrable
      (fun q => phaseNewtonGen α N Z (g s q)) volume (0 : ℝ) u)
    (hσ : HasDerivWithinAt (fun σ => ∫ q in (0 : ℝ)..u, g σ q Z)
      (∫ q in (0 : ℝ)..u,
        derivWithin (fun σ' => g σ' q Z) (profileTimeInterval T) s)
      (profileTimeInterval T) s)
    (hσint : IntervalIntegrable
      (fun q => derivWithin (fun σ' => g σ' q Z) (profileTimeInterval T) s)
      volume (0 : ℝ) u)
    (huFTC : HasDerivAt (fun v => ∫ q in (0 : ℝ)..v, g s q Z) (g s u Z) u)
    (hrderiv : ∀ r ∈ Set.uIcc (0 : ℝ) u,
      HasDerivAt (fun r' => g s r' Z) (deriv (fun r' => g s r' Z) r) r)
    (hrint : IntervalIntegrable
      (fun r => deriv (fun r' => g s r' Z) r) volume (0 : ℝ) u) :
    mathcalTsGen α T N s u Z (fun σ r Z' => ∫ q in (0 : ℝ)..r, g σ q Z') =
      (∫ r in (0 : ℝ)..u, mathcalTsGen α T N s r Z g) - g s 0 Z := by
  unfold mathcalTsGen
  change phaseNewtonGen α N Z (fun Z' => ∫ q in (0 : ℝ)..u, g s q Z') +
      derivWithin (fun σ => ∫ q in (0 : ℝ)..u, g σ q Z)
        (profileTimeInterval T) s -
      deriv (fun r => ∫ q in (0 : ℝ)..r, g s q Z) u =
    (∫ r in (0 : ℝ)..u,
      (phaseNewtonGen α N Z (g s r) +
        derivWithin (fun σ => g σ r Z) (profileTimeInterval T) s -
        deriv (fun q => g s q Z) r)) - g s 0 Z
  rw [hDN, hσ.derivWithin huniq, huFTC.deriv]
  have hsumint : IntervalIntegrable
      (fun r => phaseNewtonGen α N Z (g s r) +
        derivWithin (fun σ => g σ r Z) (profileTimeInterval T) s)
      volume (0 : ℝ) u := hDNint.add hσint
  rw [intervalIntegral.integral_sub hsumint hrint,
    intervalIntegral.integral_add hDNint hσint]
  have hFTCr : (∫ r in (0 : ℝ)..u, deriv (fun r' => g s r' Z) r) =
      g s u Z - g s 0 Z :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hrderiv hrint
  rw [hFTCr]
  abel

end RieszChaos.ProofsB.S10Corrected
