module

public import RieszChaos.ProofsB.MicLagTri
public import RieszChaos.Estimates.MidDefs
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The averaged shell kernel `p_r` and `eq:lag` (M4, shell case)

For a time-indexed symmetric kernel `β t` (in the application `β = shellSymmetrisedKernel`)
and the triangular time average `p r = micTriKernel T h β Φ r`, this file proves:

* symmetry of `p r` (from symmetry of `β`);
* separate centring of `p r` under `vlasovMeasure f r`, from separate centring of `β t` under
  `vlasovMeasure f t` and the push-forward `Φ_{t,r}_# f_r = f_t` (Fubini in the time variable,
  with the integrability hypothesis `hfub` made explicit);
* `TransportDifferentiable` and the `eq:lag` identity, from `mic_lagWeak_transport`, the
  characteristic derivative `mic_tri_hasDerivWithinAt`, and the regularity hypotheses `hpd`,
  `hpg` on the averaged kernel.

Not proved here (explicit inputs): the differentiation under the integral sign giving `hpd`
and `hpg` from joint continuity of `β` and its phase gradient, and the Fubini integrability
`hfub` of the shell integrand (a moment bound on the shell kernel). Both are hypotheses.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace RieszChaos.ProofsB

open RieszChaos

/-- Symmetry of the triangular average from symmetry of the time-indexed kernel. -/
lemma mic_tri_symmetric {T h : ℝ} {β : ℝ → Phase → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hsym : ∀ t z z', β t z z' = β t z' z) (r : ℝ) (z z' : Phase) :
    micTriKernel T h β Φ r z z' = micTriKernel T h β Φ r z' z := by
  unfold micTriKernel
  congr 1
  funext u
  rw [hsym]

/-- Centring of the triangular average in the first variable under `f_r`. -/
lemma mic_tri_centre_first {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hT : 0 < T) (hframe : IsVlasovFrame α T f Φ) {h : ℝ} (hh : 0 < h)
    {β : ℝ → Phase → Phase → ℝ}
    (hprob : ∀ t ∈ profileTimeInterval T, IsProbabilityMeasure (vlasovMeasure f t))
    (hβd : ∀ t ∈ profileTimeInterval T, ∀ w : Phase × Phase,
      DifferentiableAt ℝ (fun q : Phase × Phase => β t q.1 q.2) w)
    (hcent : ∀ t ∈ profileTimeInterval T, IsSeparatelyCentredKernel (vlasovMeasure f t) (β t))
    {r : ℝ} (hr : r ∈ profileTimeInterval T)
    (hfub : ∀ z : Phase, Integrable
      (fun q : Phase × ℝ => (1 - q.2 / h) *
        β (micClamp T (r + q.2)) (Φ (micClamp T (r + q.2)) r z) (Φ (micClamp T (r + q.2)) r q.1))
      ((vlasovMeasure f r).prod (volume.restrict (Ioc (0 : ℝ) h))))
    (z : Phase) :
    ∫ z', micTriKernel T h β Φ r z z' ∂(vlasovMeasure f r) = 0 := by
  haveI := hprob r hr
  have hmem0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hr.1, hr.2, hT]⟩
  -- push-forward of `f_r` along `Φ_{t,r}` is `f_t`
  have hpres : ∀ t ∈ profileTimeInterval T,
      MeasurePreserving (Φ t r) (vlasovMeasure f r) (vlasovMeasure f t) := by
    intro t ht
    have h1 := hframe.pushes_measure_backward r hr
    have h2 := hframe.pushes_measure t ht
    have h3 := h2.comp h1
    have hfun : (Φ t 0) ∘ (Φ 0 r) = Φ t r :=
      funext fun x => hframe.characteristics.composition t ht 0 hmem0 r hr x
    rwa [hfun] at h3
  have key : ∀ t ∈ profileTimeInterval T, ∀ w : Phase,
      ∫ x, β t w (Φ t r x) ∂(vlasovMeasure f r) = 0 := by
    intro t ht w
    have hcont : Continuous (fun y : Phase => β t w y) := by
      refine continuous_iff_continuousAt.mpr fun y => ?_
      exact ContinuousAt.comp (g := fun q : Phase × Phase => β t q.1 q.2)
        (hβd t ht (w, y)).continuousAt (continuousAt_const.prodMk continuousAt_id)
    have hmap : ∫ x, β t w (Φ t r x) ∂(vlasovMeasure f r) =
        ∫ y, β t w y ∂(vlasovMeasure f t) := by
      rw [← (hpres t ht).map_eq]
      exact (integral_map (hpres t ht).measurable.aemeasurable
        hcont.aestronglyMeasurable).symm
    rw [hmap]
    exact (hcent t ht).1 w
  have hswap := integral_integral_swap
    (f := fun (x : Phase) (y : ℝ) => (1 - y / h) *
      β (micClamp T (r + y)) (Φ (micClamp T (r + y)) r z) (Φ (micClamp T (r + y)) r x))
    (hfub z)
  have hzero : ∀ y : ℝ, ∫ x, (1 - y / h) *
      β (micClamp T (r + y)) (Φ (micClamp T (r + y)) r z) (Φ (micClamp T (r + y)) r x)
        ∂(vlasovMeasure f r) = 0 := by
    intro y
    rw [integral_const_mul, key (micClamp T (r + y)) (micClamp_mem hT _) _, mul_zero]
  simp only [micTriKernel, intervalIntegral.integral_of_le hh.le]
  rw [hswap]
  simp only [hzero, integral_zero]

/-- **Shell-type averaged kernel: `eq:lag` and centring.** Hypotheses: symmetry, joint
regularity of `β` and its phase gradient on `[0,T+1]`, separate centring of `β t` under
`f_t`, the Fubini integrability `hfub` of the averaged integrand, and the regularity
`hpd`, `hpg` of the averaged kernel (differentiation under the integral). -/
theorem mic_shell_lag {α T h : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hT : 0 < T) (hframe : IsVlasovFrame α T f Φ) (hh : 0 < h)
    {β : ℝ → Phase → Phase → ℝ} {N : ℕ} {S : ℝ → Config N → Config N}
    (hS : IsRieszParticleFlow α S)
    (hprob : ∀ t ∈ profileTimeInterval T, IsProbabilityMeasure (vlasovMeasure f t))
    (hsym : ∀ t z z', β t z z' = β t z' z)
    (hβc : ContinuousOn (fun w : ℝ × Phase × Phase => β w.1 w.2.1 w.2.2)
      (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase))))
    (hβd : ∀ t ∈ profileTimeInterval T, ∀ w : Phase × Phase,
      DifferentiableAt ℝ (fun q : Phase × Phase => β t q.1 q.2) w)
    (hcent : ∀ t ∈ profileTimeInterval T, IsSeparatelyCentredKernel (vlasovMeasure f t) (β t))
    (hfub : ∀ r ∈ profileTimeInterval T, ∀ z : Phase, Integrable
      (fun q : Phase × ℝ => (1 - q.2 / h) *
        β (micClamp T (r + q.2)) (Φ (micClamp T (r + q.2)) r z) (Φ (micClamp T (r + q.2)) r q.1))
      ((vlasovMeasure f r).prod (volume.restrict (Ioc (0 : ℝ) h))))
    (hpd : ∀ r ∈ profileTimeInterval T, ∀ w : Phase × Phase,
      DifferentiableAt ℝ (fun q : Phase × Phase => micTriKernel T h β Φ r q.1 q.2) w)
    (hpg : ContinuousOn (fun w : ℝ × Phase × Phase =>
        fderiv ℝ (fun q : Phase × Phase => micTriKernel T h β Φ w.1 q.1 q.2) w.2)
      (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase)))) :
    (∀ r ∈ profileTimeInterval T,
      IsSeparatelyCentredKernel (vlasovMeasure f r) (micTriKernel T h β Φ r)) ∧
    (∀ r ∈ profileTimeInterval T, ∀ z z' : Phase,
      micTriKernel T h β Φ r z z' = micTriKernel T h β Φ r z' z) ∧
    TransportDifferentiable T S (fun r W => pairKernelAverage (micTriKernel T h β Φ r) W) ∧
    ∀ {s : ℝ}, s ∈ profileTimeInterval T → ∀ {Z : Config N}, IsCollisionFree Z →
      particleTransportDerivative T S (fun r W => pairKernelAverage (micTriKernel T h β Φ r) W)
          s Z =
        pairKernelAverage (micTriDrift T h β Φ s) Z +
          (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
            (if i < j then micForcePair α f (micTriKernel T h β Φ) s Z i j else 0) := by
  have hsymr : ∀ r ∈ profileTimeInterval T, ∀ z z' : Phase,
      micTriKernel T h β Φ r z z' = micTriKernel T h β Φ r z' z :=
    fun r _ z z' => mic_tri_symmetric hsym r z z'
  have hcentr : ∀ r ∈ profileTimeInterval T,
      IsSeparatelyCentredKernel (vlasovMeasure f r) (micTriKernel T h β Φ r) := by
    intro r hr
    refine ⟨fun z => mic_tri_centre_first hT hframe hh hprob hβd hcent hr (hfub r hr) z, ?_⟩
    intro z'
    have hfn : (fun z => micTriKernel T h β Φ r z z') =
        fun z => micTriKernel T h β Φ r z' z := funext fun z => hsymr r hr z z'
    simp only [hfn]
    exact mic_tri_centre_first hT hframe hh hprob hβd hcent hr (hfub r hr) z'
  have hlag := mic_lagWeak_transport hT hframe hS (micTriKernel T h β Φ)
    (micTriDrift T h β Φ) hpd hpg
    (fun s hs z z' => mic_tri_hasDerivWithinAt hT hframe hh hβc hs z z')
  exact ⟨hcentr, hsymr, hlag.1, fun {s} hs {Z} hZ => hlag.2 hs hZ⟩

/-- The shell symmetrised kernel is symmetric, for every shell parameter. -/
lemma mic_shell_symmetric (α : ℝ) (χ : ℝ → ℝ) (rr : ℝ) (f : ℝ → Phase → ℝ)
    (t : ℝ) (z z' : Phase) :
    shellSymmetrisedKernel α χ rr f t z z' = shellSymmetrisedKernel α χ rr f t z' z := by
  simp only [shellSymmetrisedKernel, bKernel, symmetrisedKernel, transposedKernel]
  exact add_comm _ _

/-- **`eq:lag` for the shell kernel.** The regularity and integrability inputs are stated
for `β = shellSymmetrisedKernel α χ rr f`; symmetry is automatic. -/
theorem mic_shell_lag_kernel {α T h : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hT : 0 < T) (hframe : IsVlasovFrame α T f Φ) (hh : 0 < h) (χ : ℝ → ℝ) (rr : ℝ)
    {N : ℕ} {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow α S)
    (hprob : ∀ t ∈ profileTimeInterval T, IsProbabilityMeasure (vlasovMeasure f t))
    (hβc : ContinuousOn (fun w : ℝ × Phase × Phase =>
        shellSymmetrisedKernel α χ rr f w.1 w.2.1 w.2.2)
      (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase))))
    (hβd : ∀ t ∈ profileTimeInterval T, ∀ w : Phase × Phase,
      DifferentiableAt ℝ (fun q : Phase × Phase => shellSymmetrisedKernel α χ rr f t q.1 q.2) w)
    (hcent : ∀ t ∈ profileTimeInterval T,
      IsSeparatelyCentredKernel (vlasovMeasure f t) (shellSymmetrisedKernel α χ rr f t))
    (hfub : ∀ r ∈ profileTimeInterval T, ∀ z : Phase, Integrable
      (fun q : Phase × ℝ => (1 - q.2 / h) *
        shellSymmetrisedKernel α χ rr f (micClamp T (r + q.2))
          (Φ (micClamp T (r + q.2)) r z) (Φ (micClamp T (r + q.2)) r q.1))
      ((vlasovMeasure f r).prod (volume.restrict (Ioc (0 : ℝ) h))))
    (hpd : ∀ r ∈ profileTimeInterval T, ∀ w : Phase × Phase,
      DifferentiableAt ℝ (fun q : Phase × Phase =>
        micTriKernel T h (shellSymmetrisedKernel α χ rr f) Φ r q.1 q.2) w)
    (hpg : ContinuousOn (fun w : ℝ × Phase × Phase =>
        fderiv ℝ (fun q : Phase × Phase =>
          micTriKernel T h (shellSymmetrisedKernel α χ rr f) Φ w.1 q.1 q.2) w.2)
      (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase)))) :
    TransportDifferentiable T S (fun r W =>
        pairKernelAverage (micTriKernel T h (shellSymmetrisedKernel α χ rr f) Φ r) W) ∧
    ∀ {s : ℝ}, s ∈ profileTimeInterval T → ∀ {Z : Config N}, IsCollisionFree Z →
      particleTransportDerivative T S (fun r W =>
          pairKernelAverage (micTriKernel T h (shellSymmetrisedKernel α χ rr f) Φ r) W) s Z =
        pairKernelAverage (micTriDrift T h (shellSymmetrisedKernel α χ rr f) Φ s) Z +
          (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
            (if i < j then micForcePair α f (micTriKernel T h (shellSymmetrisedKernel α χ rr f) Φ)
              s Z i j else 0) := by
  have := mic_shell_lag (β := shellSymmetrisedKernel α χ rr f) hT hframe hh hS hprob
    (mic_shell_symmetric α χ rr f) hβc hβd hcent hfub hpd hpg
  exact ⟨this.2.2.1, fun {s} hs {Z} hZ => this.2.2.2 hs hZ⟩

end RieszChaos.ProofsB
