module

public import RieszChaos.Proofs.KernelHS
public import RieszChaos.Proofs.KernelAdjoint
public import RieszChaos.Proofs.SchurOperator

/-!
# Operator and kernel time integrals for the linearised generator

This module bridges the kernel-level shell estimates of TeX 383--455 to the
operator-level Hilbert--Schmidt hypothesis of the abstract Volterra argument.
If each `T s` is represented by a Schur kernel `K s` and the joint function
`(s,x,y) ↦ K s x y` is integrable against `f(y) g(x)` on
`(time interval) × (μ × μ)`, then the Bochner operator integral
`∫ s in a..b, T s` is represented by the pointwise time-integrated kernel
`(x,y) ↦ ∫ s in a..b, K s x y`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped InnerProduct InnerProductSpace ENNReal

namespace RieszChaos.ProofsB

open RieszChaos
open RieszChaos.Proofs

section TimeIntegralRepresentation

/-- The pointwise time integral of a kernel family. -/
noncomputable def timeIntegratedKernel (K : ℝ → Phase → Phase → ℝ) (a b : ℝ) :
    Phase → Phase → ℝ :=
  fun x y => ∫ s in a..b, K s x y

/-- A bounded operator time integral is represented by the pointwise time
integral of the representing kernels, provided the joint kernel integrand is
integrable on time times `μ × μ` and the integrated kernel is Hilbert--Schmidt
(which supplies the `L²` membership of its sections used to define the right
side). -/
theorem representsIntegralOperator_intervalIntegral_of_schur
    {μ : Measure Phase} [SFinite μ]
    {K : ℝ → Phase → Phase → ℝ} {T : ℝ → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}
    {a b : ℝ} (hab : a ≤ b)
    (hTcont : ContinuousOn T (Set.Icc a b))
    (hrep : ∀ s ∈ Set.Icc a b, RepresentsIntegralOperator (K s) (T s))
    (hschur : ∀ s ∈ Set.Icc a b, IsSchurKernel μ (K s))
    (hjoint : ∀ f g : Lp ℝ 2 μ,
      Integrable (fun q : ℝ × (Phase × Phase) =>
        K q.1 q.2.1 q.2.2 * (f : Phase → ℝ) q.2.2 * (g : Phase → ℝ) q.2.1)
        ((volume.restrict (Set.uIoc a b)).prod (μ.prod μ)))
    (hKint : IsHilbertSchmidtKernel μ (timeIntegratedKernel K a b)) :
    RepresentsIntegralOperator (timeIntegratedKernel K a b)
      (∫ s in a..b, T s) := by
  intro f
  -- operator interval integral is interval integrable
  have hTcont_u : ContinuousOn T (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    exact hTcont
  have hTint : IntervalIntegrable T volume a b := hTcont_u.intervalIntegrable
  set Kint : Phase → Phase → ℝ := timeIntegratedKernel K a b with hKintdef
  -- the transposed Hilbert--Schmidt kernel for the `x`-sections
  have hKint_swap : IsHilbertSchmidtKernel μ (fun x y => Kint y x) := by
    rw [IsHilbertSchmidtKernel]
    have h := hKint.comp_measurePreserving
      (Measure.measurePreserving_swap (μ := μ) (ν := μ))
    change MemLp (fun p : Phase × Phase => Kint p.2 p.1) 2 (μ.prod μ)
    simpa only [Function.uncurry, Function.comp_def, Prod.fst_swap, Prod.snd_swap] using h
  -- `R x = ∫ y, Kint x y f(y)` is in L²
  let R : Phase → ℝ := fun x => ∫ y, Kint x y * (f : Phase → ℝ) y ∂μ
  have hRmem : MemLp R 2 μ := by
    simpa [R] using op_memLp_transpose_hs hKint_swap f
  let Rlp : Lp ℝ 2 μ := hRmem.toLp R
  -- sections of Kint are L² a.e.
  have hsec : ∀ᵐ x ∂μ, MemLp (Kint x) 2 μ := op_ae_memLp_section hKint
  have hsec_int : ∀ᵐ x ∂μ, Integrable (fun y => Kint x y * (f : Phase → ℝ) y) μ := by
    filter_upwards [hsec] with x hx
    have hi := L2.integrable_inner (𝕜 := ℝ) (E := ℝ) (hx.toLp (Kint x) : Lp ℝ 2 μ) f
    refine hi.congr ?_
    filter_upwards [MemLp.coeFn_toLp hx] with y hy
    simp [hy, mul_comm]
  -- pointwise inner products with each `T s`
  have hinner_s : ∀ s ∈ Set.Icc a b, ∀ g : Lp ℝ 2 μ,
      inner ℝ (T s f) g =
        ∫ p : Phase × Phase, K s p.1 p.2 * (f : Phase → ℝ) p.2 * (g : Phase → ℝ) p.1
          ∂(μ.prod μ) := by
    intro s hs g
    have hsch := hschur s hs
    exact op_inner_eq_integral (hrep s hs) f g
      (op_integrable_schur_mul hsch.measurable hsch.row hsch.column f g)
  -- inner product identity with an arbitrary `g`
  have hinner_eq : ∀ g : Lp ℝ 2 μ,
      inner ℝ ((∫ s in a..b, T s) f) g = inner ℝ Rlp g := by
    intro g
    have hleft1 : inner ℝ ((∫ s in a..b, T s) f) g =
        ∫ s in a..b, inner ℝ (T s f) g := by
      rw [ContinuousLinearMap.intervalIntegral_apply hTint f]
      have hTfcont : ContinuousOn (fun s : ℝ => T s f) (Set.Icc a b) :=
        hTcont.clm_apply continuousOn_const
      have hTfcont_u : ContinuousOn (fun s : ℝ => T s f) (Set.uIcc a b) := by
        rw [Set.uIcc_of_le hab]
        exact hTfcont
      have hTf_int : IntervalIntegrable (fun s : ℝ => T s f) volume a b :=
        hTfcont_u.intervalIntegrable
      have hcomm := ContinuousLinearMap.intervalIntegral_comp_comm (innerSL ℝ g) hTf_int
      -- `hcomm : ∫ s, innerSL ℝ g (T s f) = innerSL ℝ g (∫ s, T s f)`
      simpa [real_inner_comm] using hcomm.symm
    have hleft2 : (∫ s in a..b, inner ℝ (T s f) g) =
        ∫ s in a..b, ∫ p : Phase × Phase,
          K s p.1 p.2 * (f : Phase → ℝ) p.2 * (g : Phase → ℝ) p.1 ∂(μ.prod μ) := by
      apply intervalIntegral.integral_congr
      intro s hs
      have hsIcc : s ∈ Set.Icc a b := by
        rwa [Set.uIcc_of_le hab] at hs
      exact hinner_s s hsIcc g
    -- Fubini on time × (Phase × Phase)
    let F : ℝ × (Phase × Phase) → ℝ := fun q =>
      K q.1 q.2.1 q.2.2 * (f : Phase → ℝ) q.2.2 * (g : Phase → ℝ) q.2.1
    have hFint : Integrable F ((volume.restrict (Set.uIoc a b)).prod (μ.prod μ)) :=
      hjoint f g
    have hprod_sym : (∫ s in a..b, (∫ p : Phase × Phase,
          K s p.1 p.2 * (f : Phase → ℝ) p.2 * (g : Phase → ℝ) p.1 ∂(μ.prod μ))) =
        ∫ p : Phase × Phase, (∫ s in a..b,
          K s p.1 p.2 * (f : Phase → ℝ) p.2 * (g : Phase → ℝ) p.1) ∂(μ.prod μ) := by
      have h1 : (∫ s in a..b, (∫ p : Phase × Phase, F (s, p) ∂(μ.prod μ))) =
          ∫ s, (∫ p : Phase × Phase, F (s, p) ∂(μ.prod μ))
            ∂(volume.restrict (Set.uIoc a b)) := by
        rw [intervalIntegral.integral_of_le hab, Set.uIoc_of_le hab]
      have h2 : (∫ p : Phase × Phase, (∫ s, F (s, p)
            ∂(volume.restrict (Set.uIoc a b))) ∂(μ.prod μ)) =
          ∫ p : Phase × Phase, (∫ s in a..b, F (s, p)) ∂(μ.prod μ) := by
        apply integral_congr_ae
        filter_upwards with p
        rw [intervalIntegral.integral_of_le hab, Set.uIoc_of_le hab]
      calc (∫ s in a..b, (∫ p : Phase × Phase, F (s, p) ∂(μ.prod μ)))
          = ∫ s, (∫ p : Phase × Phase, F (s, p) ∂(μ.prod μ))
              ∂(volume.restrict (Set.uIoc a b)) := h1
        _ = ∫ q : ℝ × (Phase × Phase), F q
              ∂((volume.restrict (Set.uIoc a b)).prod (μ.prod μ)) :=
            (integral_prod F hFint).symm
        _ = ∫ p : Phase × Phase, (∫ s, F (s, p)
              ∂(volume.restrict (Set.uIoc a b))) ∂(μ.prod μ) :=
            integral_prod_symm F hFint
        _ = ∫ p : Phase × Phase, (∫ s in a..b, F (s, p)) ∂(μ.prod μ) := h2
    -- inner product with `Rlp`
    have hright1 : inner ℝ Rlp g =
        ∫ x, R x * (g : Phase → ℝ) x ∂μ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [MemLp.coeFn_toLp hRmem] with x hx
      rw [hx]
      simp [R, mul_comm]
    have hright2 : (∫ x, R x * (g : Phase → ℝ) x ∂μ) =
        ∫ p : Phase × Phase, Kint p.1 p.2 * (f : Phase → ℝ) p.2 * (g : Phase → ℝ) p.1
          ∂(μ.prod μ) := by
      calc (∫ x, R x * (g : Phase → ℝ) x ∂μ)
          = ∫ x, (∫ y, Kint x y * (f : Phase → ℝ) y ∂μ) * (g : Phase → ℝ) x ∂μ := rfl
        _ = ∫ x, ∫ y, Kint x y * (f : Phase → ℝ) y * (g : Phase → ℝ) x ∂μ ∂μ := by
            apply integral_congr_ae
            filter_upwards [hsec_int] with x hx
            rw [MeasureTheory.integral_mul_const]
        _ = ∫ p : Phase × Phase, Kint p.1 p.2 * (f : Phase → ℝ) p.2 * (g : Phase → ℝ) p.1
              ∂(μ.prod μ) :=
            (integral_prod (fun p : Phase × Phase =>
              Kint p.1 p.2 * (f : Phase → ℝ) p.2 * (g : Phase → ℝ) p.1)
              (op_integrable_kernel_mul hKint f g)).symm
    have hright3 : (∫ p : Phase × Phase, Kint p.1 p.2 * (f : Phase → ℝ) p.2 * (g : Phase → ℝ) p.1
          ∂(μ.prod μ)) =
        ∫ p : Phase × Phase, (∫ s in a..b,
          K s p.1 p.2 * (f : Phase → ℝ) p.2 * (g : Phase → ℝ) p.1) ∂(μ.prod μ) := by
      apply integral_congr_ae
      filter_upwards with p
      dsimp only [Kint, timeIntegratedKernel]
      -- pull the constant factors `f p.2` and `g p.1` into the interval integral
      calc (∫ s in a..b, K s p.1 p.2) * (f : Phase → ℝ) p.2 * (g : Phase → ℝ) p.1
          = ((∫ s in a..b, K s p.1 p.2) * (f : Phase → ℝ) p.2) * (g : Phase → ℝ) p.1 := rfl
        _ = (∫ s in a..b, K s p.1 p.2 * (f : Phase → ℝ) p.2) * (g : Phase → ℝ) p.1 := by
            rw [← intervalIntegral.integral_mul_const (r := (f : Phase → ℝ) p.2)]
        _ = ∫ s in a..b, K s p.1 p.2 * (f : Phase → ℝ) p.2 * (g : Phase → ℝ) p.1 := by
            rw [← intervalIntegral.integral_mul_const (r := (g : Phase → ℝ) p.1)]
    calc inner ℝ ((∫ s in a..b, T s) f) g
        = ∫ s in a..b, inner ℝ (T s f) g := hleft1
      _ = ∫ s in a..b, (∫ p : Phase × Phase,
            K s p.1 p.2 * (f : Phase → ℝ) p.2 * (g : Phase → ℝ) p.1 ∂(μ.prod μ)) := hleft2
      _ = ∫ p : Phase × Phase, (∫ s in a..b,
            K s p.1 p.2 * (f : Phase → ℝ) p.2 * (g : Phase → ℝ) p.1) ∂(μ.prod μ) := hprod_sym
      _ = ∫ p : Phase × Phase, Kint p.1 p.2 * (f : Phase → ℝ) p.2 * (g : Phase → ℝ) p.1
            ∂(μ.prod μ) := hright3.symm
      _ = ∫ x, R x * (g : Phase → ℝ) x ∂μ := hright2.symm
      _ = inner ℝ Rlp g := hright1.symm
  -- conclude equality in `L²` by non-degeneracy of the inner product
  have hop_eq : (∫ s in a..b, T s) f = Rlp := by
    apply ext_inner_right ℝ
    intro g
    exact hinner_eq g
  -- convert `L²` equality into the a.e. representation formula
  filter_upwards [MemLp.coeFn_toLp hRmem] with x hx
  have hcoe := congrArg (fun u : Lp ℝ 2 μ => (u : Phase → ℝ) x) hop_eq
  rw [hcoe]
  simpa [R] using hx


section PulledBack

variable {α T : ℝ} {f : ℝ → Phase → ℝ}

/-- The pulled-back linearised kernel is a Schur kernel on its time interval,
derived from `BaseProfile`, `IsRieszExponent` and the Vlasov frame. -/
theorem pulledBackKernel_isSchurKernel (hbase : BaseProfile α T f)
    (hα : IsRieszExponent α) {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : IsVlasovFrame α T f Φ) {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    IsSchurKernel (vlasovMeasure f 0) (pulledBackKernel α f Φ t) := by
  obtain ⟨CR, hCR, hrow, hcol⟩ := pr_pulled_bounds hbase hα hframe ht
  have hΦ : Measurable (Φ t 0) := (hframe.pushes_measure t ht).measurable
  have hLm : Measurable (Function.uncurry (linearisedKernel α f t)) :=
    pr_linK_measurable hbase ht
  have hKm : Measurable (Function.uncurry (pulledBackKernel α f Φ t)) :=
    pr_uncurry_comp_measurable hLm hΦ
  refine ⟨hKm, ⟨CR.toNNReal, Filter.Eventually.of_forall fun z => ?_⟩,
    ⟨CR.toNNReal, Filter.Eventually.of_forall fun z' => ?_⟩⟩
  · rw [ENNReal.coe_toNNReal hCR.ne]
    exact hrow z
  · rw [ENNReal.coe_toNNReal hCR.ne]
    exact hcol z'

/-- Specialisation of `representsIntegralOperator_intervalIntegral_of_schur`
to the pulled-back linearised generator on a subinterval `[a,b] ⊆ [0,T+1]`. -/
theorem representsIntegralOperator_intervalIntegral_pulledBack
    (hbase : BaseProfile α T f) (hα : IsRieszExponent α)
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame α T f Φ)
    {Tfam : ℝ → Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0)}
    (hTcont : ContinuousOn Tfam (profileTimeInterval T))
    (hrep_all : ∀ s ∈ profileTimeInterval T,
      RepresentsIntegralOperator (pulledBackKernel α f Φ s) (Tfam s))
    {a b : ℝ}
    (ha : a ∈ profileTimeInterval T) (hb : b ∈ profileTimeInterval T) (hab : a ≤ b)
    (hjoint : ∀ f' g' : Lp ℝ 2 (vlasovMeasure f 0),
      Integrable (fun q : ℝ × (Phase × Phase) =>
        pulledBackKernel α f Φ q.1 q.2.1 q.2.2 *
          (f' : Phase → ℝ) q.2.2 * (g' : Phase → ℝ) q.2.1)
        ((volume.restrict (Set.uIoc a b)).prod
          ((vlasovMeasure f 0).prod (vlasovMeasure f 0))))
    (hKint : IsHilbertSchmidtKernel (vlasovMeasure f 0)
      (timeIntegratedKernel (pulledBackKernel α f Φ) a b)) :
    RepresentsIntegralOperator
      (timeIntegratedKernel (pulledBackKernel α f Φ) a b)
      (∫ s in a..b, Tfam s) := by
  have hsub : Set.Icc a b ⊆ profileTimeInterval T := by
    intro s hs
    exact ⟨ha.1.trans hs.1, hs.2.trans hb.2⟩
  exact representsIntegralOperator_intervalIntegral_of_schur
    (μ := vlasovMeasure f 0) (K := fun s => pulledBackKernel α f Φ s)
    (T := Tfam) hab (hTcont.mono hsub)
    (fun s hs => hrep_all s (hsub hs))
    (fun s hs => pulledBackKernel_isSchurKernel hbase hα hframe (hsub hs))
    hjoint hKint

end PulledBack

end TimeIntegralRepresentation

end RieszChaos.ProofsB
