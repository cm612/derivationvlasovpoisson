module

public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Slutsky for a deterministic convergent shift, with varying laws (Gau step 2b)

Mathlib's Slutsky lemmas assume one fixed measure for the perturbed sequence. Here the laws
`P n` vary with `n`, so the shift is handled through characteristic functions: a deterministic
shift multiplies the characteristic function by a unimodular phase. -/

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory
open scoped ComplexConjugate

namespace RieszChaos.ProofsB

section Slut

variable {ι : Type} [Fintype ι]

lemma gau_charFun_map_add_const {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {V : Ω → EuclideanSpace ℝ ι} (hV : AEMeasurable V P) (s t : EuclideanSpace ℝ ι) :
    charFun (P.map (fun ω => V ω + s)) t =
      Complex.exp ((inner ℝ s t : ℝ) * Complex.I) * charFun (P.map V) t := by
  have hVs : AEMeasurable (fun ω => V ω + s) P := hV.add_const s
  rw [charFun_apply, charFun_apply,
    integral_map hVs
      (Continuous.aestronglyMeasurable (by fun_prop)),
    integral_map hV (Continuous.aestronglyMeasurable (by fun_prop)),
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [inner_add_left, Complex.ofReal_add, add_mul, Complex.exp_add]
  ring

/-- Slutsky for a deterministic convergent shift, for laws varying with `n`. -/
theorem gau_slutsky_det {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ∀ n, Ω n → (ι → ℝ)} {Y : Ω' → (ι → ℝ)}
    (hX : TendstoInDistribution X atTop Y P P') (S : ℕ → (ι → ℝ)) (c : ι → ℝ)
    (hS : Tendsto S atTop (𝓝 c)) :
    TendstoInDistribution (fun n ω => X n ω + S n) atTop (fun ω => Y ω + c) P P' := by
  set eι : (ι → ℝ) ≃L[ℝ] EuclideanSpace ℝ ι := (EuclideanSpace.equiv ι ℝ).symm with heι
  have hXm : ∀ n, AEMeasurable (fun ω => eι (X n ω)) (P n) := fun n =>
    eι.continuous.measurable.comp_aemeasurable (hX.forall_aemeasurable n)
  have hYm : AEMeasurable (fun ω => eι (Y ω)) P' :=
    eι.continuous.measurable.comp_aemeasurable hX.aemeasurable_limit
  have hX' : TendstoInDistribution (fun n ω => eι (X n ω)) atTop (fun ω => eι (Y ω)) P P' :=
    hX.continuous_comp eι.continuous
  have hconv : ∀ t : EuclideanSpace ℝ ι, Tendsto
      (fun n => charFun ((P n).map (fun ω => eι (X n ω))) t) atTop
      (𝓝 (charFun (P'.map (fun ω => eι (Y ω))) t)) :=
    fun t => hX'.tendsto_charFun t
  have hXS : ∀ n, AEMeasurable (fun ω => eι (X n ω + S n)) (P n) := fun n =>
    eι.continuous.measurable.comp_aemeasurable ((hX.forall_aemeasurable n).add_const _)
  have hYc : AEMeasurable (fun ω => eι (Y ω + c)) P' :=
    eι.continuous.measurable.comp_aemeasurable (hX.aemeasurable_limit.add_const c)
  have htarget : ∀ t : EuclideanSpace ℝ ι, Tendsto
      (fun n => charFun ((P n).map (fun ω => eι (X n ω + S n))) t) atTop
      (𝓝 (charFun (P'.map (fun ω => eι (Y ω + c))) t)) := by
    intro t
    have hid : ∀ n, charFun ((P n).map (fun ω => eι (X n ω + S n))) t =
        Complex.exp ((inner ℝ (eι (S n)) t : ℝ) * Complex.I) *
          charFun ((P n).map (fun ω => eι (X n ω))) t := by
      intro n
      have h1 : (fun ω => eι (X n ω + S n)) = fun ω => eι (X n ω) + eι (S n) := by
        funext ω
        rw [map_add]
      rw [h1]
      exact gau_charFun_map_add_const (P n) (hXm n) _ t
    have hidY : charFun (P'.map (fun ω => eι (Y ω + c))) t =
        Complex.exp ((inner ℝ (eι c) t : ℝ) * Complex.I) *
          charFun (P'.map (fun ω => eι (Y ω))) t := by
      have h1 : (fun ω => eι (Y ω + c)) = fun ω => eι (Y ω) + eι c := by
        funext ω
        rw [map_add]
      rw [h1]
      exact gau_charFun_map_add_const P' hYm _ t
    rw [hidY]
    simp_rw [hid]
    have hcont : Continuous (fun v : ι → ℝ =>
        Complex.exp ((inner ℝ (eι v) t : ℝ) * Complex.I)) := by
      fun_prop
    exact ((hcont.tendsto c).comp hS).mul (hconv t)
  have hfin : TendstoInDistribution (fun n ω => eι (X n ω + S n)) atTop
      (fun ω => eι (Y ω + c)) P P' :=
    TendstoInDistribution.of_tendsto_charFun hXS hYc htarget
  have hcomp : ∀ x : ι → ℝ, (EuclideanSpace.equiv ι ℝ) (eι x) = x := fun x => by
    rw [heι]
    exact (EuclideanSpace.equiv ι ℝ).apply_symm_apply x
  exact TendstoInDistribution.congr (fun n => ae_of_all _ fun ω => hcomp (X n ω + S n))
    (ae_of_all _ fun ω => hcomp (Y ω + c))
    (hfin.continuous_comp (EuclideanSpace.equiv ι ℝ).continuous)

end Slut

end RieszChaos.ProofsB
