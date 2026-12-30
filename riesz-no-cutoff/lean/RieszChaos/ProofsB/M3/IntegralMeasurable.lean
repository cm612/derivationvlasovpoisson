module

public import RieszChaos.ProofsB.M3.IntegralJets
public import RieszChaos.ProofsB.M3.MarkMeasurable

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set

variable {A E G : Type*} [MeasurableSpace A]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

private theorem mthree_finite_dimensional_jet (k : ℕ) :
    FiniteDimensional ℝ (E [×k]→L[ℝ] G) := by
  induction k with
  | zero =>
    exact (continuousMultilinearCurryFin0 ℝ E G).symm.toLinearEquiv.finiteDimensional
  | succ k ih =>
    let _ := ih
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => E) G).symm
      |>.toLinearEquiv.finiteDimensional

private theorem mthree_second_countable_of_finite_dimensional {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] :
    SecondCountableTopology V :=
  (Module.finBasis ℝ V).equivFun.toContinuousLinearEquiv.toHomeomorph.isEmbedding
    |>.secondCountableTopology

noncomputable local instance (k : ℕ) : MeasurableSpace (E [×k]→L[ℝ] G) := borel _
local instance (k : ℕ) : BorelSpace (E [×k]→L[ℝ] G) := ⟨rfl⟩

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace G] [BorelSpace G]

/-- Joint measurability propagates to the jets of a family whose parameter
slices are smooth, even when the derivatives are not jointly continuous. -/
theorem mthree_measurable_iteratedFDeriv {F : A → E → G}
    (hm : Measurable (Function.uncurry F)) {n : ℕ}
    (hF : ∀ a, ContDiff ℝ n (F a)) :
    ∀ k ≤ n, Measurable (fun p : A × E => iteratedFDeriv ℝ k (F p.1) p.2) := by
  intro k
  induction k with
  | zero =>
    intro _
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    exact (continuousMultilinearCurryFin0 ℝ E G).symm.continuous.measurable.comp hm
  | succ k ih =>
    intro hk
    let _ : FiniteDimensional ℝ (E [×k]→L[ℝ] G) := mthree_finite_dimensional_jet k
    let _ : SecondCountableTopology (E [×k]→L[ℝ] G) :=
      mthree_second_countable_of_finite_dimensional
    let H := fun a : A => iteratedFDeriv ℝ k (F a)
    have hHm : Measurable (Function.uncurry H) := ih (k.le_succ.trans hk)
    have hHd (a : A) : Differentiable ℝ (H a) :=
      (hF a).differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_of_succ_le hk)
    simp only [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => E) G).symm
      |>.continuous.measurable.comp (mthree_measurable_fderiv hHm hHd)

/-- Derivative measurability on the integration interval follows from joint
measurability of the integrand and smoothness of its phase slices. -/
theorem mthree_interval_integral_measurable_jets {n : ℕ} {h : ℝ} (hh : 0 ≤ h)
    {F : ℝ → E → G} (hFm : Measurable (Function.uncurry F))
    (hF : ∀ u ∈ Icc 0 h, ContDiff ℝ n (F u))
    (q : E) (k : ℕ) (hk : k ≤ n) :
    AEStronglyMeasurable (fun u => iteratedFDeriv ℝ k (F u) q)
      (volume.restrict (Ioc 0 h)) := by
  let c := fun u : ℝ => max 0 (min u h)
  have hc (u : ℝ) : c u ∈ Icc 0 h := ⟨le_max_left _ _, max_le hh (min_le_right _ _)⟩
  let Fc := fun u => F (c u)
  have hFcm : Measurable (Function.uncurry Fc) :=
    hFm.comp ((measurable_const.max (measurable_fst.min measurable_const)).prodMk measurable_snd)
  have hm := mthree_measurable_iteratedFDeriv hFcm (fun u => hF (c u) (hc u)) k hk
  let _ : FiniteDimensional ℝ (E [×k]→L[ℝ] G) := mthree_finite_dimensional_jet k
  let _ : SecondCountableTopology (E [×k]→L[ℝ] G) :=
    mthree_second_countable_of_finite_dimensional
  have hmq : Measurable (fun u => iteratedFDeriv ℝ k (Fc u) q) :=
    hm.comp (measurable_id.prodMk measurable_const)
  refine hmq.aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with u hu
  simp only [Fc, c, min_eq_left hu.2, max_eq_right hu.1.le]

end RieszChaos.ProofsB
