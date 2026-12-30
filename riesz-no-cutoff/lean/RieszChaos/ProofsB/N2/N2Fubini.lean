module

public import RieszChaos.ProofsB.N2.N2RowAux

/-!
# N2: Fubini reduction for squared time integrals of indicators

One-variable analogue of `integral_sq_visitIndicator_eq`: the integral of the
square of a time integral of set indicators equals the double time integral of
the intersection measures.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProductSpace ENNReal BigOperators

namespace RieszChaos.N2

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB

lemma integral_sq_timeIndicator_eq {μ : Measure Phase} [IsProbabilityMeasure μ]
    {E : ℝ → Set Phase} {L : ℝ} (hL : 0 ≤ L)
    (hEjoint : MeasurableSet {q : ℝ × Phase | q.2 ∈ E q.1}) :
    ∫ x : Phase, (∫ u in (0:ℝ)..L, (E u).indicator (fun _ => (1:ℝ)) x ∂volume) ^ 2 ∂μ
      = ∫ u in (0:ℝ)..L, ∫ u' in (0:ℝ)..L, μ.real (E u ∩ E u') ∂volume ∂volume := by
  classical
  let ν : Measure ℝ := volume.restrict (Set.Ioc 0 L)
  have hvol : volume (Set.Ioc (0:ℝ) L) ≠ ⊤ := by rw [Real.volume_Ioc]; simp
  haveI hνfin : IsFiniteMeasure ν := isFiniteMeasure_restrict.2 hvol
  let S : Set (ℝ × Phase) := {q | q.2 ∈ E q.1}
  have hSmeas : MeasurableSet S := hEjoint
  let g : ℝ × Phase → ℝ := fun q => S.indicator (fun _ => (1:ℝ)) q
  have hgmeas : Measurable g := measurable_const.indicator hSmeas
  have hgbound : ∀ q, ‖g q‖ ≤ 1 := by
    intro q
    rw [Real.norm_eq_abs]
    by_cases hq : q ∈ S
    · simp [g, hq]
    · simp [g, hq]
  have hgint : Integrable g (ν.prod μ) :=
    Integrable.of_bound hgmeas.aestronglyMeasurable 1 (Eventually.of_forall hgbound)
  have hEmeas : ∀ u : ℝ, MeasurableSet (E u) := by
    intro u
    have hpre : Measurable (fun x : Phase => (u, x)) :=
      measurable_const.prodMk measurable_id
    have := hSmeas.preimage hpre
    simpa [S, Set.mem_preimage] using this
  -- convert the target to ν-integrals
  have hLconv : ∀ x : Phase,
      ∫ u in (0:ℝ)..L, (E u).indicator (fun _ => (1:ℝ)) x ∂volume =
        ∫ u : ℝ, g (u, x) ∂ν := by
    intro x
    rw [intervalIntegral.integral_of_le hL]
    rfl
  have htarget : ∫ x : Phase,
        (∫ u in (0:ℝ)..L, (E u).indicator (fun _ => (1:ℝ)) x ∂volume) ^ 2 ∂μ =
      ∫ x : Phase, (∫ u : ℝ, g (u, x) ∂ν) ^ 2 ∂μ := by
    congr 1
    funext x
    rw [hLconv x]
  rw [htarget]
  have hRconv : (∫ u in (0:ℝ)..L, ∫ u' in (0:ℝ)..L, μ.real (E u ∩ E u') ∂volume ∂volume) =
      ∫ u : ℝ, ∫ u' : ℝ, μ.real (E u ∩ E u') ∂ν ∂ν := by
    rw [intervalIntegral.integral_of_le hL]
    congr 1
    funext u
    rw [intervalIntegral.integral_of_le hL]
  rw [hRconv]
  -- step 1: pointwise square identity
  have hpt : ∀ x : Phase, (∫ u : ℝ, g (u, x) ∂ν) ^ 2 =
      ∫ u : ℝ, ∫ u' : ℝ, g (u, x) * g (u', x) ∂ν ∂ν := by
    intro x
    let fx : ℝ → ℝ := fun u => g (u, x)
    have hfx_meas : Measurable fx :=
      hgmeas.comp (measurable_id.prodMk measurable_const)
    have hfx_int : Integrable fx ν :=
      Integrable.of_bound hfx_meas.aestronglyMeasurable 1
        (Eventually.of_forall fun u => hgbound (u, x))
    have hprod_meas : Measurable (fun q : ℝ × ℝ => fx q.1 * fx q.2) :=
      (hfx_meas.comp measurable_fst).mul (hfx_meas.comp measurable_snd)
    have hprod_bound : ∀ q : ℝ × ℝ, ‖fx q.1 * fx q.2‖ ≤ 1 := by
      intro q
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_one₀ (by simpa [Real.norm_eq_abs] using hgbound (q.1, x))
        (abs_nonneg _) (by simpa [Real.norm_eq_abs] using hgbound (q.2, x))
    have hprod_int : Integrable (fun q : ℝ × ℝ => fx q.1 * fx q.2) (ν.prod ν) :=
      Integrable.of_bound hprod_meas.aestronglyMeasurable 1 (Eventually.of_forall hprod_bound)
    have hsep := MeasureTheory.integral_prod_mul (μ := ν) (ν := ν)
      (f := fx) (g := fx)
    have hiter := MeasureTheory.integral_prod
      (μ := ν) (ν := ν) (f := fun q : ℝ × ℝ => fx q.1 * fx q.2) hprod_int
    calc (∫ u : ℝ, g (u, x) ∂ν) ^ 2
        = (∫ u : ℝ, fx u ∂ν) * (∫ u' : ℝ, fx u' ∂ν) := by
          rw [sq]
      _ = ∫ q : ℝ × ℝ, fx q.1 * fx q.2 ∂(ν.prod ν) := hsep.symm
      _ = ∫ u : ℝ, ∫ u' : ℝ, g (u, x) * g (u', x) ∂ν ∂ν := hiter
  -- step 2: triple Fubini
  let H : (ℝ × ℝ) × Phase → ℝ := fun q => g (q.1.1, q.2) * g (q.1.2, q.2)
  have hHmeas : Measurable H := by
    have h1 : Measurable (fun q : (ℝ × ℝ) × Phase => g (q.1.1, q.2)) :=
      hgmeas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    have h2 : Measurable (fun q : (ℝ × ℝ) × Phase => g (q.1.2, q.2)) :=
      hgmeas.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    exact h1.mul h2
  have hHbound : ∀ q, ‖H q‖ ≤ 1 := by
    intro q
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_one₀ (by simpa [Real.norm_eq_abs] using hgbound (q.1.1, q.2))
      (abs_nonneg _) (by simpa [Real.norm_eq_abs] using hgbound (q.1.2, q.2))
  have hHint : Integrable H ((ν.prod ν).prod μ) :=
    Integrable.of_bound hHmeas.aestronglyMeasurable 1 (Eventually.of_forall hHbound)
  -- left-hand side via swapping
  have hleft : ∫ x : Phase, (∫ u : ℝ, g (u, x) ∂ν) ^ 2 ∂μ =
      ∫ q : (ℝ × ℝ) × Phase, H q ∂((ν.prod ν).prod μ) := by
    have hL : ∫ x : Phase, ∫ p : ℝ × ℝ,
          H (p, x) ∂(ν.prod ν) ∂μ =
        ∫ q : (ℝ × ℝ) × Phase, H q ∂((ν.prod ν).prod μ) :=
      (MeasureTheory.integral_prod_symm (μ := ν.prod ν) (ν := μ) H hHint).symm
    have hptx : ∀ x : Phase, (∫ u : ℝ, g (u, x) ∂ν) ^ 2 =
        ∫ p : ℝ × ℝ, H (p, x) ∂(ν.prod ν) := by
      intro x
      rw [hpt x]
      have hx_int : Integrable (fun p : ℝ × ℝ => H (p, x)) (ν.prod ν) := by
        refine Integrable.of_bound ?_ 1 (Eventually.of_forall fun p => hHbound (p, x))
        exact hHmeas.comp (measurable_id.prodMk measurable_const) |>.aestronglyMeasurable
      have hiter := MeasureTheory.integral_prod (μ := ν) (ν := ν)
        (f := fun p : ℝ × ℝ => H (p, x)) hx_int
      simpa [H] using hiter.symm
    calc ∫ x : Phase, (∫ u : ℝ, g (u, x) ∂ν) ^ 2 ∂μ
        = ∫ x : Phase, ∫ p : ℝ × ℝ, H (p, x) ∂(ν.prod ν) ∂μ := by
          congr 1; funext x; exact hptx x
      _ = ∫ q : (ℝ × ℝ) × Phase, H q ∂((ν.prod ν).prod μ) := hL
  -- right-hand side via integrating x first
  have hright : ∫ u : ℝ, ∫ u' : ℝ, μ.real (E u ∩ E u') ∂ν ∂ν =
      ∫ q : (ℝ × ℝ) × Phase, H q ∂((ν.prod ν).prod μ) := by
    have hinner : ∀ p : ℝ × ℝ, ∫ x : Phase, H (p, x) ∂μ =
        μ.real (E p.1 ∩ E p.2) := by
      intro p
      have hEq : (fun x : Phase => H (p, x)) =
          (E p.1 ∩ E p.2).indicator (1 : Phase → ℝ) := by
        funext x
        dsimp only [H, g, S]
        by_cases h1 : x ∈ E p.1 <;> by_cases h2 : x ∈ E p.2 <;> simp [h1, h2]
      rw [hEq, MeasureTheory.integral_indicator_one ((hEmeas p.1).inter (hEmeas p.2))]
    have hFprod := MeasureTheory.integral_prod (μ := ν.prod ν) (ν := μ)
      (f := H) hHint
    have hparam_meas : AEStronglyMeasurable
        (fun p : ℝ × ℝ => μ.real (E p.1 ∩ E p.2)) (ν.prod ν) := by
      have h := hHmeas.aestronglyMeasurable (μ := (ν.prod ν).prod μ)
      have hint := AEStronglyMeasurable.integral_prod_right'
        (μ := ν.prod ν) (ν := μ) (f := H) h
      simpa [hinner] using hint
    have hparam_bound : ∀ᵐ p ∂(ν.prod ν), ‖μ.real (E p.1 ∩ E p.2)‖ ≤ 1 := by
      filter_upwards with p
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
      have hle : μ.real (E p.1 ∩ E p.2) ≤ μ.real Set.univ :=
        measureReal_mono (Set.subset_univ _)
      have hμ1 : μ.real Set.univ = 1 := by rw [measureReal_def]; simp
      linarith
    have hparam_int : Integrable (fun p : ℝ × ℝ => μ.real (E p.1 ∩ E p.2)) (ν.prod ν) :=
      Integrable.of_bound hparam_meas 1 hparam_bound
    have hiter := MeasureTheory.integral_prod (μ := ν) (ν := ν)
      (f := fun p : ℝ × ℝ => μ.real (E p.1 ∩ E p.2)) hparam_int
    calc ∫ u : ℝ, ∫ u' : ℝ, μ.real (E u ∩ E u') ∂ν ∂ν
        = ∫ p : ℝ × ℝ, μ.real (E p.1 ∩ E p.2) ∂(ν.prod ν) := hiter.symm
      _ = ∫ p : ℝ × ℝ, ∫ x : Phase, H (p, x) ∂μ ∂(ν.prod ν) := by
          congr 1; funext p; exact (hinner p).symm
      _ = ∫ q : (ℝ × ℝ) × Phase, H q ∂((ν.prod ν).prod μ) := hFprod.symm
  rw [hleft, hright]

end RieszChaos.N2
