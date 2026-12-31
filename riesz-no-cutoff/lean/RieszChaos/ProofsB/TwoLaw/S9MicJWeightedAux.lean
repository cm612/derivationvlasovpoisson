module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.S9.MicJWeightedAux
public import RieszChaos.ProofsB.TwoLaw.ProofsBeApplyCent

/-! Version for two laws of
`RieszChaos.ProofsB.S9.MicJWeightedAux`:
the paths and the field are those of the profile `f`, the particles are sampled
from `lawN N`, and the estimates for one particle hold for a majorant `lawD`. See `TwoLawBase`. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace BigOperators

open RieszChaos RieszChaos.ProofsB.TwoLaw

namespace RieszChaos

variable {α T : ℝ} {f : ℝ → Phase → ℝ}

noncomputable def predictionJWeightedExpectation_gen (lawD : ℝ → Phase → ℝ) (f : ℝ → Phase → ℝ) (α : ℝ) (C : ℝ)
    (row : ScalesRow) (N : ℕ) (lval : ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (z : Phase) (ζ : Pos) : ℝ :=
  ∫ z' : Phase, predictionJAt C row N lval Φ s z z' *
    ‖rieszKernel α (position z' - ζ)‖ ∂(vlasovMeasure lawD s)

lemma predictionM_mul_kernel_integrable_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    (hbase : GPack α T f lawN lawD) (flow : IndependentVlasovFlow α T f)
    (hframe : IsVlasovFrame α T f flow.Φ)
    (hα : IsRieszExponent α) (row : ScalesRow) (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
    (hlh : lval ≤ signH row N) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (z : Phase) (ζ : Pos) (u : ℝ) :
    Integrable (fun z' : Phase =>
      predictionM row N lval
        (position (independentRel flow.Φ s u z z'))
        (velocity (independentRel flow.Φ s u z z')) *
      ‖rieszKernel α (position z' - ζ)‖) (vlasovMeasure lawD s) := by
  have hsprof : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have hprob : IsFiniteMeasure (vlasovMeasure lawD s) :=
    hbase.isFinite hsprof
  have hKint : Integrable (fun z' : Phase => ‖rieszKernel α (position z' - ζ)‖)
      (vlasovMeasure lawD s) := by
    obtain ⟨CK, hCK0, hCK⟩ := RieszChaos.Proofs.be_K_norm_bound_gen hbase hα
    have h := hCK s hsprof ζ
    simpa [position] using h.1
  have hMjoint := measurable_predictionM_snd (flow := flow) (s := s)
    (row := row) (N := N) (lval := lval) (z₁ := z)
  have hMmeas : Measurable (fun z' : Phase =>
      predictionM row N lval
        (position (independentRel flow.Φ s u z z'))
        (velocity (independentRel flow.Φ s u z z'))) := by
    have hmap : Measurable (fun z' : Phase => (u, z')) := by
      have hc : Measurable (fun _ : Phase => u) := measurable_const
      exact hc.prodMk measurable_id
    have hcomp := hMjoint.comp (f := fun z' : Phase => (u, z')) hmap
    simpa [Function.comp_def] using hcomp
  have hKmeas : Measurable (fun z' : Phase => ‖rieszKernel α (position z' - ζ)‖) :=
    ((RieszChaos.Proofs.pr_rieszKernel_measurable α).comp
      (measurable_fst.sub measurable_const)).norm
  have hbound : ∀ z' : Phase,
      ‖predictionM row N lval
          (position (independentRel flow.Φ s u z z'))
          (velocity (independentRel flow.Φ s u z z')) *
        ‖rieszKernel α (position z' - ζ)‖‖ ≤
      (1 + lval ^ (-3 + (row.d : ℝ))) *
        ‖rieszKernel α (position z' - ζ)‖ := by
    intro z'
    have hMnn := predictionM_nonneg row hN hl
      (position (independentRel flow.Φ s u z z'))
      (velocity (independentRel flow.Φ s u z z'))
    have hKnn : 0 ≤ ‖rieszKernel α (position z' - ζ)‖ := norm_nonneg _
    have hMle := predictionM_le row hrow hN hl hlh
      (position (independentRel flow.Φ s u z z'))
      (velocity (independentRel flow.Φ s u z z'))
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hMnn hKnn)]
    exact mul_le_mul_of_nonneg_right hMle hKnn
  refine Integrable.mono' (hKint.const_mul _)
    (hMmeas.mul hKmeas).aestronglyMeasurable (Eventually.of_forall hbound)

lemma predictionJCoeff_mul_kernel_integrable_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    (hbase : GPack α T f lawN lawD) (flow : IndependentVlasovFlow α T f)
    (hframe : IsVlasovFrame α T f flow.Φ)
    (hα : IsRieszExponent α) (row : ScalesRow) (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
    (hlh : lval ≤ signH row N) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (z : Phase) (ζ : Pos) (u : ℝ) :
    Integrable (fun z' : Phase =>
      predictionJCoeff row N lval flow.Φ s z z' u *
        ‖rieszKernel α (position z' - ζ)‖) (vlasovMeasure lawD s) := by
  have hsprof : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have hprob : IsFiniteMeasure (vlasovMeasure lawD s) :=
    hbase.isFinite hsprof
  have hKint : Integrable (fun z' : Phase => ‖rieszKernel α (position z' - ζ)‖)
      (vlasovMeasure lawD s) := by
    obtain ⟨CK, hCK0, hCK⟩ := RieszChaos.Proofs.be_K_norm_bound_gen hbase hα
    have h := hCK s hsprof ζ
    simpa [position] using h.1
  have hCjoint := measurable_predictionJCoeff_snd (flow := flow) (s := s)
    (row := row) (N := N) hN hl z
  have hCmeas : Measurable (fun z' : Phase =>
      predictionJCoeff row N lval flow.Φ s z z' u) := by
    have hmap : Measurable (fun z' : Phase => (u, z')) := by
      have hc : Measurable (fun _ : Phase => u) := measurable_const
      exact hc.prodMk measurable_id
    have hcomp := hCjoint.comp (f := fun z' : Phase => (u, z')) hmap
    simpa [Function.comp_def] using hcomp
  have hKmeas : Measurable (fun z' : Phase => ‖rieszKernel α (position z' - ζ)‖) :=
    ((RieszChaos.Proofs.pr_rieszKernel_measurable α).comp
      (measurable_fst.sub measurable_const)).norm
  have hCbound : ∀ z' : Phase,
      predictionJCoeff row N lval flow.Φ s z z' u ≤
        1 / (predictionTheta row N lval * lval ^ (2 - (row.d : ℝ))) :=
    fun z' => predictionJCoeff_le row hrow hN hl hlh flow.Φ s z z' u
  have hθpos : 0 < predictionTheta row N lval := predictionTheta_pos row hN hl
  have hCcoeff_nn : 0 ≤ 1 / (predictionTheta row N lval * lval ^ (2 - (row.d : ℝ))) := by
    have hexp : 0 ≤ 2 - (row.d : ℝ) := by
      have hd1 := predictionRow_d_lt_one row hrow
      linarith
    have hdenpos : 0 < predictionTheta row N lval * lval ^ (2 - (row.d : ℝ)) :=
      mul_pos hθpos (Real.rpow_pos_of_pos hl _)
    positivity
  have hbound : ∀ z' : Phase,
      ‖predictionJCoeff row N lval flow.Φ s z z' u *
          ‖rieszKernel α (position z' - ζ)‖‖ ≤
        (1 / (predictionTheta row N lval * lval ^ (2 - (row.d : ℝ)))) *
          ‖rieszKernel α (position z' - ζ)‖ := by
    intro z'
    have hCnn := predictionJCoeff_nonneg row hN hl flow.Φ s z z' u
    have hKnn : 0 ≤ ‖rieszKernel α (position z' - ζ)‖ := norm_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hCnn hKnn)]
    exact mul_le_mul_of_nonneg_right (hCbound z') hKnn
  refine Integrable.mono' (hKint.const_mul _)
    (hCmeas.mul hKmeas).aestronglyMeasurable (Eventually.of_forall hbound)

lemma predictionJWeightedExpectation_eq_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    (hbase : GPack α T f lawN lawD) (flow : IndependentVlasovFlow α T f)
    (hframe : IsVlasovFrame α T f flow.Φ) (hα : IsRieszExponent α)
    (row : ScalesRow) (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N)
    {lval : ℝ} (hl : 0 < lval) (hlh : lval ≤ signH row N)
    (C : ℝ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (z : Phase) (ζ : Pos) :
    predictionJWeightedExpectation_gen lawD f α C row N lval flow.Φ s z ζ =
      (C / (N : ℝ)) *
        ∫ u in (0 : ℝ)..(signH row N),
          (∫ z' : Phase,
            predictionJBracket row N lval flow.Φ s z z' u *
              ‖rieszKernel α (position z' - ζ)‖ ∂(vlasovMeasure lawD s)) := by
  have hh0 : 0 ≤ signH row N := (signH_pos' row hN).le
  have hsprof : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  haveI hprob : IsFiniteMeasure (vlasovMeasure lawD s) :=
    hbase.isFinite hsprof
  let Kfun : Phase → ℝ := fun z' => ‖rieszKernel α (position z' - ζ)‖
  let Bfun : ℝ → Phase → ℝ := fun u z' =>
    predictionJBracket row N lval flow.Φ s z z' u
  have hKint : Integrable Kfun (vlasovMeasure lawD s) := by
    obtain ⟨CK, hCK0, hCK⟩ := RieszChaos.Proofs.be_K_norm_bound_gen hbase hα
    have h := hCK s hsprof ζ
    
    simpa [Kfun, position] using h.1
  have hKmeas : Measurable Kfun :=
    ((RieszChaos.Proofs.pr_rieszKernel_measurable α).comp
      (measurable_fst.sub measurable_const)).norm
  have hMbar_nn : 0 ≤ 1 + lval ^ (-3 + (row.d : ℝ)) := by
    have := Real.rpow_nonneg hl.le (-3 + (row.d : ℝ))
    positivity
  let Mbar : ℝ := 1 + lval ^ (-3 + (row.d : ℝ))
  have hBjoint : Measurable (fun p : ℝ × Phase => Bfun p.1 p.2) :=
    measurable_predictionJBracket_snd (flow := flow) (s := s)
      (row := row) (N := N) hN hl z
  have hBmeas : Measurable (fun p : ℝ × Phase =>
      Bfun p.1 p.2 * Kfun p.2) :=
    hBjoint.mul (hKmeas.comp measurable_snd)
  haveI hfinU : IsFiniteMeasure (volume.restrict (Set.uIoc (0 : ℝ) (signH row N))) := by
    rw [uIoc_of_le hh0]
    exact Real.isFiniteMeasure_restrict_Ioc 0 (signH row N)
  let νu : Measure ℝ := volume.restrict (Set.uIoc (0 : ℝ) (signH row N))
  have hVint : Integrable (fun _ : ℝ => (65 * signH row N * Mbar)) νu :=
    integrable_const _
  have hProdInt : Integrable (Function.uncurry (fun u z' => Bfun u z' * Kfun z'))
      (νu.prod (vlasovMeasure lawD s)) := by
    refine Integrable.mono' (hVint.mul_prod hKint) hBmeas.aestronglyMeasurable ?_
    have hae_mem : ∀ᵐ p ∂(νu.prod (vlasovMeasure lawD s)),
        p.1 ∈ Set.uIoc (0 : ℝ) (signH row N) := by
      have hset : MeasurableSet {p : ℝ × Phase |
          p.1 ∈ Set.uIoc (0 : ℝ) (signH row N)} :=
        measurableSet_uIoc.preimage measurable_fst
      refine (Measure.ae_prod_mem_iff_ae_ae_mem hset).2 ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
      exact ae_of_all _ (fun _ => hu)
    filter_upwards [hae_mem] with p hp
    rw [uIoc_of_le hh0] at hp
    have huI : p.1 ∈ Set.Icc (0 : ℝ) (signH row N) :=
      ⟨le_of_lt hp.1, hp.2⟩
    have hBnn : 0 ≤ Bfun p.1 p.2 :=
      predictionJBracket_nonneg hN hl flow.Φ s z p.2 huI.1 huI.2
    have hKnn : 0 ≤ Kfun p.2 := norm_nonneg _
    have hBle : Bfun p.1 p.2 ≤ 65 * signH row N * Mbar := by
      have h := predictionJBracket_le hrow hN hl hlh
        (position (independentRel flow.Φ s p.1 z p.2))
        (velocity (independentRel flow.Φ s p.1 z p.2)) huI.1 huI.2
      have hMle := predictionM_le row hrow hN hl hlh
        (position (independentRel flow.Φ s p.1 z p.2))
        (velocity (independentRel flow.Φ s p.1 z p.2))
      have h2 : 65 * signH row N *
          predictionM row N lval
            (position (independentRel flow.Φ s p.1 z p.2))
            (velocity (independentRel flow.Φ s p.1 z p.2)) ≤
          65 * signH row N * Mbar :=
        mul_le_mul_of_nonneg_left hMle (by positivity)
      exact (by simpa [Bfun, predictionJBracket, Mbar] using h.trans h2)
    calc ‖Bfun p.1 p.2 * Kfun p.2‖
        = Bfun p.1 p.2 * Kfun p.2 := by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hBnn hKnn)]
      _ ≤ (65 * signH row N * Mbar) * Kfun p.2 :=
          mul_le_mul_of_nonneg_right hBle hKnn
  have hinner_eq : ∀ z' : Phase,
      (∫ u in (0 : ℝ)..(signH row N), Bfun u z') * Kfun z' =
        ∫ u in (0 : ℝ)..(signH row N), Bfun u z' * Kfun z' := by
    intro z'
    exact (intervalIntegral.integral_mul_const (Kfun z') (fun u => Bfun u z')).symm
  have hswap := MeasureTheory.intervalIntegral_integral_swap
    (μ := vlasovMeasure lawD s) (a := (0 : ℝ)) (b := signH row N)
    (f := fun u z' => Bfun u z' * Kfun z') hProdInt
  unfold predictionJWeightedExpectation_gen
  calc
    ∫ z' : Phase, predictionJAt C row N lval flow.Φ s z z' * Kfun z'
        ∂(vlasovMeasure lawD s)
      = ∫ z' : Phase,
          ((C / (N : ℝ)) * ∫ u in (0 : ℝ)..(signH row N), Bfun u z') *
            Kfun z' ∂(vlasovMeasure lawD s) := by
        simp [predictionJAt, Kfun, Bfun]
    _ = (C / (N : ℝ)) * ∫ z' : Phase,
          (∫ u in (0 : ℝ)..(signH row N), Bfun u z') * Kfun z'
            ∂(vlasovMeasure lawD s) := by
        have hfun : (fun z' : Phase =>
            ((C / (N : ℝ)) * ∫ u in (0 : ℝ)..(signH row N), Bfun u z') * Kfun z') =
            fun z' => (C / (N : ℝ)) *
              ((∫ u in (0 : ℝ)..(signH row N), Bfun u z') * Kfun z') := by
          funext z'; ring
        rw [hfun, integral_const_mul]
    _ = (C / (N : ℝ)) * ∫ z' : Phase,
          (∫ u in (0 : ℝ)..(signH row N), Bfun u z' * Kfun z')
            ∂(vlasovMeasure lawD s) := by
        congr 1
        exact integral_congr_ae (Eventually.of_forall fun z' => hinner_eq z')
    _ = (C / (N : ℝ)) *
          ∫ u in (0 : ℝ)..(signH row N),
            ∫ z' : Phase, Bfun u z' * Kfun z' ∂(vlasovMeasure lawD s) := by
        rw [hswap]

end RieszChaos
