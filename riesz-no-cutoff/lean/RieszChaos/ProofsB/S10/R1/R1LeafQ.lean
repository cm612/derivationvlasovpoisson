module

public import RieszChaos.ProofsB.S10.R1.R1Meas
public import RieszChaos.ProofsB.S10.R1.R1Fubini
public import RieszChaos.ProofsB.S10.R1.R1LeafJ

@[expose] public section
/-!
# Leaf bounds for the S10 `r = 1` row from S9, S2 and the kernel integral
-/

open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology

namespace RieszChaos.ProofsB.S10.R1

open RieszChaos RieszChaos.ProofsB
/-- `|K(z - z') - Q_b(z - z')|` as a function of two phases. -/
noncomputable def Qdiff (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow) (N : ℕ) (lval : ℝ)
    (z z' : Phase) : ℝ :=
  ‖rieszKernel α (position z - position z') -
    predictionQ α χ row N lval (position z - position z')
      (velocity z - velocity z')‖

/-- `|K(z - z')|` as a function of two phases. -/
noncomputable def Kforce (α : ℝ) (z z' : Phase) : ℝ :=
  ‖rieszKernel α (position z - position z')‖

lemma Qdiff_nonneg (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow) (N : ℕ) (lval : ℝ)
    (z z' : Phase) : 0 ≤ Qdiff α χ row N lval z z' := norm_nonneg _

lemma Kforce_nonneg (α : ℝ) (z z' : Phase) : 0 ≤ Kforce α z z' := norm_nonneg _

lemma Kforce_comm (α : ℝ) (z z' : Phase) : Kforce α z z' = Kforce α z' z := by
  unfold Kforce
  exact RieszChaos.Proofs.be_K_norm_comm α (position z) (position z')

lemma Qdiff_measurable (α : ℝ) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (row : ScalesRow) (N : ℕ) (lval : ℝ) :
    Measurable (fun q : Phase × Phase => Qdiff α χ row N lval q.1 q.2) := by
  have hposproj : Measurable (fun z : Phase => position z) := measurable_fst
  have hvelproj : Measurable (fun z : Phase => velocity z) := measurable_snd
  have hpos : Measurable (fun q : Phase × Phase => position q.1 - position q.2) := by
    have h := (hposproj.comp measurable_fst).sub (hposproj.comp measurable_snd)
    convert h using 1
    funext q
    rfl
  have hvel : Measurable (fun q : Phase × Phase => velocity q.1 - velocity q.2) := by
    have h := (hvelproj.comp measurable_fst).sub (hvelproj.comp measurable_snd)
    convert h using 1
    funext q
    rfl
  have hK : Measurable (fun q : Phase × Phase => rieszKernel α (position q.1 - position q.2)) := by
    have h := (RieszChaos.Proofs.pr_rieszKernel_measurable α).comp hpos
    simpa only [Function.comp_def] using h
  have hQ : Measurable (fun q : Phase × Phase =>
      predictionQ α χ row N lval (position q.1 - position q.2)
        (velocity q.1 - velocity q.2)) := by
    have hp : Measurable (fun q : Phase × Phase =>
        (position q.1 - position q.2, velocity q.1 - velocity q.2)) := hpos.prodMk hvel
    have h := (measurable_predictionQ (α := α) hχ row N lval).comp hp
    simpa only [Function.comp_def] using h
  have h : Measurable (fun q : Phase × Phase =>
      ‖rieszKernel α (position q.1 - position q.2) -
        predictionQ α χ row N lval (position q.1 - position q.2)
          (velocity q.1 - velocity q.2)‖) := (hK.sub hQ).norm
  simpa [Qdiff] using h

lemma Qdiff_measurable_fst (α : ℝ) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (row : ScalesRow) (N : ℕ) (lval : ℝ) (z : Phase) :
    Measurable (fun z' : Phase => Qdiff α χ row N lval z z') := by
  have hpair : Measurable (fun z' : Phase => (z, z')) :=
    (measurable_const : Measurable fun _ : Phase => z).prodMk measurable_id
  have h := (Qdiff_measurable α hχ row N lval).comp hpair
  simpa only [Function.comp_def] using h

lemma exists_Qdiff_le_Kforce {α : ℝ} (hα : IsRieszExponent α)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (row : ScalesRow), IsSignScaleRow row → ∀ {N : ℕ}, 1 ≤ N →
        ∀ {lval : ℝ}, 0 < lval → lval ≤ signH row N → ∀ z z' : Phase,
          Qdiff α χ row N lval z z' ≤ C * Kforce α z z' := by
  obtain ⟨C, hC0, hC⟩ := predictionQ_sub_kernel_le_normK hα hχ
  refine ⟨C, hC0, ?_⟩
  intro row hrow N hN lval hl hlh z z'
  unfold Qdiff Kforce
  have h := hC row hrow hN hl hlh
    (position z - position z') (velocity z - velocity z')
  rw [norm_sub_rev]
  exact h

lemma Kforce_integrable
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hbase : BaseProfile α T f)
    (hα : IsRieszExponent α) {s : ℝ} (hs : s ∈ profileTimeInterval T) (z : Phase) :
    Integrable (fun z' : Phase => Kforce α z z') (vlasovMeasure f s) := by
  obtain ⟨Kr, hKr0, hKr⟩ := RieszChaos.Proofs.be_K_norm_bound hbase hα
  have h := (hKr s hs (position z)).1
  refine h.congr (Eventually.of_forall fun z' => ?_)
  unfold Kforce
  exact (RieszChaos.Proofs.be_K_norm_comm α (position z) (position z')).symm

lemma Kforce_lintegral_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hbase : BaseProfile α T f)
    (hα : IsRieszExponent α) :
    ∃ Kr : ℝ, 0 ≤ Kr ∧ ∀ s ∈ profileTimeInterval T, ∀ z : Phase,
      ∫⁻ z' : Phase, ENNReal.ofReal (Kforce α z z') ∂(vlasovMeasure f s) ≤
        ENNReal.ofReal Kr := by
  obtain ⟨Kr, hKr0, hKr⟩ := RieszChaos.Proofs.be_K_norm_bound hbase hα
  refine ⟨Kr, hKr0, ?_⟩
  intro s hs z
  have hInt := Kforce_integrable hbase hα hs z
  rw [← ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall fun _ => Kforce_nonneg α z _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h := (hKr s hs (position z)).2
  have hEq : (∫ z' : Phase, Kforce α z z' ∂(vlasovMeasure f s)) =
      ∫ z' : Phase, ‖rieszKernel α (position z' - position z)‖ ∂(vlasovMeasure f s) := by
    refine integral_congr_ae (Eventually.of_forall fun z' => ?_)
    unfold Kforce
    exact RieszChaos.Proofs.be_K_norm_comm α (position z) (position z')
  rw [hEq]
  exact h

/-- S2 conditional closeness as a lintegral bound for `Qdiff`. -/
lemma Qdiff_lintegral_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    (hχ : SmoothCutoff χ)
    {row : ScalesRow} (hrow : IsSignScaleRow row) (hα : IsRieszExponent α)
    (hd2 : (row.d : ℝ) ≤ 2 - α) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ lval : ℝ, IsS2Radius row N lval → ∀ ξ : Phase,
        ∫⁻ z : Phase, ENNReal.ofReal (Qdiff α χ row N lval ξ z)
            ∂(vlasovMeasure f s) ≤
          ENNReal.ofReal (C * lval ^ (1 + (row.d : ℝ))) := by
  obtain ⟨C, hC0, hCe⟩ := s2_conditional_Q_close_proved hbase hχ hrow hα hd2
  refine ⟨C, hC0, ?_⟩
  obtain ⟨Cq, hCq0, hCq⟩ := exists_Qdiff_le_Kforce hα hχ
  have hsprof : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have hprob : IsProbabilityMeasure (vlasovMeasure f s) :=
    hbase.isProbabilityMeasure_vlasovMeasure hframe hsprof
  filter_upwards [hCe, eventually_ge_atTop 1] with N hCN hN
  intro lval hlval ξ
  have hlpos : 0 < lval := by
    rcases hlval with rfl | rfl
    · exact signB_pos' row hN
    · exact signBPrime_pos' row hN
  have hlh : lval ≤ signH row N := by
    rcases hlval with rfl | rfl
    · exact signB_le_signH row hrow hN
    · exact signBPrime_le_signH row hrow hN
  let μ := vlasovMeasure f s
  have hKint := Kforce_integrable hbase hα hsprof ξ
  have hQint : Integrable (fun z : Phase => Qdiff α χ row N lval ξ z) μ := by
    refine Integrable.mono' (hKint.const_mul Cq)
      (Qdiff_measurable_fst α hχ row N lval ξ).aestronglyMeasurable ?_
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_of_nonneg (Qdiff_nonneg α χ row N lval ξ z)]
    exact (hCq row hrow hN hlpos hlh ξ z)
  have hstep : (∫⁻ z : Phase, ENNReal.ofReal (Qdiff α χ row N lval ξ z) ∂μ) =
      ENNReal.ofReal (∫ z : Phase, Qdiff α χ row N lval ξ z ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal hQint
      (Eventually.of_forall fun z => Qdiff_nonneg α χ row N lval ξ z)).symm
  rw [hstep]
  refine ENNReal.ofReal_le_ofReal ?_
  have hEq : (∫ z : Phase, Qdiff α χ row N lval ξ z ∂μ) =
      ∫ z : Phase, ‖predictionQ α χ row N lval (ξ.1 - z.1) (ξ.2 - z.2) -
        rieszKernel α (ξ.1 - z.1)‖ ∂μ := by
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    unfold Qdiff
    rw [norm_sub_rev]
    simp [position, velocity]
  rw [hEq]
  exact hCN lval hlval s hsprof ξ

lemma Jker_self_eq_zero (row : ScalesRow) (N : ℕ) (lval : ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (z : Phase) :
    Jker row N lval Φ s z z = 0 := by
  unfold Jker predictionJKernelOffDiag
  simp

lemma Jker_first_lintegral_fst_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {flow : IndependentVlasovFlow α T f}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    {row : ScalesRow} (hrow : IsSignScaleRow row) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hS9 : S9JInput α T f χ flow s) :
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ lval : ℝ, IsS2Radius row N lval → ∀ c : Phase,
        ∫⁻ z : Phase, ENNReal.ofReal (Jker row N lval flow.Φ s z c)
            ∂(vlasovMeasure f s) ≤
          ENNReal.ofReal (C * (N : ℝ) ^ η * (signH row N) ^ 2 / (N : ℝ)) := by
  intro η hη
  obtain ⟨C, hC0, hCe⟩ :=
    Jker_first_lintegral_le hbase hframe hrow hs hS9 η hη
  refine ⟨C, hC0, ?_⟩
  filter_upwards [hCe] with N hN
  intro lval hlval c
  have hEq : (∫⁻ z : Phase, ENNReal.ofReal (Jker row N lval flow.Φ s z c)
      ∂(vlasovMeasure f s)) =
      ∫⁻ z : Phase, ENNReal.ofReal (Jker row N lval flow.Φ s c z)
        ∂(vlasovMeasure f s) := by
    refine lintegral_congr fun z => ?_
    rw [Jker_comm]
  exact hEq.trans_le (hN lval hlval c)

/-- `ENNReal`-valued versions of `Qdiff` and `Kforce`. -/
noncomputable def QdiffE (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow) (N : ℕ) (lval : ℝ)
    (z z' : Phase) : ℝ≥0∞ :=
  ENNReal.ofReal (Qdiff α χ row N lval z z')

noncomputable def KforceE (α : ℝ) (z z' : Phase) : ℝ≥0∞ :=
  ENNReal.ofReal (Kforce α z z')

lemma QdiffE_measurable (α : ℝ) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (row : ScalesRow) (N : ℕ) (lval : ℝ) :
    Measurable (Function.uncurry (QdiffE α χ row N lval)) :=
  (Qdiff_measurable α hχ row N lval).ennreal_ofReal

lemma QdiffE_measurable_swap (α : ℝ) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (row : ScalesRow) (N : ℕ) (lval : ℝ) :
    Measurable (fun q : Phase × Phase => QdiffE α χ row N lval q.2 q.1) := by
  have h : Measurable (fun q : Phase × Phase =>
      Function.uncurry (QdiffE α χ row N lval) (q.2, q.1)) :=
    (QdiffE_measurable α hχ row N lval).comp (measurable_snd.prodMk measurable_fst)
  simpa [Function.uncurry] using h

lemma KforceE_measurable (α : ℝ) :
    Measurable (Function.uncurry (KforceE α)) := by
  unfold KforceE Kforce
  have hpos : Measurable (fun q : Phase × Phase => position q.1 - position q.2) := by
    have hposproj : Measurable (fun z : Phase => position z) := measurable_fst
    have h := (hposproj.comp measurable_fst).sub (hposproj.comp measurable_snd)
    convert h using 1
    funext q
    rfl
  exact (((RieszChaos.Proofs.pr_rieszKernel_measurable α).comp hpos).norm).ennreal_ofReal

lemma KforceE_measurable_swap (α : ℝ) :
    Measurable (fun q : Phase × Phase => KforceE α q.2 q.1) := by
  have h : Measurable (fun q : Phase × Phase => Function.uncurry (KforceE α) (q.2, q.1)) :=
    (KforceE_measurable α).comp (measurable_snd.prodMk measurable_fst)
  simpa [Function.uncurry] using h

end RieszChaos.ProofsB.S10.R1
