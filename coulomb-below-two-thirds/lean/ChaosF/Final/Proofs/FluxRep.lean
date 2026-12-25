module

public import ChaosF.Final.Proofs.FluxLoc
public import ChaosF.Final.Proofs.FluxKer
public import ChaosF.Final.Proofs.FluxF6B
public import ChaosF.Section2.Virial
public import ChaosF.Section3.Proofs.WkProfile

/-! # Part F, flux correction (F1, F2): the flux `J_N(t)` and its representation `flx_Rep`.

`J_N(t) = (1 - N^-1) K_eps * F^(2)(t) - E_N g_N(t)`, written with the Radon-Nikodym densities of the one- and
two-particle marginals (both absolutely continuous, `flr_pair_ac`, `flr_first_ac`). -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory InformationTheory Set Filter Metric
open scoped ENNReal

/-- The null sets of the two-coordinate projection of the product measure. -/
lemma flr_pi_pair_null {n : ℕ} (S : Set (Phase × Phase)) (hS : MeasurableSet S)
    (hS0 : (volume : Measure (Phase × Phase)) S = 0) :
    (volume : Measure (Config (n + 2)))
      ((fun Z : Config (n + 2) => (Z ⟨0, by omega⟩, Z ⟨1, by omega⟩)) ⁻¹' S) = 0 := by
  rw [Measure.volume_eq_prod] at hS0
  haveI : SigmaFinite (volume : Measure Phase) := inferInstance
  haveI : SFinite (Measure.pi fun _ : Fin (n + 1) => (volume : Measure Phase)) := inferInstance
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 2) => (volume : Measure Phase)) 0
  have hA : MeasurableSet {p : Phase × (Fin (n + 1) → Phase) | (p.1, p.2 0) ∈ S} :=
    hS.preimage (measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd))
  have hpre : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) => Phase) 0) ⁻¹'
      {p : Phase × (Fin (n + 1) → Phase) | (p.1, p.2 0) ∈ S} =
      (fun Z : Config (n + 2) => (Z ⟨0, by omega⟩, Z ⟨1, by omega⟩)) ⁻¹' S := by
    ext Z
    simp [MeasurableEquiv.piFinSuccAbove, Fin.tail, Fin.succ_zero_eq_one]
  show (Measure.pi fun _ : Fin (n + 2) => (volume : Measure Phase))
      ((fun Z : Config (n + 2) => (Z ⟨0, by omega⟩, Z ⟨1, by omega⟩)) ⁻¹' S) = 0
  rw [← hpre, hmp.measure_preimage hA.nullMeasurableSet, Measure.measure_prod_null hA]
  have hae := (Measure.measure_prod_null hS).mp hS0
  filter_upwards [hae] with a ha
  have ha' : (volume : Measure Phase) (Prod.mk a ⁻¹' S) = 0 := ha
  exact Measure.pi_eval_preimage_null (fun _ : Fin (n + 1) => (volume : Measure Phase)) ha'

lemma flr_fin1 (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) {T pad C₀ c₀ : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseData T pad C₀ c₀ f) {N : ℕ} (hN : 2 ≤ N) {t : ℝ} (ht : t ∈ Icc 0 T) :
    IsFiniteMeasure (firstMarginal (N := N) ζ β f t (by omega)) := by
  haveI := flx_prob_base ζ hζ β hf (by omega : 1 ≤ N) ht
  unfold firstMarginal
  infer_instance

lemma flr_fin2 (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) {T pad C₀ c₀ : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseData T pad C₀ c₀ f) {N : ℕ} (hN : 2 ≤ N) {t : ℝ} (ht : t ∈ Icc 0 T) :
    IsFiniteMeasure (pairMarginal (N := N) ζ β f t (by omega)) := by
  haveI := flx_prob_base ζ hζ β hf (by omega : 1 ≤ N) ht
  unfold pairMarginal
  infer_instance

lemma flr_pair_ac (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) {T pad C₀ c₀ : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseData T pad C₀ c₀ f) {N : ℕ} (hN : 2 ≤ N) (t : ℝ) :
    pairMarginal (N := N) ζ β f t (by omega) ≪ volume := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  intro s hs
  have hT : (volume : Measure (Phase × Phase)) (toMeasurable (volume : Measure (Phase × Phase)) s) = 0 := by
    rw [measure_toMeasurable]; exact hs
  refine measure_mono_null (subset_toMeasurable (volume : Measure (Phase × Phase)) s) ?_
  unfold pairMarginal
  rw [Measure.map_apply ((measurable_pi_apply _).prodMk (measurable_pi_apply _))
    (measurableSet_toMeasurable _ _), flx_mu_eq ζ hζ β hf (by omega) t]
  exact withDensity_absolutelyContinuous _ _ (flr_pi_pair_null _ (measurableSet_toMeasurable _ _) hT)

lemma flr_first_ac (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) {T pad C₀ c₀ : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseData T pad C₀ c₀ f) {N : ℕ} (hN : 2 ≤ N) (t : ℝ) :
    firstMarginal (N := N) ζ β f t (by omega) ≪ volume := by
  intro s hs
  have hT : (volume : Measure Phase) (toMeasurable (volume : Measure Phase) s) = 0 := by
    rw [measure_toMeasurable]; exact hs
  refine measure_mono_null (subset_toMeasurable (volume : Measure Phase) s) ?_
  unfold firstMarginal
  rw [Measure.map_apply (measurable_pi_apply _) (measurableSet_toMeasurable _ _),
    flx_mu_eq ζ hζ β hf (by omega) t]
  exact withDensity_absolutelyContinuous _ _
    (Measure.pi_eval_preimage_null (fun _ : Fin N => (volume : Measure Phase)) hT)

/-! ## Integrability helpers -/

lemma flr_mul_int {α : Type*} [MeasurableSpace α] {μ : Measure α} {F G : α → ℝ}
    (hF : Integrable F μ) (hFnn : ∀ a, 0 ≤ F a) (hG : AEStronglyMeasurable G μ) {C : ℝ}
    (hC : ∀ a, ‖G a‖ ≤ C) : Integrable (fun a => F a * G a) μ := by
  refine Integrable.mono' (hF.const_mul C) (hF.aestronglyMeasurable.mul hG) (ae_of_all _ fun a => ?_)
  rw [norm_mul, Real.norm_of_nonneg (hFnn a)]
  calc F a * ‖G a‖ ≤ F a * C := mul_le_mul_of_nonneg_left (hC a) (hFnn a)
    _ = C * F a := mul_comm _ _

lemma flr_smul_int {α : Type*} [MeasurableSpace α] {μ : Measure α} {F : α → ℝ} {G : α → Pos}
    (hF : Integrable F μ) (hFnn : ∀ a, 0 ≤ F a) (hG : AEStronglyMeasurable G μ) {C : ℝ}
    (hC : ∀ a, ‖G a‖ ≤ C) : Integrable (fun a => F a • G a) μ := by
  refine Integrable.mono' (hF.const_mul C) (hF.aestronglyMeasurable.smul hG) (ae_of_all _ fun a => ?_)
  rw [norm_smul, Real.norm_of_nonneg (hFnn a)]
  calc F a * ‖G a‖ ≤ F a * C := mul_le_mul_of_nonneg_left (hC a) (hFnn a)
    _ = C * F a := mul_comm _ _

lemma flr_cf_meas {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) : Measurable (coreForce ζ ε) := by
  have hs : MeasurableSet ({(0 : Pos)}ᶜ) := (measurableSet_singleton 0).compl
  have hc : ContinuousOn (coreForce ζ ε) ({(0 : Pos)}ᶜ) :=
    fun x hx => (wk_coreForce_continuousAt hζ hε hx).continuousWithinAt
  have h2 : ContinuousOn (fun _ : Pos => (0 : Pos)) ({(0 : Pos)}ᶜ)ᶜ := continuousOn_const
  have hm := ContinuousOn.measurable_piecewise hc h2 hs
  convert hm using 1
  funext x
  by_cases hx : x = 0
  · simp [hx, coreForce]
  · simp [Set.piecewise, hx]

lemma flr_cf_bound {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) (x : Pos) :
    ‖coreForce ζ ε x‖ ≤ 8 / ε ^ 2 := by
  refine (coreForce_le_softened ζ hζ hε x).trans ?_
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  nlinarith [norm_nonneg x]

lemma flr_K_meas : Measurable (fun z : Pos => CoulombCutoff.coulombKernel 1 z) := by
  unfold CoulombCutoff.coulombKernel
  exact (measurable_const.mul ((measurable_norm.pow_const 3).inv)).smul measurable_id

/-! ## The uncut kernel against the first marginal -/

lemma flr_kernel_int (μ : Measure Phase) [IsFiniteMeasure μ] {M : ℝ} (hM : 0 ≤ M)
    (hac : μ.map Prod.fst ≪ volume)
    (hρ : ∀ᵐ y ∂(volume : Measure Pos), (μ.map Prod.fst).rnDeriv volume y ≤ ENNReal.ofReal M) (x : Pos) :
    Integrable (fun z : Phase => CoulombCutoff.coulombKernel 1 (x - z.1)) μ := by
  have hKm : Measurable (fun y : Pos => CoulombCutoff.coulombKernel 1 (x - y)) :=
    flr_K_meas.comp (measurable_const.sub measurable_id)
  have hint : Integrable (fun y : Pos => CoulombCutoff.coulombKernel 1 (x - y)) (μ.map Prod.fst) := by
    rw [← Measure.withDensity_rnDeriv_eq _ _ hac,
      integrable_withDensity_iff_integrable_smul' (Measure.measurable_rnDeriv _ _)
        (Measure.rnDeriv_lt_top _ _)]
    have hw : Integrable (fun y : Pos => ((μ.map Prod.fst).rnDeriv volume y).toReal) volume :=
      Measure.integrable_toReal_rnDeriv
    have hbd : Integrable (fun y : Pos => M * flx_G 1 (x - y) + ((μ.map Prod.fst).rnDeriv volume y).toReal)
        volume :=
      (((flx_G_integrable 1).comp_sub_left x).const_mul M).add hw
    refine Integrable.mono' hbd ?_ ?_
    · exact (((Measure.measurable_rnDeriv _ _).ennreal_toReal).smul hKm).aestronglyMeasurable
    · filter_upwards [hρ] with y hy
      have hs : ((μ.map Prod.fst).rnDeriv volume y).toReal ≤ M :=
        ENNReal.toReal_le_of_le_ofReal hM hy
      have hpt := flx_pointwise 1 M ((μ.map Prod.fst).rnDeriv volume y).toReal one_pos (x - y)
        ENNReal.toReal_nonneg hs
      simp only [inv_one, one_pow, one_mul] at hpt
      rw [norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg]
      linarith [mul_comm ((μ.map Prod.fst).rnDeriv volume y).toReal
        ‖CoulombCutoff.coulombKernel 1 (x - y)‖]
  exact (integrable_map_measure hKm.aestronglyMeasurable measurable_fst.aemeasurable).mp hint

/-- The flux field is bounded uniformly in `x` (kernel split with `r = 1`). -/
lemma flr_field_bound (μ : Measure Phase) [IsFiniteMeasure μ] {M : ℝ} (hM : 0 ≤ M)
    (hac : μ.map Prod.fst ≪ volume)
    (hρ : ∀ᵐ y ∂(volume : Measure Pos), (μ.map Prod.fst).rnDeriv volume y ≤ ENNReal.ofReal M) :
    ∃ Cf : ℝ, ∀ x : Pos, ‖∫ z : Phase, CoulombCutoff.coulombKernel 1 (x - z.1) ∂μ‖ ≤ Cf := by
  have hw0 : ∀ y : Pos, 0 ≤ min ((μ.map Prod.fst).rnDeriv volume y).toReal M :=
    fun y => le_min ENNReal.toReal_nonneg hM
  have hwM : ∀ y : Pos, min ((μ.map Prod.fst).rnDeriv volume y).toReal M ≤ M :=
    fun y => min_le_right _ _
  have hwi : Integrable (fun y : Pos => min ((μ.map Prod.fst).rnDeriv volume y).toReal M) volume := by
    refine Integrable.mono' (Measure.integrable_toReal_rnDeriv (μ := μ.map Prod.fst) (ν := volume)) ?_
      (ae_of_all _ fun y => ?_)
    · exact (((Measure.measurable_rnDeriv _ _).ennreal_toReal).min measurable_const).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (hw0 y)]
      exact min_le_left _ _
  refine ⟨M * (3 * volume.real (ball (0 : Pos) 1) * 1) +
    ∫ y : Pos, min ((μ.map Prod.fst).rnDeriv volume y).toReal M, fun x => ?_⟩
  have hKm : Measurable (fun y : Pos => CoulombCutoff.coulombKernel 1 (x - y)) :=
    flr_K_meas.comp (measurable_const.sub measurable_id)
  have e1 : ∫ z : Phase, CoulombCutoff.coulombKernel 1 (x - z.1) ∂μ =
      ∫ y : Pos, CoulombCutoff.coulombKernel 1 (x - y) ∂(μ.map Prod.fst) :=
    (integral_map measurable_fst.aemeasurable hKm.aestronglyMeasurable).symm
  have e2 : ∫ y : Pos, ((μ.map Prod.fst).rnDeriv volume y).toReal • ‖CoulombCutoff.coulombKernel 1 (x - y)‖
      = ∫ y : Pos, ‖CoulombCutoff.coulombKernel 1 (x - y)‖ ∂(μ.map Prod.fst) :=
    integral_rnDeriv_smul hac
  have h1 : ‖∫ z : Phase, CoulombCutoff.coulombKernel 1 (x - z.1) ∂μ‖ ≤
      ∫ y : Pos, ‖CoulombCutoff.coulombKernel 1 (x - y)‖ *
        min ((μ.map Prod.fst).rnDeriv volume y).toReal M := by
    rw [e1]
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    rw [← e2]
    apply integral_congr_ae
    filter_upwards [hρ] with y hy
    show ((μ.map Prod.fst).rnDeriv volume y).toReal • _ = _
    rw [smul_eq_mul, min_eq_left (ENNReal.toReal_le_of_le_ofReal hM hy), mul_comm]
  refine h1.trans ((flx_kernel_split 1 M one_pos (fun y : Pos => min ((μ.map Prod.fst).rnDeriv volume y).toReal M)
    hw0 hwM hwi x).trans (le_of_eq ?_))
  simp

lemma flr_field_meas (μ : Measure Phase) [SFinite μ] :
    StronglyMeasurable (fun x : Pos => ∫ z : Phase, CoulombCutoff.coulombKernel 1 (x - z.1) ∂μ) := by
  have h : Measurable (fun p : Pos × Phase => CoulombCutoff.coulombKernel 1 (p.1 - p.2.1)) :=
    flr_K_meas.comp (measurable_fst.sub (measurable_fst.comp measurable_snd))
  exact h.stronglyMeasurable.integral_prod_right'

/-! ## The flux `J_N(t)` and the representation -/

/-- The two-particle density `F_2(t)` (Radon-Nikodym derivative of the pair marginal). -/
noncomputable def flr_F2 (ζ : ℝ → ℝ) (β : ℝ) (f : ℝ → Phase → ℝ) (t : ℝ) {N : ℕ} (hN : 2 ≤ N)
    (w : Phase × Phase) : ℝ :=
  ((pairMarginal (N := N) ζ β f t (by omega)).rnDeriv volume w).toReal

/-- The one-particle density `g_N(t)`. -/
noncomputable def flr_g (ζ : ℝ → ℝ) (β : ℝ) (f : ℝ → Phase → ℝ) (t : ℝ) {N : ℕ} (hN : 2 ≤ N)
    (z : Phase) : ℝ :=
  ((firstMarginal (N := N) ζ β f t (by omega)).rnDeriv volume z).toReal

/-- `K_eps` part of the flux: `∫ F_2(z, z') K_eps(z - z') dz'`. -/
noncomputable def flr_A (ζ : ℝ → ℝ) (β : ℝ) (f : ℝ → Phase → ℝ) (t : ℝ) {N : ℕ} (hN : 2 ≤ N)
    (z : Phase) : Pos :=
  ∫ z', flr_F2 ζ β f t hN (z, z') • coreForce ζ (coreRadius β N) (z.1 - z'.1)

/-- The flux `J(z) = (1 - N^-1) A(z) - g(z) E_N(z.1)`. -/
noncomputable def flr_J (ζ : ℝ → ℝ) (β : ℝ) (f : ℝ → Phase → ℝ) (t : ℝ) {N : ℕ} (hN : 2 ≤ N)
    (z : Phase) : Pos :=
  (1 - (N : ℝ)⁻¹) • flr_A ζ β f t hN z -
    flr_g ζ β f t hN z • fluxField (N := N) ζ β f t (by omega) z.1

/-- Duality step: `∫ <psi, A> = ∫ <psi(w.1), K_eps(w.1.1 - w.2.1)> d F^(2)`. -/
theorem flr_step2 (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) {T pad C₀ c₀ : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseData T pad C₀ c₀ f) {N : ℕ} (hN : 2 ≤ N) {t : ℝ} (ht : t ∈ Icc 0 T)
    (ψ : Phase → Pos) (hψ : Measurable ψ) {B : ℝ} (hB : ∀ z, ‖ψ z‖ ≤ B) :
    ∫ z, inner ℝ (ψ z) (flr_A ζ β f t hN z) =
      ∫ w, inner ℝ (ψ w.1) (coreForce ζ (coreRadius β N) (w.1.1 - w.2.1))
        ∂(pairMarginal (N := N) ζ β f t (by omega)) := by
  have hN0 : 0 < N := by omega
  have hε : 0 < coreRadius β N := flx_hr β hN0
  haveI := flr_fin2 ζ hζ β hf hN ht
  haveI : SigmaFinite (volume : Measure (Phase × Phase)) := by
    rw [Measure.volume_eq_prod]; infer_instance
  have hac2 : pairMarginal (N := N) ζ β f t (by omega) ≪ volume := flr_pair_ac ζ hζ β hf hN t
  have hF2i : Integrable (flr_F2 ζ β f t hN) ((volume : Measure Phase).prod volume) :=
    Measure.integrable_toReal_rnDeriv
  have hF2n : ∀ w, 0 ≤ flr_F2 ζ β f t hN w := fun w => ENNReal.toReal_nonneg
  have hF2m : Measurable (flr_F2 ζ β f t hN) := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hcfm : Measurable (fun w : Phase × Phase => coreForce ζ (coreRadius β N) (w.1.1 - w.2.1)) :=
    (flr_cf_meas hζ hε).comp ((measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd))
  have hcfb : ∀ x : Pos, ‖coreForce ζ (coreRadius β N) x‖ ≤ 8 / (coreRadius β N) ^ 2 :=
    fun x => flr_cf_bound hζ hε x
  have hHi : Integrable (fun w : Phase × Phase => flr_F2 ζ β f t hN w •
      coreForce ζ (coreRadius β N) (w.1.1 - w.2.1)) ((volume : Measure Phase).prod volume) :=
    flr_smul_int hF2i hF2n hcfm.aestronglyMeasurable (fun w => hcfb _)
  have hFz := hHi.prod_right_ae
  have hF2z := hF2i.prod_right_ae
  have hstep1 : ∀ᵐ z ∂(volume : Measure Phase), inner ℝ (ψ z) (flr_A ζ β f t hN z) =
      ∫ z', flr_F2 ζ β f t hN (z, z') * inner ℝ (ψ z) (coreForce ζ (coreRadius β N) (z.1 - z'.1)) := by
    filter_upwards [hFz] with z hz
    unfold flr_A
    rw [← integral_inner hz]
    congr 1
    funext z'
    simp only [real_inner_smul_right]
  have hc_m : Measurable (fun w : Phase × Phase =>
      inner ℝ (ψ w.1) (coreForce ζ (coreRadius β N) (w.1.1 - w.2.1))) :=
    (hψ.comp measurable_fst).inner hcfm
  have hc_b : ∀ w : Phase × Phase,
      ‖inner ℝ (ψ w.1) (coreForce ζ (coreRadius β N) (w.1.1 - w.2.1))‖ ≤ B * (8 / (coreRadius β N) ^ 2) :=
    fun w => (norm_inner_le_norm _ _).trans
      (mul_le_mul (hB w.1) (hcfb _) (norm_nonneg _) ((norm_nonneg _).trans (hB w.1)))
  have hGi : Integrable (fun w : Phase × Phase => flr_F2 ζ β f t hN w *
      inner ℝ (ψ w.1) (coreForce ζ (coreRadius β N) (w.1.1 - w.2.1))) ((volume : Measure Phase).prod volume) :=
    flr_mul_int hF2i hF2n hc_m.aestronglyMeasurable hc_b
  have hstep2 : ∫ z, inner ℝ (ψ z) (flr_A ζ β f t hN z) =
      ∫ z, ∫ z', flr_F2 ζ β f t hN (z, z') *
        inner ℝ (ψ z) (coreForce ζ (coreRadius β N) (z.1 - z'.1)) :=
    integral_congr_ae hstep1
  have hfub := integral_integral (μ := (volume : Measure Phase)) (ν := (volume : Measure Phase))
    (f := fun z z' => flr_F2 ζ β f t hN (z, z') *
      inner ℝ (ψ z) (coreForce ζ (coreRadius β N) (z.1 - z'.1))) hGi
  have hN1 : 1 < N := by omega
  have hsmul := integral_rnDeriv_smul (μ := pairMarginal (N := N) ζ β f t hN1)
    (ν := (volume : Measure (Phase × Phase)))
    (f := fun w : Phase × Phase => inner ℝ (ψ w.1) (coreForce ζ (coreRadius β N) (w.1.1 - w.2.1))) hac2
  simp only [smul_eq_mul] at hsmul
  rw [hstep2, hfub]
  exact hsmul


/-- The representation `flx_Rep` at one time `t` for the flux `flr_J`. -/
theorem flr_rep (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) {T pad C₀ c₀ : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseData T pad C₀ c₀ f) {N : ℕ} (hN : 2 ≤ N) {t : ℝ} (ht : t ∈ Icc 0 T)
    {M : ℝ} (hM : 0 ≤ M)
    (hρ : ∀ᵐ y ∂(volume : Measure Pos), flx_rhoN ζ β f N hN t y ≤ ENNReal.ofReal M) :
    flx_Rep ζ β f N hN t (flr_J ζ β f t hN) := by
  have hN0 : 0 < N := by omega
  have hε : 0 < coreRadius β N := flx_hr β hN0
  haveI := flr_fin1 ζ hζ β hf hN ht
  haveI := flr_fin2 ζ hζ β hf hN ht
  haveI : SigmaFinite (volume : Measure (Phase × Phase)) := by
    rw [Measure.volume_eq_prod]; infer_instance
  have hac0 : (firstMarginal (N := N) ζ β f t (by omega)).map Prod.fst ≪ volume :=
    flx_M_ac ζ hζ β hf hN0 t
  have hac1 : firstMarginal (N := N) ζ β f t (by omega) ≪ volume := flr_first_ac ζ hζ β hf hN t
  have hρ' := hρ
  obtain ⟨Cf, hCf⟩ := flr_field_bound (firstMarginal (N := N) ζ β f t hN0) hM hac0 hρ'
  have hgi : Integrable (flr_g ζ β f t hN) volume := Measure.integrable_toReal_rnDeriv
  have hgn : ∀ z, 0 ≤ flr_g ζ β f t hN z := fun z => ENNReal.toReal_nonneg
  have hF2i : Integrable (flr_F2 ζ β f t hN) ((volume : Measure Phase).prod volume) :=
    Measure.integrable_toReal_rnDeriv
  have hF2n : ∀ w, 0 ≤ flr_F2 ζ β f t hN w := fun w => ENNReal.toReal_nonneg
  have hF2m : Measurable (flr_F2 ζ β f t hN) := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hcfm : Measurable (fun w : Phase × Phase => coreForce ζ (coreRadius β N) (w.1.1 - w.2.1)) :=
    (flr_cf_meas hζ hε).comp ((measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd))
  have hcfb : ∀ x : Pos, ‖coreForce ζ (coreRadius β N) x‖ ≤ 8 / (coreRadius β N) ^ 2 :=
    fun x => flr_cf_bound hζ hε x
  have hHi : Integrable (fun w : Phase × Phase => flr_F2 ζ β f t hN w •
      coreForce ζ (coreRadius β N) (w.1.1 - w.2.1)) ((volume : Measure Phase).prod volume) :=
    flr_smul_int hF2i hF2n hcfm.aestronglyMeasurable (fun w => hcfb _)
  have hFz := hHi.prod_right_ae
  have hF2z := hF2i.prod_right_ae
  have hAm : StronglyMeasurable (flr_A ζ β f t hN) :=
    (hF2m.smul hcfm).stronglyMeasurable.integral_prod_right'
  have hAb : ∀ᵐ z ∂(volume : Measure Phase), ‖flr_A ζ β f t hN z‖ ≤
      8 / (coreRadius β N) ^ 2 * ∫ z', flr_F2 ζ β f t hN (z, z') := by
    filter_upwards [hFz, hF2z] with z hz hz2
    unfold flr_A
    calc ‖∫ z', flr_F2 ζ β f t hN (z, z') • coreForce ζ (coreRadius β N) (z.1 - z'.1)‖
        ≤ ∫ z', ‖flr_F2 ζ β f t hN (z, z') • coreForce ζ (coreRadius β N) (z.1 - z'.1)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ z', 8 / (coreRadius β N) ^ 2 * flr_F2 ζ β f t hN (z, z') := by
          refine integral_mono_of_nonneg (ae_of_all _ fun z' => norm_nonneg _) (hz2.const_mul _)
            (ae_of_all _ fun z' => ?_)
          dsimp only
          rw [norm_smul, Real.norm_of_nonneg (hF2n _)]
          exact (mul_le_mul_of_nonneg_left (hcfb _) (hF2n _)).trans_eq (mul_comm _ _)
      _ = _ := integral_const_mul _ _
  have hAi : Integrable (flr_A ζ β f t hN) volume :=
    Integrable.mono' ((hF2i.integral_prod_left).const_mul (8 / (coreRadius β N) ^ 2))
      hAm.aestronglyMeasurable hAb
  have hfm : Measurable (fun z : Phase => fluxField (N := N) ζ β f t (by omega) z.1) :=
    (flr_field_meas (firstMarginal (N := N) ζ β f t (by omega))).measurable.comp measurable_fst
  have hgF : Integrable (fun z : Phase => flr_g ζ β f t hN z •
      fluxField (N := N) ζ β f t (by omega) z.1) volume :=
    flr_smul_int hgi hgn hfm.aestronglyMeasurable (fun z => hCf z.1)
  have hJi : Integrable (flr_J ζ β f t hN) volume :=
    (Integrable.smul (1 - (N : ℝ)⁻¹) hAi).sub hgF
  refine ⟨hJi, fun x => flr_kernel_int _ hM hac0 hρ' x, ?_⟩
  intro ψ hψ hBex
  obtain ⟨B, hB⟩ := hBex
  have hIA : Integrable (fun z => inner ℝ (ψ z) (flr_A ζ β f t hN z)) volume := by
    refine Integrable.mono' (hAi.norm.const_mul B) (hψ.inner hAm.measurable).aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hB z) (norm_nonneg _))
  have hIG : Integrable (fun z => flr_g ζ β f t hN z *
      inner ℝ (ψ z) (fluxField (N := N) ζ β f t (by omega) z.1)) volume :=
    flr_mul_int (C := B * Cf) hgi hgn (hψ.inner hfm).aestronglyMeasurable (fun z => by
      exact (norm_inner_le_norm _ _).trans
        (mul_le_mul (hB z) (hCf z.1) (norm_nonneg _) ((norm_nonneg _).trans (hB z))))
  have hfun : (fun z => inner ℝ (ψ z) (flr_J ζ β f t hN z)) = fun z =>
      (1 - (N : ℝ)⁻¹) * inner ℝ (ψ z) (flr_A ζ β f t hN z) -
        flr_g ζ β f t hN z * inner ℝ (ψ z) (fluxField (N := N) ζ β f t (by omega) z.1) := by
    funext z
    simp only [flr_J, inner_sub_right, real_inner_smul_right]
  have hS2 : ∫ z, flr_g ζ β f t hN z * inner ℝ (ψ z) (fluxField (N := N) ζ β f t (by omega) z.1) =
      ∫ z, inner ℝ (ψ z) (fluxField (N := N) ζ β f t (by omega) z.1)
        ∂(firstMarginal (N := N) ζ β f t (by omega)) := by
    have h := integral_rnDeriv_smul (μ := firstMarginal (N := N) ζ β f t (by omega))
      (ν := (volume : Measure Phase))
      (f := fun z : Phase => inner ℝ (ψ z) (fluxField (N := N) ζ β f t (by omega) z.1)) hac1
    simp only [smul_eq_mul] at h
    exact h
  rw [hfun, integral_sub (hIA.const_mul _) hIG, integral_const_mul,
    flr_step2 ζ hζ β hf hN ht ψ hψ hB, hS2]


/-- F1 + F2: the flux `J_N(t)` exists with the representation (`fluxField` is finite since the spatial density is bounded, by F5/F6). -/
theorem flx_F12_proofG (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (T pad C₀ c₀ : ℝ)
    (Cls : (ℝ → Phase → ℝ) → Prop) (hCls : ∀ f, Cls f → BaseData T pad C₀ c₀ f)
    (hF6 : flx_F6StmtG ζ β T Cls)
    (f : ℝ → Phase → ℝ) (hfC : Cls f) (N : ℕ) (hN : 2 ≤ N) :
    ∃ J : ℝ → Phase → Pos, ∀ t ∈ Icc 0 T, flx_Rep ζ β f N hN t (J t) := by
  obtain ⟨C, hC, hbound⟩ := hF6
  have hf := hCls f hfC
  refine ⟨fun t => flr_J ζ β f t hN, fun t ht => ?_⟩
  have hp : 0 ≤ likelihoodScale N := by
    unfold likelihoodScale
    positivity
  have hM : 0 ≤ C * (1 + (N : ℝ) ^ (1 / 2 : ℝ) * likelihoodScale N) :=
    mul_nonneg hC.le (add_nonneg zero_le_one (mul_nonneg (by positivity) hp))
  exact flr_rep ζ hζ β hf hN ht hM (hbound f hfC N hN t ht).2

/-- F1 + F2 for `ChaosData` (corollary of `flx_F12_proofG`). -/
theorem flx_F12_proof (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (T pad C₀ c₀ : ℝ)
    (hF6 : flx_F6Stmt ζ β T pad C₀ c₀) (f : ℝ → Phase → ℝ) (hf : ChaosData T pad C₀ c₀ f) (N : ℕ) (hN : 2 ≤ N) :
    ∃ J : ℝ → Phase → Pos, ∀ t ∈ Icc 0 T, flx_Rep ζ β f N hN t (J t) :=
  flx_F12_proofG ζ hζ β hβ T pad C₀ c₀ (ChaosData T pad C₀ c₀) (fun _ h => h.toBaseData)
    ((flx_F6Stmt_iff ζ β T pad C₀ c₀).1 hF6) f hf N hN

end ChaosF.Proofs
