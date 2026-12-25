module

public import ChaosF.Gen.KernelBasic

/-! # Thermal part, item (1a): the score sum identity for thermal data (density-level velocity cancellation).

The lemmas `thcs_*` are the density-level copies of `RepulsiveChaos/Likelihood/Identity.lean` (`score_velocity_cancel`,
`fscore_*`, `vel_fubini`, ...) with `DensData` in place of `RepulsiveData`.  The copied proofs use only the density clauses
(smoothness, positivity, decay of `f` and `D f`); the score itself is not bounded for thermal data, so the bounded-score
clause of `RepulsiveData` is not used.  Source: RepulsiveChaos `Likelihood/Identity.lean` L67-L328 (ported). -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set Filter Topology RepulsiveChaos
open scoped ContDiff

variable {T pad C c : ℝ} {f : ℝ → Phase → ℝ}

/-- The density derivative `D f` bounded by the decay (`j = 1` clause). -/
lemma thcs_fderiv_bd {f : ℝ → Phase → ℝ} (hf : DensData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad)
    (z : Phase) : ‖fderiv ℝ (f t) z‖ ≤ C * Real.exp (-c*(‖z.1‖+‖z.2‖)) := by
  have h := hf.density_derivatives t ht z 1 (by norm_num)
  rwa [norm_iteratedFDeriv_one] at h

/-- The density is bounded by the decay (`j = 0` clause). -/
lemma thcs_val_bd {f : ℝ → Phase → ℝ} (hf : DensData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad)
    (z : Phase) : f t z ≤ C * Real.exp (-c*(‖z.1‖+‖z.2‖)) := by
  have h := hf.density_derivatives t ht z 0 (by norm_num)
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_of_pos (hf.positive t ht z)] at h
  exact h

/-- Smoothness of the density in the phase variable. -/
lemma thcs_cda {f : ℝ → Phase → ℝ} (hf : DensData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad) (z : Phase) :
    ContDiffAt ℝ 4 (f t) z :=
  (gen_dens_contDiff hf ht).contDiffAt

/-- Smoothness of the density (`C^4` in the phase variable). -/
lemma thcs_cd {f : ℝ → Phase → ℝ} (hf : DensData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad) :
    ContDiff ℝ 4 (f t) :=
  gen_dens_contDiff hf ht

lemma thcs_phase_exp {c : ℝ} (hc : 0 < c) :
    Integrable (fun z : Phase => Real.exp (-c*(‖z.1‖+‖z.2‖))) volume := by
  have h1 := CoulombCutoff.integrable_exp_neg_const_mul_norm hc
  have h2 : Integrable (fun z : Pos × Pos => Real.exp (-(c*‖z.1‖)) * Real.exp (-(c*‖z.2‖)))
      (volume.prod volume) := h1.mul_prod h1
  rw [Measure.volume_eq_prod]
  refine h2.congr (Filter.Eventually.of_forall fun z => ?_)
  simp only
  rw [← Real.exp_add]
  congr 1
  ring

theorem thcs_velcancel {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : DensData T pad C c f) :
    ∀ t ∈ paddedWindow T pad, ∀ x : Pos,
      Integrable (fun v : Pos => f t (x,v) • score f t (x,v)) volume ∧
      (∫ v : Pos, f t (x,v) • score f t (x,v)) = 0 := by
  intro t ht x
  have hop : IsOpen (paddedWindow T pad) := isOpen_Ioo
  -- smoothness of the density in the joint variables
  have hsm : ∀ z : Phase, ContDiffAt ℝ 4 (f t) z := by
    intro z
    have hmem : (paddedWindow T pad ×ˢ (univ : Set Phase)) ∈ nhds (t, z) :=
      (hop.prod isOpen_univ).mem_nhds ⟨ht, mem_univ _⟩
    have h1 : ContDiffAt ℝ 4 (fun p : ℝ × Phase => f p.1 p.2) (t, z) := hf.smooth4.contDiffAt hmem
    have h2 : ContDiffAt ℝ 4 (fun w : Phase => (t, w)) z := contDiffAt_const.prodMk contDiffAt_id
    exact h1.comp z h2
  set G : Pos → ℝ := fun v => f t (x,v) with hG
  have hGC : ContDiff ℝ 4 G := by
    rw [contDiff_iff_contDiffAt]
    intro v
    exact (hsm (x,v)).comp v (contDiffAt_const.prodMk contDiffAt_id)
  have hGd : ∀ v, HasFDerivAt G ((fderiv ℝ (f t) (x,v)).comp (ContinuousLinearMap.inr ℝ Pos Pos)) v :=
    fun v => ((hsm (x,v)).differentiableAt (by norm_num)).hasFDerivAt.comp v
      (hasFDerivAt_prodMk_right x v)
  -- score is minus the gradient of the density in the velocity
  have hscore : ∀ v, f t (x,v) • score f t (x,v) = -gradient G v := by
    intro v
    have hpos : 0 < G v := hf.positive t ht (x,v)
    have hlog : HasFDerivAt (fun w => Real.log (G w)) ((G v)⁻¹ • fderiv ℝ G v) v :=
      (hGC.differentiable (by norm_num) v |>.hasFDerivAt).log hpos.ne'
    have hgl : gradient (fun w => Real.log (G w)) v = (G v)⁻¹ • gradient G v := by
      unfold gradient
      rw [hlog.fderiv, map_smul]
    change G v • score f t (x,v) = _
    unfold score
    change G v • -gradient (fun w => Real.log (G w)) v = _
    rw [hgl, smul_neg, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  have hC := hf.C_pos
  have hc := hf.c_pos
  have hbd1 : ∀ v : Pos, ‖fderiv ℝ (f t) (x,v)‖ ≤ C * Real.exp (-c*(‖x‖+‖v‖)) := by
    intro v
    have h := hf.density_derivatives t ht (x,v) 1 (by norm_num)
    rwa [norm_iteratedFDeriv_one] at h
  have hbd0 : ∀ v : Pos, ‖G v‖ ≤ C * Real.exp (-c*(‖x‖+‖v‖)) := by
    intro v
    have h := hf.density_derivatives t ht (x,v) 0 (by norm_num)
    rwa [norm_iteratedFDeriv_zero] at h
  have hexp : Integrable (fun v : Pos => C * Real.exp (-c*‖x‖) * Real.exp (-(c*‖v‖))) volume :=
    (CoulombCutoff.integrable_exp_neg_const_mul_norm hc).const_mul _
  have hexpb : ∀ v : Pos, C * Real.exp (-c*(‖x‖+‖v‖)) = C * Real.exp (-c*‖x‖) * Real.exp (-(c*‖v‖)) := by
    intro v
    rw [mul_assoc, ← Real.exp_add]
    ring_nf
  have hgradnorm : ∀ v : Pos, ‖gradient G v‖ ≤ ‖fderiv ℝ (f t) (x,v)‖ := by
    intro v
    unfold gradient
    rw [LinearIsometryEquiv.norm_map, (hGd v).fderiv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have hinr : ‖ContinuousLinearMap.inr ℝ Pos Pos‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun u => by simp)
    calc ‖fderiv ℝ (f t) (x,v)‖ * ‖ContinuousLinearMap.inr ℝ Pos Pos‖ ≤ ‖fderiv ℝ (f t) (x,v)‖ * 1 :=
          mul_le_mul_of_nonneg_left hinr (norm_nonneg _)
      _ = ‖fderiv ℝ (f t) (x,v)‖ := mul_one _
  have hGcont : Continuous (gradient G) := by
    unfold gradient
    exact (InnerProductSpace.toDual ℝ Pos).symm.continuous.comp (hGC.continuous_fderiv (by norm_num))
  have hgint : Integrable (gradient G) volume := by
    refine Integrable.mono' hexp hGcont.aestronglyMeasurable (Filter.Eventually.of_forall fun v => ?_)
    exact (hgradnorm v).trans ((hbd1 v).trans (le_of_eq (hexpb v)))
  have hGint : Integrable G volume := by
    refine Integrable.mono' hexp hGC.continuous.aestronglyMeasurable (Filter.Eventually.of_forall fun v => ?_)
    exact (hbd0 v).trans (le_of_eq (hexpb v))
  have hfun : (fun v : Pos => f t (x,v) • score f t (x,v)) = fun v => -gradient G v := funext hscore
  have hint : Integrable (fun v : Pos => f t (x,v) • score f t (x,v)) volume := by
    rw [hfun]; exact hgint.neg
  refine ⟨hint, ?_⟩
  rw [hfun, integral_neg, neg_eq_zero]
  set w := ∫ v, gradient G v with hw
  have hw0 : inner ℝ w w = 0 := by
    calc inner ℝ w w = ∫ v, inner ℝ w (gradient G v) := (integral_inner hgint w).symm
      _ = ∫ v, fderiv ℝ G v w := by
          congr 1
          funext v
          rw [real_inner_comm (gradient G v) w]
          unfold gradient
          rw [InnerProductSpace.toDual_symm_apply]
      _ = 0 := by
          have hint' : Integrable (fun v => fderiv ℝ G v w) volume := by
            have : (fun v => fderiv ℝ G v w) = fun v => inner ℝ (gradient G v) w := by
              funext v
              unfold gradient
              rw [InnerProductSpace.toDual_symm_apply]
            rw [this]
            exact hgint.inner_const w
          have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
            (f := fun _ : Pos => (1:ℝ)) (g := G) (v := w)
            (by simp)
            (by simp only [one_mul]; exact hint')
            (by simp only [one_mul]; exact hGint)
            (fun _ _ => differentiableAt_const _)
            (fun x _ => hGC.differentiable (by norm_num) x)
          simpa using key
  exact inner_self_eq_zero.1 hw0

lemma thcs_fscore_eq {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : DensData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad) (z : Phase) :
    f t z • score f t z =
      -(InnerProductSpace.toDual ℝ Pos).symm ((fderiv ℝ (f t) z).comp (ContinuousLinearMap.inr ℝ Pos Pos)) := by
  obtain ⟨x, v⟩ := z
  have hGd : HasFDerivAt (fun w : Pos => f t (x,w))
      ((fderiv ℝ (f t) (x,v)).comp (ContinuousLinearMap.inr ℝ Pos Pos)) v :=
    ((thcs_cda hf ht (x,v)).differentiableAt (by norm_num)).hasFDerivAt.comp v
      (hasFDerivAt_prodMk_right x v)
  have hpos : 0 < f t (x,v) := hf.positive t ht (x,v)
  have hlog := hGd.log hpos.ne'
  have hgl : gradient (fun w => Real.log (f t (x,w))) v =
      (f t (x,v))⁻¹ • (InnerProductSpace.toDual ℝ Pos).symm
        ((fderiv ℝ (f t) (x,v)).comp (ContinuousLinearMap.inr ℝ Pos Pos)) := by
    unfold gradient
    rw [hlog.fderiv, map_smul]
  change f t (x,v) • score f t (x,v) = _
  unfold score
  change f t (x,v) • -gradient (fun w => Real.log (f t (x,w))) v = _
  rw [hgl, smul_neg, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]

lemma thcs_fscore_cont {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : DensData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad) :
    Continuous (fun z : Phase => f t z • score f t z) := by
  have hD : Continuous (fderiv ℝ (f t)) :=
    (thcs_cd hf ht).continuous_fderiv (by norm_num)
  have hK : Continuous (fun z : Phase => (fderiv ℝ (f t) z).comp (ContinuousLinearMap.inr ℝ Pos Pos)) :=
    hD.clm_comp continuous_const
  have hS : Continuous (fun z : Phase => -(InnerProductSpace.toDual ℝ Pos).symm
      ((fderiv ℝ (f t) z).comp (ContinuousLinearMap.inr ℝ Pos Pos))) :=
    ((InnerProductSpace.toDual ℝ Pos).symm.continuous.comp hK).neg
  refine hS.congr fun z => ?_
  exact (thcs_fscore_eq hf ht z).symm

lemma thcs_score_cont {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : DensData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad) :
    Continuous (fun z : Phase => score f t z) := by
  have hc : Continuous (f t) := (thcs_cd hf ht).continuous
  have hpos : Continuous (fun z : Phase => (f t z)⁻¹) :=
    hc.inv₀ fun z => (hf.positive t ht z).ne'
  have := hpos.smul (thcs_fscore_cont hf ht)
  refine this.congr fun z => ?_
  show (f t z)⁻¹ • (f t z • score f t z) = score f t z
  rw [smul_smul, inv_mul_cancel₀ (hf.positive t ht z).ne', one_smul]

lemma thcs_fscore_norm_le {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : DensData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad) (z : Phase) :
    ‖f t z • score f t z‖ ≤ ‖fderiv ℝ (f t) z‖ := by
  rw [thcs_fscore_eq hf ht z, norm_neg, LinearIsometryEquiv.norm_map]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have hinr : ‖ContinuousLinearMap.inr ℝ Pos Pos‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun u => by simp)
  calc ‖fderiv ℝ (f t) z‖ * ‖ContinuousLinearMap.inr ℝ Pos Pos‖ ≤ ‖fderiv ℝ (f t) z‖ * 1 :=
        mul_le_mul_of_nonneg_left hinr (norm_nonneg _)
    _ = ‖fderiv ℝ (f t) z‖ := mul_one _

lemma thcs_fscore_int {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : DensData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad) :
    Integrable (fun z : Phase => f t z • score f t z) volume := by
  refine Integrable.mono' ((thcs_phase_exp hf.c_pos).const_mul C)
    (thcs_fscore_cont hf ht).aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
  exact (thcs_fscore_norm_le hf ht z).trans (thcs_fderiv_bd hf ht z)

lemma thcs_mark_int_iff {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : DensData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad) (g : Phase → ℝ) :
    Integrable g (markLaw f t) ↔ Integrable (fun z => f t z * g z) volume := by
  unfold markLaw CoulombCutoff.initialMeasure
  rw [integrable_withDensity_iff (thcs_cd hf ht).continuous.measurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun z => ENNReal.ofReal_lt_top)]
  have : (fun x => g x * (ENNReal.ofReal (f t x)).toReal) = fun x => f t x * g x := by
    funext x
    rw [ENNReal.toReal_ofReal (hf.positive t ht x).le]
    ring
  rw [this]

lemma thcs_score_norm_mark {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : DensData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad) :
    Integrable (fun z => ‖score f t z‖) (markLaw f t) := by
  rw [thcs_mark_int_iff hf ht]
  refine (thcs_fscore_int hf ht).norm.congr (Filter.Eventually.of_forall fun z => ?_)
  simp only
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hf.positive t ht z), mul_comm]

lemma thcs_vel_fubini {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : DensData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad)
    (k : Pos → Pos) (hk : Measurable k) (M : ℝ) (hM : ∀ x, ‖k x‖ ≤ M) :
    ∫ z : Phase, inner ℝ (f t z • score f t z) (k z.1) = 0 := by
  have hint : Integrable (fun z : Phase => inner ℝ (f t z • score f t z) (k z.1)) volume := by
    refine Integrable.mono' ((thcs_fscore_int hf ht).norm.mul_const M)
      (Measurable.inner (thcs_fscore_cont hf ht).measurable (hk.comp measurable_fst)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => ?_)
    refine (norm_inner_le_norm _ _).trans ?_
    exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _)
  have hslice : ∀ x : Pos, ∫ y : Pos, inner ℝ (f t (x,y) • score f t (x,y)) (k x) = 0 := by
    intro x
    calc ∫ y : Pos, inner ℝ (f t (x,y) • score f t (x,y)) (k x)
        = ∫ y : Pos, inner ℝ (k x) (f t (x,y) • score f t (x,y)) := by
          congr 1; funext y; rw [real_inner_comm]
      _ = inner ℝ (k x) (∫ y : Pos, f t (x,y) • score f t (x,y)) :=
          integral_inner (thcs_velcancel hf t ht x).1 (k x)
      _ = 0 := by rw [(thcs_velcancel hf t ht x).2, inner_zero_right]
  rw [Measure.volume_eq_prod] at hint ⊢
  rw [integral_prod _ hint]
  simp only [hslice, integral_zero]


/-- The velocity mean `int <score, K(x - .)> dmu` vanishes for the score (density-level velocity cancellation). -/
theorem thcs_velMean_zero (hf : DensData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad) (K : Pos → Pos)
    (hKm : Measurable K) (M : ℝ) (hM : ∀ x, ‖K x‖ ≤ M) (x : Pos) :
    velMean (score f) f K t x = 0 := by
  unfold velMean
  rw [gen_markLaw_integral_eq hf ht (fun a => inner ℝ (score f t a) (K (x - a.1)))]
  have hk : Measurable (fun y : Pos => K (x - y)) := hKm.comp (measurable_const.sub measurable_id)
  have h := thcs_vel_fubini hf ht (fun y => K (x - y)) hk M (fun y => hM _)
  rw [← h]
  congr 1
  funext a
  rw [real_inner_smul_left]

/-- The score sum of a general velocity field (the algebra of `gen_scoreSum_formula`, no integrability needed). -/
theorem thcs_scoreSum_gen (s : ℝ → Phase → Pos) (f : ℝ → Phase → ℝ) (K : Pos → Pos)
    (hKodd : ∀ x, K (-x) = -K x) (t : ℝ) {N : ℕ} (Z : Config N) (hN : 1 ≤ N) :
    scoreSumS s f K t Z =
      (charge N * ∑ i, ∑ j ∈ Finset.Ioi i, pairS s K t (Z i) (Z j)) -
      (1 - charge N) * ∑ i, projS s f K t (Z i) + ((N : ℝ) - 1) / 2 * projMeanS s f K t := by
  set p : Fin N → ℝ := fun i => projS s f K t (Z i) with hp
  set m := projMeanS s f K t with hm
  have hI : ∀ i : Fin N, Finset.univ.filter (fun j => i < j) = Finset.Ioi i := by
    intro i; ext j; simp
  have hcN : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hsum : scoreSumS s f K t Z = charge N * ∑ i, ∑ j ∈ Finset.Ioi i,
      (pairS s K t (Z i) (Z j) - (p i + p j) + m) := by
    unfold scoreSumS pairSum
    simp only [hI]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [gen_centred_eq_pieces s f K hKodd t (Z i) (Z j)]
    simp only [hp, hm]
    ring
  have hc : charge N * (N : ℝ) = 1 := inv_mul_cancel₀ hcN
  have hcount : ∑ i : Fin N, ∑ _j ∈ Finset.Ioi i, m = (N : ℝ) * ((N : ℝ) - 1) / 2 * m := by
    have h := pair_sum_comb (N := N) (fun _ => (1 : ℝ))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
    have h' : ∑ i : Fin N, ((Finset.Ioi i).card : ℝ) * (1 + 1) = ((N : ℝ) - 1) * N := h
    rw [← Finset.sum_mul] at h'
    simp only [Finset.sum_const, nsmul_eq_mul]
    rw [← Finset.sum_mul]
    have e : ∑ i : Fin N, ((Finset.Ioi i).card : ℝ) = (N : ℝ) * ((N : ℝ) - 1) / 2 := by linarith
    rw [e]
  rw [hsum]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h2 := pair_sum_comb p
  rw [Finset.sum_congr rfl (fun i _ => Finset.sum_add_distrib (s := Finset.Ioi i) (f := fun _ => p i) (g := p)),
    Finset.sum_add_distrib] at h2
  rw [h2, hcount]
  linear_combination (-(∑ i, p i) + ((N : ℝ) - 1) / 2 * m) * hc


/-- The projection of the score kernel: `projS (score f) = <score, forceMean K>` (the velocity mean vanishes). -/
theorem thcs_projS (hf : DensData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad) (K : Pos → Pos)
    (hKm : Measurable K) (hKodd : ∀ x, K (-x) = -K x) (M : ℝ) (hM : ∀ x, ‖K x‖ ≤ M) (z : Phase) :
    projS (score f) f K t z = inner ℝ (score f t z) (forceMean K f t z.1) := by
  have hprob := gen_markLaw_prob hf ht
  have hk : Measurable (fun a : Phase => K (z.1 - a.1)) := hKm.comp (measurable_const.sub measurable_fst)
  have hKi : Integrable (fun a : Phase => K (z.1 - a.1)) (markLaw f t) :=
    Integrable.of_bound hk.aestronglyMeasurable M (Eventually.of_forall fun a => hM _)
  have hsm : Measurable (fun a : Phase => score f t a) := (thcs_score_cont hf ht).measurable
  have hI1 : Integrable (fun a : Phase => inner ℝ (score f t z) (K (z.1 - a.1))) (markLaw f t) :=
    Integrable.of_bound (measurable_const.inner hk).aestronglyMeasurable (‖score f t z‖ * M)
      (Eventually.of_forall fun a => (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _)))
  have hI2 : Integrable (fun a : Phase => inner ℝ (score f t a) (K (z.1 - a.1))) (markLaw f t) :=
    Integrable.mono' ((thcs_score_norm_mark hf ht).mul_const M)
      ((hsm.inner hk).aestronglyMeasurable)
      (Eventually.of_forall fun a => (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _)))
  have h2 : ∫ a, inner ℝ (score f t a) (K (z.1 - a.1)) ∂(markLaw f t) = 0 :=
    thcs_velMean_zero hf ht K hKm M hM z.1
  unfold projS pairS
  simp only [inner_sub_left]
  rw [integral_sub hI1 hI2, integral_inner hKi (score f t z), h2, sub_zero]
  rfl

/-- The mean of the projection of the score kernel vanishes. -/
theorem thcs_projMean (hf : DensData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad) (K : Pos → Pos)
    (hKm : Measurable K) (hKodd : ∀ x, K (-x) = -K x) (M : ℝ) (hM : ∀ x, ‖K x‖ ≤ M) :
    projMeanS (score f) f K t = 0 := by
  have hfun : projS (score f) f K t = fun z => inner ℝ (score f t z) (forceMean K f t z.1) :=
    funext fun z => thcs_projS hf ht K hKm hKodd M hM z
  unfold projMeanS
  rw [hfun, gen_markLaw_integral_eq hf ht (fun z => inner ℝ (score f t z) (forceMean K f t z.1))]
  have h := thcs_vel_fubini hf ht (forceMean K f t) (gen_forceMean_measurable hf ht K hKm)
    M (gen_forceMean_norm_le hf ht K M hM)
  rw [← h]
  congr 1
  funext z
  rw [real_inner_smul_left]

/-- The score sum of the score kernel (thermal or ChaosData density): the formula of `scoreSum_formula` at density level. -/
theorem thcs_scoreSum (hf : DensData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad) (K : Pos → Pos)
    (hKm : Measurable K) (hKodd : ∀ x, K (-x) = -K x) (M : ℝ) (hM : ∀ x, ‖K x‖ ≤ M) {N : ℕ} (Z : Config N)
    (hN : 1 ≤ N) :
    scoreSumS (score f) f K t Z =
      (charge N * ∑ i, ∑ j ∈ Finset.Ioi i, pairScore f K t (Z i) (Z j)) -
      (1 - charge N) * ∑ i, inner ℝ (score f t (Z i)) (forceMean K f t (Z i).1) := by
  have hP : ∑ i, projS (score f) f K t (Z i) = ∑ i, inner ℝ (score f t (Z i)) (forceMean K f t (Z i).1) :=
    Finset.sum_congr rfl fun i _ => thcs_projS hf ht K hKm hKodd M hM (Z i)
  rw [thcs_scoreSum_gen (score f) f K hKodd t Z hN, hP, thcs_projMean hf ht K hKm hKodd M hM, mul_zero, add_zero]
  rfl

end ChaosF
