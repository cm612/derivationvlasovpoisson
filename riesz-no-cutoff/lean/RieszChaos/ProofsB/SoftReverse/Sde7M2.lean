module

public import RieszChaos.ProofsB.SoftReverse.Sde7M1

/-! # M2: centring of the transported gradient and of the force kernel (prefix `sde7_`)

`∫ γ(z,w) dν(w) = 0` (from `∫ Q(z,z') dμ(z') = 0` by differentiation along the velocity line) and
`∫ L(z,w) dν(w) = 0` (the force kernel is centred by the definition of the field `E_s`). -/

@[expose] public section

open MeasureTheory Set Filter Topology Finset
open scoped InnerProductSpace RealInnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB.SoftUniform

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- The mean of the Coulomb kernel against the time-`s` measure is the field `E_s`. -/
lemma sde7_kernel_mean {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) {s : ℝ} (hs : s ∈ softTimeInterval T) (x : Pos) :
    ∫ w : Phase, regularisedKernel 2 χ d (x - position w) ∂(vlasovMeasure g s)
      = regularisedRieszField 2 χ d g s x := by
  have hprob : IsProbabilityMeasure (vlasovMeasure g s) := hD.prob s hs
  have hC2 : ContDiff ℝ 2 (g s) :=
    (hD.regularity.slice_contDiff s hs).of_le (WithTop.coe_le_coe.mpr le_top)
  have hgm : Measurable (g s) := hC2.continuous.measurable
  have hdens : Measurable (fun w : Phase => ENNReal.ofReal (g s w)) :=
    ENNReal.measurable_ofReal.comp hgm
  have hKm : Measurable (regularisedKernel 2 χ d) := pr_regKernel_measurable hD.cutoff hD.d_pos
  have hd := hD.d_pos
  have hKb : ∀ y : Pos, ‖regularisedKernel 2 χ d y‖ ≤ C * (1 / d ^ 2) := fun y =>
    (hD.ker y).trans (mul_le_mul_of_nonneg_left (sdk_E_le hd y) (le_trans zero_le_one hD.C_one))
  have hfm : Measurable (fun w : Phase => regularisedKernel 2 χ d (x - position w)) :=
    hKm.comp (measurable_const.sub (measurable_fst))
  have hfint : Integrable (fun w : Phase => regularisedKernel 2 χ d (x - position w))
      (vlasovMeasure g s) := by
    refine Integrable.mono' (integrable_const (C * (1 / d ^ 2))) hfm.aestronglyMeasurable
      (ae_of_all _ fun w => ?_)
    exact hKb _
  -- the withDensity integral becomes a Lebesgue integral against `g s`
  have hwd : ∫ w : Phase, regularisedKernel 2 χ d (x - position w) ∂(vlasovMeasure g s)
      = ∫ w : Phase, (ENNReal.ofReal (g s w)).toReal • regularisedKernel 2 χ d (x - position w)
          ∂(volume : Measure Phase) := by
    unfold vlasovMeasure
    exact integral_withDensity_eq_integral_toReal_smul hdens
      (ae_of_all _ fun w => ENNReal.ofReal_lt_top) _
  have hpos : ∀ w : Phase, (ENNReal.ofReal (g s w)).toReal = g s w := fun w =>
    ENNReal.toReal_ofReal (le_of_lt (hD.pos s hs w))
  simp_rw [hpos] at hwd
  -- integrability of the density-weighted kernel on phase space
  have hint' : Integrable (fun w : Phase => g s w • regularisedKernel 2 χ d (x - position w))
      (volume : Measure Phase) := by
    have h := (integrable_withDensity_iff_integrable_smul' hdens
      (ae_of_all _ fun w => ENNReal.ofReal_lt_top)
      (g := fun w : Phase => regularisedKernel 2 χ d (x - position w))).1 hfint
    simpa [hpos] using h
  rw [hwd, Measure.volume_eq_prod, integral_prod _ (by
    rw [← Measure.volume_eq_prod]; exact hint')]
  unfold regularisedRieszField spatialDensity
  congr 1
  funext y
  simp only [position]
  rw [integral_smul_const]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- The force kernel is centred in the second mark under the time-`s` measure. -/
lemma sde7_M2_L {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) {s : ℝ} (hs : s ∈ softTimeInterval T) (z : Phase) :
    ∫ w : Phase, regularisedForceKernel 2 χ d g s z w ∂(vlasovMeasure g s) = 0 := by
  have hprob : IsProbabilityMeasure (vlasovMeasure g s) := hD.prob s hs
  have hKm : Measurable (regularisedKernel 2 χ d) := pr_regKernel_measurable hD.cutoff hD.d_pos
  have hd := hD.d_pos
  have hKb : ∀ y : Pos, ‖regularisedKernel 2 χ d y‖ ≤ C * (1 / d ^ 2) := fun y =>
    (hD.ker y).trans (mul_le_mul_of_nonneg_left (sdk_E_le hd y) (le_trans zero_le_one hD.C_one))
  have hfm : Measurable (fun w : Phase => regularisedKernel 2 χ d (position z - position w)) :=
    hKm.comp (measurable_const.sub (measurable_fst))
  have hfint : Integrable (fun w : Phase => regularisedKernel 2 χ d (position z - position w))
      (vlasovMeasure g s) := by
    refine Integrable.mono' (integrable_const (C * (1 / d ^ 2))) hfm.aestronglyMeasurable
      (ae_of_all _ fun w => ?_)
    exact hKb _
  have hmean := sde7_kernel_mean hD hs (position z)
  unfold regularisedForceKernel
  rw [integral_sub hfint (integrable_const _), integral_const, hmean]
  simp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- The velocity gradient of the transported kernel is centred in the second mark. -/
lemma sde7_M2_gamma {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) {s : ℝ} (hs : s ∈ softTimeInterval T) {Q : Phase → Phase → ℝ}
    (hQ : ContDiff ℝ 1 (fun p : Phase × Phase => Q p.1 p.2)) {MQ : ℝ}
    (hQv : ∀ z w : Phase, |Q z w| ≤ MQ)
    (hQd : ∀ p : Phase × Phase, ‖fderiv ℝ (fun q : Phase × Phase => Q q.1 q.2) p‖ ≤ MQ)
    (hcent : ∀ z : Phase, ∫ z', Q z z' ∂(vlasovMeasure g 0) = 0) (z : Phase) :
    ∫ w : Phase, beG (sde5Qs Φ s Q) z w ∂(vlasovMeasure g s) = 0 := by
  have h0 : (0 : ℝ) ∈ softTimeInterval T := ⟨le_rfl, hD.T_pos.le⟩
  have : IsProbabilityMeasure (vlasovMeasure g 0) := hD.prob 0 h0
  have : IsProbabilityMeasure (vlasovMeasure g s) := hD.prob s hs
  have hC0 : 0 ≤ C := le_trans zero_le_one hD.C_one
  have hQs : ContDiff ℝ 1 (fun p : Phase × Phase => sde5Qs Φ s Q p.1 p.2) :=
    sde5_Qs_contDiff hD hs hQ
  have hγm : Measurable (fun p : Phase × Phase => beG (sde5Qs Φ s Q) p.1 p.2) :=
    be_beG_measurable hQs
  have hγb : ∀ x y : Phase, ‖beG (sde5Qs Φ s Q) x y‖ ≤ MQ * C := fun x y =>
    sde5_beG_bound hD hs hQ hQd x y
  have hint : Integrable (fun w : Phase => beG (sde5Qs Φ s Q) z w) (vlasovMeasure g s) := by
    refine Integrable.mono' (integrable_const (MQ * C))
      ((hγm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
      (ae_of_all _ fun w => ?_)
    exact hγb _ _
  -- the velocity line through `z`
  have hline : ∀ u : Pos, ∫ w : Phase, ⟪beG (sde5Qs Φ s Q) z w, u⟫_ℝ ∂(vlasovMeasure g s) = 0 := by
    intro u
    set pt : ℝ → Phase := fun t => (z.1, z.2 + t • u) with hpt
    have hsec : ∀ t : ℝ, HasDerivAt (fun t : ℝ => z.2 + t • u) u t := fun t => by
      simpa using ((hasDerivAt_id t).smul_const u).const_add z.2
    have hcurve : ∀ t : ℝ, HasDerivAt pt (0, u) t := fun t =>
      (hasDerivAt_const t z.1).prodMk (hsec t)
    have hq : ∀ w : Phase, ContDiff ℝ 1 (fun a : Phase => sde5Qs Φ s Q a w) := fun w =>
      hQs.comp (contDiff_id.prodMk contDiff_const)
    have hdd : ∀ w : Phase, ∀ t : ℝ, HasDerivAt (fun t : ℝ => sde5Qs Φ s Q (pt t) w)
        ⟪beG (sde5Qs Φ s Q) (pt t) w, u⟫_ℝ t := by
      intro w t
      have hF : HasFDerivAt (fun a : Phase => sde5Qs Φ s Q a w)
          (fderiv ℝ (fun a : Phase => sde5Qs Φ s Q a w) (pt t)) (pt t) :=
        ((hq w).differentiable (by norm_num) (pt t)).hasFDerivAt
      have h := hF.comp_hasDerivAt t (hcurve t)
      rw [sde5_fderiv_vel (sde5Qs Φ s Q) hQs w (pt t) u] at h
      exact h
    have hmeasF : ∀ t : ℝ, Measurable (fun w : Phase => sde5Qs Φ s Q (pt t) w) := fun t =>
      (hQs.continuous.comp (continuous_const.prodMk continuous_id)).measurable
    have hder := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := vlasovMeasure g s)
      (F := fun t w => sde5Qs Φ s Q (pt t) w)
      (F' := fun t w => ⟪beG (sde5Qs Φ s Q) (pt t) w, u⟫_ℝ) (x₀ := (0 : ℝ))
      (s := Set.univ) (bound := fun _ => MQ * C * ‖u‖) Filter.univ_mem
      (Filter.Eventually.of_forall fun t => (hmeasF t).aestronglyMeasurable)
      (sde5_integrable_of_bdd (hmeasF 0) (M := MQ) (fun w => hQv _ _))
      (((hγm.comp (measurable_const.prodMk measurable_id)).inner measurable_const).aestronglyMeasurable)
      (ae_of_all _ fun w t _ => by
        refine (norm_inner_le_norm _ _).trans ?_
        exact mul_le_mul_of_nonneg_right (hγb _ _) (norm_nonneg _))
      (integrable_const _)
      (ae_of_all _ fun w t _ => hdd w t)
    have hzero : ∀ t : ℝ, ∫ w : Phase, sde5Qs Φ s Q (pt t) w ∂(vlasovMeasure g s) = 0 := by
      intro t
      rw [sde5_push_integral hD hs _ (hmeasF t)]
      simp only [sde5Qs, sde5_back_forth hD hs]
      exact hcent _
    have hconst : HasDerivAt (fun t : ℝ => ∫ w : Phase, sde5Qs Φ s Q (pt t) w ∂(vlasovMeasure g s))
        0 0 := by
      simp only [hzero]
      exact hasDerivAt_const _ _
    have hval : ∫ w : Phase, ⟪beG (sde5Qs Φ s Q) (pt 0) w, u⟫_ℝ ∂(vlasovMeasure g s) = 0 :=
      hder.2.unique hconst
    have hp0 : pt 0 = z := by simp [hpt]
    rw [hp0] at hval
    exact hval
  set v := ∫ w : Phase, beG (sde5Qs Φ s Q) z w ∂(vlasovMeasure g s) with hv
  have hvv : ⟪v, v⟫_ℝ = 0 := by
    have h1 := hline v
    have h2 : ∫ w : Phase, ⟪beG (sde5Qs Φ s Q) z w, v⟫_ℝ ∂(vlasovMeasure g s)
        = ∫ w : Phase, ⟪v, beG (sde5Qs Φ s Q) z w⟫_ℝ ∂(vlasovMeasure g s) := by
      congr 1
      funext w
      exact real_inner_comm _ _
    rw [h2, integral_inner hint v] at h1
    exact h1
  exact inner_self_eq_zero.mp hvv

end RieszChaos.ProofsB
