module

public import RieszChaos.ProofsB.EcSVarInt

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology Interval InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB.EcS

open RieszChaos RieszChaos.ProofsB.M6

variable {μ : Measure Phase} [IsProbabilityMeasure μ] {Kx : ℝ → Phase → Phase → ℝ}

/-- The `∂ₓK`-term of the phase gradient is jointly continuous near `q0`. -/
lemma ecs_first_term_cont (hK : WKernel μ Kx) (q0 : (ℝ × ℝ) × (Phase × Phase)) {R : ℝ}
    (hR1 : |q0.1.2| < R) (hR2 : |q0.1.1| < R) (hR0 : 0 ≤ R) :
    ContinuousAt (fun q : (ℝ × ℝ) × (Phase × Phase) =>
      ∫ r in q.1.2..q.1.1, fderiv ℝ (fun y : Phase × Phase => Kx r y.1 y.2) q.2) q0 := by
  have ha : ContinuousAt (fun q : (ℝ × ℝ) × (Phase × Phase) => q.1.2) q0 :=
    (continuous_snd.comp continuous_fst).continuousAt
  have hb : ContinuousAt (fun q : (ℝ × ℝ) × (Phase × Phase) => q.1.1) q0 :=
    (continuous_fst.comp continuous_fst).continuousAt
  refine ecs_continuousAt_var_interval (R := R) (C := hK.dbd.choose)
    (g := fun q r => fderiv ℝ (fun y : Phase × Phase => Kx r y.1 y.2) q.2) ha hb ?_ ?_
    hK.dbd.choose_spec.1 ?_
  · intro q
    have hm := wk_measurable_fderiv_phase hK.cont
    exact hm.comp (measurable_id.prodMk (measurable_const (a := q.2)))
  · intro r
    exact (((hK.diff r).continuous_fderiv one_ne_zero).comp continuous_snd).continuousAt
  · filter_upwards [ecs_eventually_Icc ha hR1, ecs_eventually_Icc hb hR2] with q h1 h2
    exact ⟨h1, h2, fun r _ => hK.dbd.choose_spec.2 r q.2⟩

set_option maxHeartbeats 800000 in
/-- The `∂ₓB`-term (double interval integral) of the phase gradient is jointly
continuous near `q0`. -/
lemma ecs_second_term_cont (hK : WKernel μ Kx) {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hTc : Continuous Tx) {M : ℝ} (hM : ∀ r, ‖Tx r‖ ≤ M) (q0 : (ℝ × ℝ) × (Phase × Phase))
    {R : ℝ} (hR1 : |q0.1.2| < R) (hR2 : |q0.1.1| < R) (hR0 : 0 ≤ R) :
    ContinuousAt (fun q : (ℝ × ℝ) × (Phase × Phase) =>
      ∫ r in q.1.2..q.1.1, ∫ r' in q.1.2..r, kpBd hK Tx r r' q.2) q0 := by
  obtain ⟨Cb, hCb0, hCb⟩ := kpBd_bound_R hK hTc hM hR0
  have ha : ContinuousAt (fun q : (ℝ × ℝ) × (Phase × Phase) => q.1.2) q0 :=
    (continuous_snd.comp continuous_fst).continuousAt
  have hb : ContinuousAt (fun q : (ℝ × ℝ) × (Phase × Phase) => q.1.1) q0 :=
    (continuous_fst.comp continuous_fst).continuousAt
  have hbdEv : ∀ᶠ q in 𝓝 q0, q.1.2 ∈ Icc (-R) R ∧ q.1.1 ∈ Icc (-R) R := by
    filter_upwards [ecs_eventually_Icc ha hR1, ecs_eventually_Icc hb hR2] with q h1 h2
    exact ⟨h1, h2⟩
  have hmeas2 : ∀ q : (ℝ × ℝ) × (Phase × Phase), Measurable
      (fun r : ℝ => ∫ r' in q.1.2..r, kpBd hK Tx r r' q.2) := by
    intro q
    have hf : Measurable (fun p : ((Phase × Phase) × ℝ) × ℝ =>
        kpBd hK Tx p.1.2 p.2 p.1.1) := kpBd_measurable_reindex hK hTc hM
    have hS := wk_stronglyMeasurable_intervalIntegral_param
      (f := fun p : ((Phase × Phase) × ℝ) × ℝ => kpBd hK Tx p.1.2 p.2 p.1.1) hf q.1.2
    have hc : Measurable (fun r : ℝ => (q.2, r)) := measurable_const.prodMk measurable_id
    exact hS.measurable.comp hc
  have hcont2 : ∀ r : ℝ, ContinuousAt
      (fun q : (ℝ × ℝ) × (Phase × Phase) => ∫ r' in q.1.2..r, kpBd hK Tx r r' q.2) q0 := by
    intro r
    exact ecs_kpBd_inner_cont hK hTc hM r (s := fun q : (ℝ × ℝ) × (Phase × Phase) => q.1.2)
      (x := fun q : (ℝ × ℝ) × (Phase × Phase) => q.2)
      (continuous_snd.comp continuous_fst).continuousAt continuous_snd.continuousAt
  have hbd2 : ∀ᶠ q in 𝓝 q0, ∀ r ∈ Icc (-R) R,
      ‖∫ r' in q.1.2..r, kpBd hK Tx r r' q.2‖ ≤ Cb * (2 * R) := by
    filter_upwards [hbdEv] with q hq
    intro r hr
    have hsI : q.1.2 ∈ Icc (-R) R := hq.1
    have hrR : |r| ≤ R := abs_le.2 hr
    have hbnd : ∀ r' ∈ Ι q.1.2 r, ‖kpBd hK Tx r r' q.2‖ ≤ Cb := by
      intro r' hr'
      have hm' : r' ∈ Icc (-R) R := Set.uIcc_subset_Icc hsI hr (Set.uIoc_subset_uIcc hr')
      exact hCb r r' hrR (abs_le.2 hm') q.2
    have hlen : |r - q.1.2| ≤ 2 * R := abs_le.2 ⟨by linarith [hr.1, hr.2, hsI.1, hsI.2],
      by linarith [hr.1, hr.2, hsI.1, hsI.2]⟩
    calc ‖∫ r' in q.1.2..r, kpBd hK Tx r r' q.2‖ ≤ Cb * |r - q.1.2| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hbnd
      _ ≤ Cb * (2 * R) := mul_le_mul_of_nonneg_left hlen hCb0
  have hC2 : (0 : ℝ) ≤ Cb * (2 * R) := mul_nonneg hCb0 (by linarith)
  have hbdAll : ∀ᶠ q in 𝓝 q0, q.1.2 ∈ Icc (-R) R ∧ q.1.1 ∈ Icc (-R) R ∧
      ∀ r ∈ Icc (-R) R, ‖∫ r' in q.1.2..r, kpBd hK Tx r r' q.2‖ ≤ Cb * (2 * R) :=
    hbdEv.and hbd2 |>.mono fun q hq => ⟨hq.1.1, hq.1.2, hq.2⟩
  exact ecs_continuousAt_var_interval (Y := (ℝ × ℝ) × (Phase × Phase))
    (E := Phase × Phase →L[ℝ] ℝ) (R := R) (C := Cb * (2 * R))
    (g := fun q r => ∫ r' in q.1.2..r, kpBd hK Tx r r' q.2) (a := fun q => q.1.2)
    (b := fun q => q.1.1) (y₀ := q0) ha hb hmeas2 hcont2 hC2 hbdAll

set_option maxHeartbeats 800000 in
/-- Joint continuity of the phase gradient of `kpC` in the parameters `(t,s)` and the
phase point `x`, for a weak kernel (no second derivatives needed).  The formula is
`fderiv (kpC t s) x = -∫ₛᵗ ∂ₓK + ∫ₛᵗ ∫ₛʳ ∂ₓB`. -/
theorem ecs_kpC_fderiv_joint (hK : WKernel μ Kx) {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hTc : Continuous Tx) {M : ℝ} (hM : ∀ r, ‖Tx r‖ ≤ M) :
    Continuous (fun q : (ℝ × ℝ) × (Phase × Phase) =>
      fderiv ℝ (fun y : Phase × Phase => kpC hK Tx q.1.1 q.1.2 y.1 y.2) q.2) := by
  rw [continuous_iff_continuousAt]
  intro q0
  have he : (fun q : (ℝ × ℝ) × (Phase × Phase) =>
      fderiv ℝ (fun y : Phase × Phase => kpC hK Tx q.1.1 q.1.2 y.1 y.2) q.2) =
      fun q => -(∫ r in q.1.2..q.1.1, fderiv ℝ (fun y : Phase × Phase => Kx r y.1 y.2) q.2)
        + ∫ r in q.1.2..q.1.1, ∫ r' in q.1.2..r, kpBd hK Tx r r' q.2 := by
    funext q
    exact (kpC_hasFDerivAt_phase hK hTc hM q.1.1 q.1.2 q.2).fderiv
  rw [he]
  obtain ⟨R, hR1, hR2, hR0⟩ : ∃ R : ℝ, |q0.1.2| < R ∧ |q0.1.1| < R ∧ 0 ≤ R :=
    ⟨|q0.1.2| + |q0.1.1| + 1, by linarith [abs_nonneg q0.1.2, abs_nonneg q0.1.1],
      by linarith [abs_nonneg q0.1.2, abs_nonneg q0.1.1],
      by linarith [abs_nonneg q0.1.2, abs_nonneg q0.1.1]⟩
  exact (ecs_first_term_cont hK q0 hR1 hR2 hR0).neg.add
    (ecs_second_term_cont hK hTc hM q0 hR1 hR2 hR0)

end RieszChaos.ProofsB.EcS
