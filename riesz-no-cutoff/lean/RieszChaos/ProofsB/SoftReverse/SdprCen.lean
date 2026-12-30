module

public import RieszChaos.ProofsB.SoftReverse.SdprField
public import RieszChaos.ProofsB.SoftReverse.SdfcFam
public import RieszChaos.ProofsB.SoftReverse.SdkRow3
public import RieszChaos.ProofsB.SoftReverse.SdkBound
public import RieszChaos.ProofsB.SoftReverse.SdyKer
public import RieszChaos.ProofsB.SoftReverse.SdtRowMain

/-! # Centring term of `sdpr_hR` (prefix `sdpr_`)

The regularised fields of the family `fd N` at `Φ N` and of the limit `f` at `Φ0` are averages
over the common initial measure `vlasovMeasure f 0`.  Their difference is bounded by the
kernel Lipschitz bound along the flow difference, integrated against the `E_3` row bound.
Result: `‖E^N_s(X^N_z) - E_s(X^0_z)‖ ≤ 3 c₃ C(1+2K)^3 2K √d`. -/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB.SoftUniform

lemma sdpr_cont_frame {Φ : ℝ → ℝ → Phase → Phase} {T0 s : ℝ}
    (hc : ContDiffOn ℝ 1 (fun p : ℝ × Phase => Φ p.1 0 p.2)
      ((softTimeInterval T0) ×ˢ (Set.univ : Set Phase)))
    (hs : s ∈ softTimeInterval T0) : Continuous (fun z : Phase => Φ s 0 z) := by
  have hc' : ContinuousOn (fun p : ℝ × Phase => Φ p.1 0 p.2)
      ((softTimeInterval T0) ×ˢ (Set.univ : Set Phase)) := hc.continuousOn
  have hsl : Continuous (fun z : Phase => ((s, z) : ℝ × Phase)) := by fun_prop
  exact hc'.comp_continuous hsl (fun z => ⟨hs, Set.mem_univ _⟩)

lemma sdpr_integrable_bdd {μ : Measure Phase} [IsFiniteMeasure μ] {E : Type*}
    [NormedAddCommGroup E] {F : Phase → E} (hF : Continuous F) {M : ℝ}
    (hb : ∀ w, ‖F w‖ ≤ M) : Integrable F μ :=
  Integrable.mono' (integrable_const M) hF.aestronglyMeasurable (ae_of_all _ hb)

/-- `d (1 + log (1/d)) ≤ 3 √d` on `(0,1]`. -/
lemma sdpr_dlog {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) :
    d * (1 + Real.log (1 / d)) ≤ 3 * Real.sqrt d := by
  have hu0 : 0 < Real.sqrt d := Real.sqrt_pos.2 hd
  have hu1 : Real.sqrt d ≤ 1 := by
    have := Real.sqrt_le_sqrt hd1
    rwa [Real.sqrt_one] at this
  have hdu : d = (Real.sqrt d) ^ 2 := (Real.sq_sqrt hd.le).symm
  have hlog : Real.log (1 / d) = 2 * Real.log (1 / Real.sqrt d) := by
    have : 1 / d = (1 / Real.sqrt d) ^ 2 := by
      rw [div_pow, one_pow, ← hdu]
    rw [this, Real.log_pow]
    norm_num
  have hl : Real.sqrt d * Real.log (1 / Real.sqrt d) ≤ 1 := by
    have h1 := Real.log_le_sub_one_of_pos (one_div_pos.2 hu0)
    have h2 : Real.sqrt d * Real.log (1 / Real.sqrt d) ≤ Real.sqrt d * (1 / Real.sqrt d - 1) :=
      mul_le_mul_of_nonneg_left h1 hu0.le
    have h3 : Real.sqrt d * (1 / Real.sqrt d - 1) = 1 - Real.sqrt d := by
      field_simp
    linarith
  set u := Real.sqrt d with hu
  calc d * (1 + Real.log (1 / d)) = u ^ 2 * (1 + 2 * Real.log (1 / u)) := by
        rw [hlog, hdu]
    _ = u ^ 2 + 2 * u * (u * Real.log (1 / u)) := by ring
    _ ≤ u ^ 2 + 2 * u * 1 := by
        have := mul_le_mul_of_nonneg_left hl (by positivity : (0:ℝ) ≤ 2 * u)
        linarith
    _ ≤ 3 * u := by nlinarith
    _ = 3 * Real.sqrt d := rfl

theorem sdpr_centre {σ T0 : ℝ} {χ : ℝ → ℝ} {B : SoftBounds} {f : ℝ → Phase → ℝ}
    {fd : ℕ → ℝ → Phase → ℝ} (h : SoftSetup σ T0 χ B f fd)
    {Φ0 : ℝ → ℝ → Phase → Phase} (hΦ0 : IsSoftVlasovFrameOn T0 f Φ0)
    (Φ : ℕ → ℝ → ℝ → Phase → Phase) {T : ℝ} (hT : 0 < T) (hTT0 : T ≤ T0) (C : ℝ)
    (hD : ∀ N : ℕ, 1 ≤ N → SdyData C (softCutoffScale σ N) T χ (fd N) (Φ N))
    {Kf : ℝ} (hK0 : 0 ≤ Kf)
    (hKf : ∀ N : ℕ, 1 ≤ N → ∀ s ∈ softTimeInterval T, ∀ z : Phase,
      dist (Φ N s 0 z) (Φ0 s 0 z) ≤ Kf * softCutoffScale σ N)
    {c3 : ℝ} (hc3nn : 0 ≤ c3)
    (hc3 : ∀ N : ℕ, 1 ≤ N → ∀ s ∈ softTimeInterval T, ∀ z : Phase,
      ∫ z', sdyE 3 (softCutoffScale σ N) (sdyX (Φ N) s z z') ∂(vlasovMeasure (fd N) 0) ≤
        c3 * (1 + Real.log (1 / softCutoffScale σ N)))
    (N : ℕ) (hN : 1 ≤ N) {s : ℝ} (hs : s ∈ softTimeInterval T) (z : Phase) :
    ‖regularisedRieszField 2 χ (softCutoffScale σ N) (fd N) s (position (Φ N s 0 z)) -
        regularisedRieszField 2 χ (softCutoffScale σ N) f s (position (Φ0 s 0 z))‖ ≤
      3 * (c3 * (C * (1 + 2 * Kf) ^ 3 * (2 * Kf))) * Real.sqrt (softCutoffScale σ N) := by
  have hDN := hD N hN
  have hd : 0 < softCutoffScale σ N := hDN.d_pos
  have hd1 : softCutoffScale σ N ≤ 1 := hDN.d_le
  have hC0 : 0 ≤ C := le_trans zero_le_one hDN.C_one
  have hsT0 : s ∈ softTimeInterval T0 := ⟨hs.1, hs.2.trans hTT0⟩
  have h0 : (0 : ℝ) ∈ softTimeInterval T := ⟨le_rfl, hT.le⟩
  have e : vlasovMeasure (fd N) 0 = vlasovMeasure f 0 := by
    unfold vlasovMeasure; rw [h.same_initial N]
  have : IsProbabilityMeasure (vlasovMeasure f 0) := by
    rw [← e]; exact hDN.prob 0 h0
  have hK' : Continuous (regularisedKernel 2 χ (softCutoffScale σ N)) :=
    (rk_regKernel_contDiff (by norm_num) hDN.cutoff hd).continuous
  have hKm : Measurable (regularisedKernel 2 χ (softCutoffScale σ N)) := hK'.measurable
  have hKb : ∀ y : Pos, ‖regularisedKernel 2 χ (softCutoffScale σ N) y‖ ≤
      C * (1 / softCutoffScale σ N ^ 2) := fun y =>
    (hDN.ker y).trans (mul_le_mul_of_nonneg_left (sdk_E_le hd y) hC0)
  have hpa : Continuous (fun w : Phase => position (Φ N s 0 w)) :=
    continuous_fst.comp (sdfcFam_frame_cont hDN.frame hs)
  have hpa0 : Continuous (fun w : Phase => position (Φ0 s 0 w)) :=
    continuous_fst.comp (sdpr_cont_frame hΦ0.contDiffOn hsT0)
  have hEN := sdpr_regField_cov χ (softCutoffScale σ N) (fun w => (hDN.pos s hs w).le)
    (hDN.classical.integrable s hs) (hDN.frame.pushes_measure s hs) hKb hKm
    (position (Φ N s 0 z))
  have hE0 := sdpr_regField_cov (g := f) (Φ := Φ0) χ (softCutoffScale σ N)
    (fun w => (SoftProfileCoulomb.positive_at h.limitingLegacy hsT0 w).le)
    (h.limitingLegacy.classical.integrable s hsT0) (hΦ0.pushes_measure s hsT0) hKb hKm
    (position (Φ0 s 0 z))
  rw [e] at hEN
  rw [hEN, hE0]
  have hint1 : Integrable (fun w : Phase => regularisedKernel 2 χ (softCutoffScale σ N)
      (position (Φ N s 0 z) - position (Φ N s 0 w))) (vlasovMeasure f 0) :=
    sdpr_integrable_bdd (hK'.comp (continuous_const.sub hpa)) (fun w => hKb _)
  have hint2 : Integrable (fun w : Phase => regularisedKernel 2 χ (softCutoffScale σ N)
      (position (Φ0 s 0 z) - position (Φ0 s 0 w))) (vlasovMeasure f 0) :=
    sdpr_integrable_bdd (hK'.comp (continuous_const.sub hpa0)) (fun w => hKb _)
  have hpt : ∀ w : Phase,
      ‖regularisedKernel 2 χ (softCutoffScale σ N) (position (Φ0 s 0 z) - position (Φ0 s 0 w)) -
        regularisedKernel 2 χ (softCutoffScale σ N) (position (Φ N s 0 z) - position (Φ N s 0 w))‖ ≤
        (C * (1 + 2 * Kf) ^ 3 * (2 * Kf) * softCutoffScale σ N) *
          sdyE 3 (softCutoffScale σ N) (sdyX (Φ N) s z w) := by
    intro w
    have hyd : ‖(position (Φ N s 0 z) - position (Φ N s 0 w)) -
        (position (Φ0 s 0 z) - position (Φ0 s 0 w))‖ ≤ 2 * Kf * softCutoffScale σ N := by
      have h1 : ‖position (Φ N s 0 z) - position (Φ0 s 0 z)‖ ≤
          dist (Φ N s 0 z) (Φ0 s 0 z) := sdy_norm_position_sub_le _ _
      have h2 : ‖position (Φ N s 0 w) - position (Φ0 s 0 w)‖ ≤
          dist (Φ N s 0 w) (Φ0 s 0 w) := sdy_norm_position_sub_le _ _
      have h3 := hKf N hN s hs z
      have h4 := hKf N hN s hs w
      have hrw : (position (Φ N s 0 z) - position (Φ N s 0 w)) -
          (position (Φ0 s 0 z) - position (Φ0 s 0 w)) =
          (position (Φ N s 0 z) - position (Φ0 s 0 z)) -
            (position (Φ N s 0 w) - position (Φ0 s 0 w)) := by abel
      rw [hrw]
      have h5 := norm_sub_le (position (Φ N s 0 z) - position (Φ0 s 0 z))
        (position (Φ N s 0 w) - position (Φ0 s 0 w))
      nlinarith
    have hk := sdpr_ker_diff hDN.cutoff hd hK0 hC0 hDN.ker_deriv
      (position (Φ N s 0 z) - position (Φ N s 0 w))
      (position (Φ0 s 0 z) - position (Φ0 s 0 w)) hyd
    exact hk.trans (le_of_eq (by unfold sdyX; ring))
  have hKc : 0 ≤ C * (1 + 2 * Kf) ^ 3 * (2 * Kf) :=
    mul_nonneg (mul_nonneg hC0 (pow_nonneg (by linarith) 3)) (by linarith)
  have hKcd : 0 ≤ C * (1 + 2 * Kf) ^ 3 * (2 * Kf) * softCutoffScale σ N :=
    mul_nonneg hKc hd.le
  have hEint : Integrable (fun w : Phase => (C * (1 + 2 * Kf) ^ 3 * (2 * Kf) *
      softCutoffScale σ N) * sdyE 3 (softCutoffScale σ N) (sdyX (Φ N) s z w))
      (vlasovMeasure f 0) := by
    have hEc : Continuous (fun w : Phase => sdyE 3 (softCutoffScale σ N) (sdyX (Φ N) s z w)) :=
      (sdk_E_continuous 3 hd).comp (continuous_const.sub hpa)
    have hEi : Integrable (fun w : Phase => sdyE 3 (softCutoffScale σ N) (sdyX (Φ N) s z w))
        (vlasovMeasure f 0) :=
      sdpr_integrable_bdd hEc (M := 1 / softCutoffScale σ N ^ 3) (fun w => by
        rw [Real.norm_of_nonneg (sdpr_E_nonneg 3 _ hd _)]
        exact sdk_E3_le hd _)
    exact hEi.const_mul _
  have hc3' := hc3 N hN s hs z
  rw [e] at hc3'
  rw [norm_sub_rev]
  calc ‖(∫ w : Phase, regularisedKernel 2 χ (softCutoffScale σ N)
        (position (Φ0 s 0 z) - position (Φ0 s 0 w)) ∂(vlasovMeasure f 0)) -
      ∫ w : Phase, regularisedKernel 2 χ (softCutoffScale σ N)
        (position (Φ N s 0 z) - position (Φ N s 0 w)) ∂(vlasovMeasure f 0)‖
      = ‖∫ w : Phase, (regularisedKernel 2 χ (softCutoffScale σ N)
          (position (Φ0 s 0 z) - position (Φ0 s 0 w)) -
        regularisedKernel 2 χ (softCutoffScale σ N)
          (position (Φ N s 0 z) - position (Φ N s 0 w))) ∂(vlasovMeasure f 0)‖ := by
        rw [integral_sub hint2 hint1]
    _ ≤ ∫ w : Phase, (C * (1 + 2 * Kf) ^ 3 * (2 * Kf) * softCutoffScale σ N) *
          sdyE 3 (softCutoffScale σ N) (sdyX (Φ N) s z w) ∂(vlasovMeasure f 0) :=
        norm_integral_le_of_norm_le hEint (ae_of_all _ hpt)
    _ = (C * (1 + 2 * Kf) ^ 3 * (2 * Kf) * softCutoffScale σ N) *
          ∫ w : Phase, sdyE 3 (softCutoffScale σ N) (sdyX (Φ N) s z w)
            ∂(vlasovMeasure f 0) := integral_const_mul _ _
    _ ≤ (C * (1 + 2 * Kf) ^ 3 * (2 * Kf) * softCutoffScale σ N) *
          (c3 * (1 + Real.log (1 / softCutoffScale σ N))) :=
        mul_le_mul_of_nonneg_left hc3' hKcd
    _ = (C * (1 + 2 * Kf) ^ 3 * (2 * Kf) * c3) *
          (softCutoffScale σ N * (1 + Real.log (1 / softCutoffScale σ N))) := by ring
    _ ≤ (C * (1 + 2 * Kf) ^ 3 * (2 * Kf) * c3) *
          (3 * Real.sqrt (softCutoffScale σ N)) :=
        mul_le_mul_of_nonneg_left (sdpr_dlog hd hd1) (mul_nonneg hKc hc3nn)
    _ = 3 * (c3 * (C * (1 + 2 * Kf) ^ 3 * (2 * Kf))) * Real.sqrt (softCutoffScale σ N) := by ring

end RieszChaos.ProofsB
