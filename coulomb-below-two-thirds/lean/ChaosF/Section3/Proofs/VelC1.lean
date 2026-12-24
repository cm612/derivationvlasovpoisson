module

public import ChaosF.Section3.Proofs.VelB

/-! # Part F, Section 3: velocity centres, bump estimates (FILE VelC1, prefix `vlc_`)

Elementary facts on the bump `vlc_psi` used in the velocity centres:
* a bump at distance at least `10 R` from its centre vanishes (`vlc_far_zero`);
* the gradient of the bump is bounded (`vlc_grad_bound`);
* if the centres are `100 R` apart, the velocity derivative of the sum of bumps has norm at most `L / R`
  (`vlc_sum_le`, `vlc_fderiv_sum_le`);
* the balance of one bump along one label, from the entry time (`vlc_balance`);
* the integral over `[0, t]` of an indicator of `[e, q)` times a continuous function (`vlc_ind_Ico`). -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF MeasureTheory Set Classical Filter Topology

/-- A bump at distance at least `10 R` from its centre vanishes. -/
lemma vlc_far_zero {R : ℝ} (hR : 0 < R) {v z : Pos} (h : 10 * R ≤ ‖v - z‖) :
    vlc_psi (R⁻¹ • (v - z)) = 0 := by
  apply vlc_psi_zero
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
  have h1 : R⁻¹ * (10 * R) = 10 := by field_simp
  have h2 := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hR.le)
  linarith

/-- The gradient of the bump is bounded on the whole space. -/
lemma vlc_grad_bound : ∃ L : ℝ, 0 ≤ L ∧ ∀ x : Pos, ‖fderiv ℝ vlc_psi x‖ ≤ L := by
  obtain ⟨L, hL⟩ := (vlc_psi_contDiff.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (HasCompactSupport.fderiv (𝕜 := ℝ) vlc_psi_compact)
  exact ⟨max L 0, le_max_right _ _, fun x => (hL x).trans (le_max_left _ _)⟩

/-- A finite sum of operators, of norm at most `B`, of which at most one is nonzero, has norm at most `B`. -/
lemma vlc_sum_le {ι : Type*} (S : Finset ι) (f : ι → Pos →L[ℝ] ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ α ∈ S, ‖f α‖ ≤ B) (hone : ∀ α ∈ S, ∀ β ∈ S, α ≠ β → f α = 0 ∨ f β = 0) :
    ‖∑ α ∈ S, f α‖ ≤ B := by
  by_cases h : ∃ α ∈ S, f α ≠ 0
  · obtain ⟨α₁, hα₁, hne⟩ := h
    have hs : ∑ α ∈ S, f α = f α₁ := by
      apply Finset.sum_eq_single_of_mem α₁ hα₁
      intro β hβ hβα
      rcases hone α₁ hα₁ β hβ (Ne.symm hβα) with h0 | h0
      · exact absurd h0 hne
      · exact h0
    rw [hs]
    exact hf α₁ hα₁
  · push_neg at h
    rw [Finset.sum_eq_zero (fun α hα => h α hα), norm_zero]
    exact hB

/-- The velocity derivative of a sum of bumps `R⁻¹ ψ((v - z_α)/R)`, with centres `100 R` apart, has norm at most `L / R`. -/
lemma vlc_fderiv_sum_le {ι : Type*} (S : Finset ι) (R : ℝ) (hR : 0 < R) (z : ι → Pos) (v w : Pos)
    (hsep : ∀ α ∈ S, ∀ β ∈ S, α ≠ β → 100 * R ≤ ‖z α - z β‖) {L : ℝ} (hL : 0 ≤ L)
    (hLb : ∀ x : Pos, ‖fderiv ℝ vlc_psi x‖ ≤ L) :
    ‖(∑ α ∈ S, R⁻¹ • fderiv ℝ vlc_psi (R⁻¹ • (v - z α))) w‖ ≤ R⁻¹ * L * ‖w‖ := by
  have hB : ‖∑ α ∈ S, R⁻¹ • fderiv ℝ vlc_psi (R⁻¹ • (v - z α))‖ ≤ R⁻¹ * L := by
    apply vlc_sum_le S _ (by positivity)
    · intro α _
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
      exact mul_le_mul_of_nonneg_left (hLb _) (inv_nonneg.mpr hR.le)
    · intro α hα β hβ hne
      by_contra hc
      push_neg at hc
      obtain ⟨hα0, hβ0⟩ := hc
      have hnz : ∀ γ' : ι, R⁻¹ • fderiv ℝ vlc_psi (R⁻¹ • (v - z γ')) ≠ 0 → ‖v - z γ'‖ ≤ 10 * R := by
        intro γ' hγ'
        by_contra hbig
        push_neg at hbig
        apply hγ'
        have hx : 10 < ‖R⁻¹ • (v - z γ')‖ := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
          have h1 : R⁻¹ * (10 * R) = 10 := by field_simp
          have h2 := mul_lt_mul_of_pos_left hbig (inv_pos.mpr hR)
          linarith
        rw [vlc_fderiv_zero hx, smul_zero]
      have h1 := hnz α hα0
      have h2 := hnz β hβ0
      have htri : ‖z α - z β‖ ≤ ‖v - z α‖ + ‖v - z β‖ := by
        calc ‖z α - z β‖ = ‖(v - z β) - (v - z α)‖ := by congr 1; abel
          _ ≤ ‖v - z β‖ + ‖v - z α‖ := norm_sub_le _ _
          _ = ‖v - z α‖ + ‖v - z β‖ := add_comm _ _
      have := hsep α hα β hβ hne
      linarith
  have hop := ContinuousLinearMap.le_opNorm (∑ α ∈ S, R⁻¹ • fderiv ℝ vlc_psi (R⁻¹ • (v - z α))) w
  calc _ ≤ ‖∑ α ∈ S, R⁻¹ • fderiv ℝ vlc_psi (R⁻¹ • (v - z α))‖ * ‖w‖ := hop
    _ ≤ R⁻¹ * L * ‖w‖ := by
      exact mul_le_mul_of_nonneg_right hB (norm_nonneg w)

/-- The balance of one bump along one label from its entry `e` (where it vanishes) to `q`. -/
lemma vlc_balance (v a : ℝ → Pos) (z : Pos) (R : ℝ) (tf e q : ℝ) (he : 0 ≤ e) (heq : e ≤ q) (hq : q ≤ tf)
    (hv : ∀ u ∈ Icc 0 tf, HasDerivWithinAt v (a u) (Icc 0 tf) u) (hac : ContinuousOn a (Icc 0 tf))
    (h0 : vlc_psi (R⁻¹ • (v e - z)) = 0) :
    vlc_psi (R⁻¹ • (v q - z)) = ∫ u in e..q, fderiv ℝ vlc_psi (R⁻¹ • (v u - z)) (R⁻¹ • a u) := by
  rw [← vlc_ftc v a z R tf e q he heq hq hv hac, h0, sub_zero]

/-- The integral over `[0, t]` of the indicator of `[e, q)` times a function continuous on `[0, t]`
is the integral over `[e, q]`, when `0 ≤ e ≤ q ≤ t`. -/
lemma vlc_ind_Ico {g : ℝ → ℝ} {t e q : ℝ} (he : 0 ≤ e) (heq : e ≤ q) (hq : q ≤ t)
    (hg : ContinuousOn g (Icc 0 t)) :
    ∫ u in (0 : ℝ)..t, (Ico e q).indicator g u = ∫ u in e..q, g u := by
  have ht : 0 ≤ t := he.trans (heq.trans hq)
  rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le heq,
    setIntegral_indicator measurableSet_Ico]
  apply setIntegral_congr_set
  -- the sets `Ioc 0 t ∩ Ico e q` and `Ioc e q` differ only in the points `e` and `q`
  rw [ae_eq_set]
  constructor
  · refine measure_mono_null (t := {e}) ?_ (measure_singleton e)
    rintro x ⟨hxs, hxt⟩
    have hxe : e ≤ x := hxs.2.1
    have hxle : x ≤ e := by
      by_contra hc
      push_neg at hc
      exact hxt ⟨hc, hxs.2.2.le⟩
    exact Set.mem_singleton_iff.mpr (le_antisymm hxle hxe)
  · refine measure_mono_null (t := {q}) ?_ (measure_singleton q)
    rintro x ⟨hxt, hxs⟩
    have hxq : x ≤ q := hxt.2
    have hxeq : x = q := by
      by_contra hc
      have hlt : x < q := lt_of_le_of_ne hxq hc
      exact hxs ⟨⟨by linarith [hxt.1], by linarith [hq]⟩, ⟨hxt.1.le, hlt⟩⟩
    exact Set.mem_singleton_iff.mpr hxeq

end ChaosF.Proofs
