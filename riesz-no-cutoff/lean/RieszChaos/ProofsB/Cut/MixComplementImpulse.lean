module

public import RieszChaos.ProofsB.Cut.MixJetImpulseRows
public import RieszChaos.ProofsB.Cut.MixJetImpulseCentring

@[expose] public section
namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.N2 Set MeasureTheory
open scoped ENNReal

theorem cut_mix_complement_tri_weight {L : ℝ} (hL : 0 < L) :
    (∀ u ∈ Icc 0 L, |1-u/L| ≤ 1) := by
  intro u hu
  rw [abs_le]
  exact ⟨by have := (div_le_one hL).mpr hu.2; linarith,
    by have := div_nonneg hu.1 hL.le; linarith⟩

set_option maxHeartbeats 700000 in
theorem cut_mix_complement_impulse_rows (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) (hα2 : D.α ≤ 2) :
    ∃ C ≥ 0, ∃ H, 0 < H ∧ H ≤ 1 ∧
    ∀ N ≥ 1, ∀ s ∈ Icc 0 D.T, ∀ L : ℝ, 0 < L → L ≤ H →
    ∀ c B ν d : ℝ, 0 < c → c ≤ B → 4*B ≤ 1 → 0 < ν → 0 ≤ d → d < 1/2 → d ≤ 2-D.α →
      let A := n2A D.α (D.F N) D.χ B c ν L s D.flow.Φ
      let μ := vlasovMeasure (D.F N) s
      let R := C*Real.sqrt L*(shellJ B c:ℝ)*B^d
      Measurable (Function.uncurry A) ∧ (∀ i k, ‖A i k‖ ≤ 2*L*c^(-D.α)) ∧
        (∀ i, ∫ k,A i k ∂μ = 0) ∧
        ∀ i : Phase, Integrable (fun k => ‖A i k‖^2) μ ∧
          Integrable (fun k => ‖A k i‖^2) μ ∧
          (∫ k,‖A i k‖^2 ∂μ) ≤ R^2 ∧ (∫ k,‖A k i‖^2 ∂μ) ≤ R^2 := by
  obtain ⟨C,hC,H,hH,hH₁,HC⟩ := cut_mix_impulse_norm_rows D hm hα2
  refine ⟨Real.sqrt C,Real.sqrt_nonneg _,H,hH,hH₁,?_⟩
  intro N hN s hs L hL hLH c B ν d hc hcB hB4 hν hd hdh hdα A μ R
  let _ : IsProbabilityMeasure μ := D.prob N hN s (profileTimeInterval_subset hs)
  let w (u : ℝ) := 1-u/L
  have hw : Measurable w := measurable_const.sub (measurable_id.div_const L)
  have hwt := cut_mix_complement_tri_weight hL
  have hL1 := hLH.trans hH₁
  have hAm : Measurable (Function.uncurry A) :=
    cut_mix_impulse_measurable D (N := N) hs hL.le hL1 hc hcB hν hw
  have hAb (i k : Phase) : ‖A i k‖ ≤ 2*L*c^(-D.α) := by
    unfold A n2A
    have H' := intervalIntegral.norm_integral_le_of_norm_le_const (C := 2*c^(-D.α))
      (f := fun u => w u • centredKernel D.α (D.F N) D.χ B c ν D.flow.Φ (s+u) s i k)
      (a := 0) (b := L) (fun u hu => by
        rw [uIoc_of_le hL.le] at hu
        rw [norm_smul,Real.norm_eq_abs]
        refine (mul_le_of_le_one_left (norm_nonneg _) (hwt u ⟨hu.1.le,hu.2⟩)).trans ?_
        have hk := norm_rawKernel_le_cpow D.hα.pos D.hχ (hc.trans_le hcB) hc hν hcB D.flow.Φ (s+u) s i
        have hmean : ‖centring D.α (D.F N) D.χ B c ν D.flow.Φ (s+u) s i‖ ≤ c^(-D.α) :=
          (norm_integral_le_integral_norm _).trans (by
            simpa using integral_mono_of_nonneg (μ := μ) (ae_of_all _ (fun _ => norm_nonneg _))
              (integrable_const _) (ae_of_all _ hk))
        exact (norm_sub_le _ _).trans ((add_le_add (hk k) hmean).trans_eq (by ring)))
    rw [sub_zero,abs_of_pos hL] at H'
    exact H'.trans_eq (by ring)
  have hAc i := cut_mix_impulse_center_exact D hN hs hL hL1 hc hcB hν w hw hwt i
  have hR2 : R^2 = C*L*(shellJ B c:ℝ)^2*B^(2*d) := by
    have he : (B^d)^2 = B^(2*d) := by
      rw [← Real.rpow_natCast,← Real.rpow_mul (hc.trans_le hcB).le]
      congr 1
      ring
    unfold R
    simp only [mul_pow,Real.sq_sqrt hC,Real.sq_sqrt hL.le,he]
  refine ⟨hAm,hAb,hAc,fun i => ?_⟩
  rw [hR2]
  exact (HC N hN s hs L hL hLH c B ν d hc hcB hB4 hν hd hdh hdα w hw hwt).2 i

end RieszChaos.ProofsB
