module
public import RieszChaos.ProofsB.Cut.MixJetWeightedRows
public import RieszChaos.ProofsB.Cut.MixJetCanonical
public import RieszChaos.ProofsB.Cut.OuterMixTarget

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory
open scoped ENNReal

set_option maxHeartbeats 650000 in
/-- A loss in the score and a loss in the time integration of the
singular row are both absorbed in the subcritical radial exponent. -/
theorem cut_outer_mix_grad_rows (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) (ha : D.α ≤ maxSubcriticalAlpha)
    {C : ℝ} (hC : 0 ≤ C) :
    ∃ H > 0, H ≤ 1 ∧ ∃ A ≥ 0, ∀ N ≥ 1, ∀ r h s : ℝ, 0 < r → r ≤ h → h ≤ H →
      s ∈ Icc 0 D.T → ∀ x : Phase, ∀ g : Phase → ℝ,
      (∀ y, g y ≤ ∫ u in (0:ℝ)..h,
        varSupGradBound D.α (C*r^(-(1/10000:ℝ))) r D.flow.Φ s x y u) →
      (∫⁻ y, ENNReal.ofReal (g y) ∂vlasovMeasure (D.F N) s) ≤
        ENNReal.ofReal (A*h^2*r^cut_outer_mix_d) ∧
      ∀ ζ : Pos, (∫⁻ y, ENNReal.ofReal (g y * ‖rieszKernel D.α (position y - ζ)‖)
        ∂vlasovMeasure (D.F N) s) ≤ ENNReal.ofReal (A*r^cut_outer_mix_d) := by
  have hpush := cut_mix_canonical_measure_preserving D hm
  unfold maxSubcriticalAlpha at ha
  obtain ⟨L,hL,hL1⟩ := cut_mix_grad_mass D hm hpush
  obtain ⟨W,hW,B,hB,hW1⟩ := cut_mix_grad_weighted D hm (by linarith)
    (by norm_num : (0:ℝ) < 1/10000) (by norm_num) hpush
  refine ⟨min W 1,lt_min hW one_pos,min_le_right _ _,L*C+C*B,by positivity,?_⟩
  intro N hn r h s hr hrh hh hs x g hg
  have h1 := hh.trans (min_le_right _ _)
  have hc : 0 ≤ C*r^(-(1/10000:ℝ)) := by positivity
  have he : r^(-(1/10000:ℝ))*r^(729/10000:ℝ) = r^cut_outer_mix_d := by
    rw [← Real.rpow_add hr]
    norm_num [cut_outer_mix_d]
  constructor
  · refine (lintegral_mono (fun y => ENNReal.ofReal_le_ofReal (hg y))).trans ?_
    refine (hL1 N hn _ (729/10000) r h s hc (by linarith) hr hrh h1 hs x).trans ?_
    apply ENNReal.ofReal_le_ofReal
    rw [← he]
    exact le_trans (le_of_eq (by ring :
      L*(C*r^(-(1/10000:ℝ)))*h^2*r^(729/10000:ℝ) =
        L*C*h^2*(r^(-(1/10000:ℝ))*r^(729/10000:ℝ)))) (by gcongr; exact le_add_of_nonneg_right (by positivity))
  · intro ζ
    refine (lintegral_mono (fun y => ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (hg y) (norm_nonneg _)))).trans ?_
    refine (hW1 N hn _ (73/1000) r h s hc (by norm_num) (by linarith) hr hrh
      (hh.trans (min_le_left _ _)) hs x ζ).trans ?_
    apply ENNReal.ofReal_le_ofReal
    rw [show (73/1000:ℝ)-1/10000 = 729/10000 by norm_num,← he]
    calc
      _ = C*B*(r^(-(1/10000:ℝ))*r^(729/10000:ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)

end RieszChaos.ProofsB
