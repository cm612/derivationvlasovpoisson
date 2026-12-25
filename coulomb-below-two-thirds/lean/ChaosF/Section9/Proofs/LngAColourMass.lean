module

public import ChaosF.Section9.Proofs.LngAVisitMass
public import ChaosF.Section9.Proofs.TubeGrid

/-! # The mass constant for the longer uniform tube grid -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set S3 S9
open scoped ENNReal

theorem lngA_colour_mass (T pad Cf cf : ℝ) :
    ∃ Cv : ℝ, 0 < Cv ∧ ∀ f : ℝ → Phase → ℝ, ChaosData T pad Cf cf f →
      ∀ φ, ReferenceFlow T pad f φ → ∀ t₀ ∈ Icc 0 T, ∀ H : ℝ, 4*H ≤ pad/2 →
        H ≤ 1/21 → ∀ τ, TubeGridOk φ t₀ H τ →
        (RepulsiveChaos.markLaw f t₀ {z | ∃ u, τ.Hit φ t₀ 17 u z}).toReal ≤ Cv * τ.mean := by
  by_cases hc : 0 < Cf ∧ 0 < cf
  case neg => exact ⟨1,one_pos,fun _ hf => (hc ⟨hf.C_pos,hf.c_pos⟩).elim⟩
  obtain ⟨M,hM0,hM⟩ := vp_vel_lint cf hc.2
  obtain ⟨hC,hbound⟩ := lngA_visit_constant hc.1.le hM0
  refine ⟨lngA_visit_coeff Cf M * 16^4,by positivity,?_⟩
  intro f hf φ hφ t₀ ht H hH4 hH1 τ hτ
  have hm := vp_one_visit_test T pad Cf cf f hf φ hφ t₀ ht hf.pad_pos hf.T_pos H hH4 hH1
    17 (by norm_num) M hM0 hM τ (Or.inl hτ.path) hτ.Bpos hτ.Upos hτ.slab.1 hτ.slab.2 hτ.mesh
  have hp := vp_mean_nonneg τ ((div_pos hτ.Bpos hτ.Upos).le.trans hτ.mesh) hτ.Upos.le
  have h := hbound 16 (by norm_num)
  norm_num at h
  have hle : vp_C1 17 Cf M ≤ lngA_visit_coeff Cf M * 16^4 := by norm_num; exact h
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (hm.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hle hp)))
  rw [ENNReal.toReal_ofReal (by positivity)] at hreal
  exact hreal

end ChaosF.Proofs
