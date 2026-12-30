module

public import ChaosF.Section7.Proofs.OutORepeatTw

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7

theorem out_o_mat_det_tw {N : ℕ} (F : Pred) (L : Restart N) (b : Bool) (Z : Config N)
    {P : Prof} {Bs : ℕ → ℝ} {T pad Cf cf Λ : ℝ}
    (h : F.Setup (L.I.from' b) P Bs T pad Cf cf N) (hL : L.Ok F Λ)
    (i k : Fin N) :
    Tw F L b Z (Icc L.I.b L.T') i k ≤ Tw F L b Z (Icc F.α F.θ) i k := by
  let s := L.I.from' b
  let J := Icc F.α F.θ
  let f := fun t => ((scRf N + ‖(F.rel s Z i k t).1‖) ^ 3)⁻¹
  have hR : 0 < scRf N := Real.rpow_pos_of_pos
    (Nat.cast_pos.mpr (show 0 < N by have := h.two; omega)) _
  have hw (t : ℝ) (ht : t ∈ J) : t ∈ paddedWindow F.E.T pad := by
    have hp := h.env.data.pad_pos
    exact ⟨by linarith [h.ok.start, ht.1], by linarith [h.ok.stop, ht.2]⟩
  have hφ (x : Phase) : ContinuousOn (fun t => F.E.φ t s x) J :=
    fun t ht => (h.env.flow.deriv _ (hw s h.mem) t (hw t ht) x).continuousAt.continuousWithinAt
  have hd : ContinuousOn (fun t => ‖(F.rel s Z i k t).1‖) J :=
    ((hφ (Z i)).fst.sub (hφ (Z k)).fst).norm
  have hf : ContinuousOn f J :=
    ((continuousOn_const.add hd).pow 3).inv₀ fun t _ =>
      (pow_pos (hR.trans_le (le_add_of_nonneg_right (norm_nonneg _))) _).ne'
  have hsub : Icc L.I.b L.T' ⊆ J := Icc_subset_Icc (hL.start.trans hL.order) hL.stop
  unfold Tw Pred.Bw
  apply min_le_min_left
  apply mul_le_mul_of_nonneg_left _ (by unfold charge scTau powScale; positivity)
  exact setIntegral_mono_set (hf.integrableOn_compact isCompact_Icc)
    (ae_of_all _ fun t => inv_nonneg.mpr (pow_nonneg (add_nonneg hR.le (norm_nonneg _)) _))
    hsub.eventuallySubset

end ChaosF.Proofs
