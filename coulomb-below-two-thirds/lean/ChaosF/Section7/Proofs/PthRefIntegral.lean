module

public import ChaosF.Section4.Proofs.SquareImpulsePrefix
public import ChaosF.Section7.RestartDefs

/-! # Prefix estimates for a velocity relative to a fixed restart -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set MeasureTheory

theorem pth_ref_integral {N : ℕ} {T : ℝ} (I : Step N) (ht : I.InTime T)
    (hh : 0 < I.h) (b : Bool) (t : ℝ) (ht' : t ∈ Icc I.a I.b)
    (V : Finset (Fin N)) (f : Fin N → ℝ → Pos)
    (hf : ∀ i ∈ V, ContinuousOn (f i) (Icc I.a I.b)) :
    ‖∫ u in (I.from' b)..t, ∑ i ∈ V, charge N • f i u‖ ≤
      ∑ i ∈ V, ∫ u in I.a..I.b, charge N * ‖f i u‖ := by
  have hs : I.from' b ∈ Icc I.a I.b := by cases b <;> simp [Step.from',ht.order]
  have hsub : uIcc (I.from' b) t ⊆ Icc I.a I.b := uIcc_subset_Icc hs ht'
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hc (i) (hi : i ∈ V) : ContinuousOn (fun u => charge N • f i u) (Icc I.a I.b) :=
    (show ContinuousOn (fun _ : ℝ => charge N) (Icc I.a I.b) from continuousOn_const).smul (hf i hi)
  rw [intervalIntegral.integral_finsetSum (fun i hi => ((hc i hi).mono hsub).intervalIntegrable)]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  refine ((norm_snd_le _).trans
    (square_impulse_prefix_norm I ht hh b t ht' _ (hc i hi))).trans_eq ?_
  simp only [norm_smul, Real.norm_of_nonneg hq]

theorem pth_ref_prefix {N : ℕ} {T : ℝ} (I : Step N) (ht : I.InTime T)
    (hh : 0 < I.h) (b : Bool) (t : ℝ) (ht' : t ∈ Icc I.a I.b)
    (V : Finset (Fin N)) (f g : Fin N → ℝ → Pos) (Y : ℝ → Pos)
    (hf : ∀ i ∈ V, ContinuousOn (f i) (Icc I.a I.b))
    (hg : ∀ i ∈ V, ContinuousOn (g i) (Icc I.a I.b))
    (hY : ContinuousOn Y (Icc I.a I.b)) :
    ‖∫ u in (I.from' b)..t, (Y u + ∑ i ∈ V, charge N • f i u) + ∑ i ∈ V, charge N • g i u‖ ≤
      sSup ((fun v => ‖∫ u in (I.from' b)..v, Y u‖) '' Icc I.a I.b) +
      (∑ i ∈ V, ∫ u in I.a..I.b, charge N * ‖f i u‖) +
      ∑ i ∈ V, ∫ u in I.a..I.b, charge N * ‖g i u‖ := by
  have hs : I.from' b ∈ Icc I.a I.b := by cases b <;> simp [Step.from',ht.order]
  have hsub := uIcc_subset_Icc hs ht'
  have hi (w : Fin N → ℝ → Pos) (hw : ∀ i ∈ V, ContinuousOn (w i) (Icc I.a I.b)) :
      IntervalIntegrable (fun u => ∑ i ∈ V, charge N • w i u) volume (I.from' b) t :=
    ((continuousOn_finsetSum _ fun i hi => (show ContinuousOn (fun _ : ℝ => charge N) (Icc I.a I.b) from continuousOn_const).smul (hw i hi)).mono hsub).intervalIntegrable
  have hy : IntervalIntegrable Y volume (I.from' b) t := (hY.mono hsub).intervalIntegrable
  have he : ‖∫ u in (I.from' b)..t, Y u‖ ≤
      sSup ((fun v => ‖∫ u in (I.from' b)..v, Y u‖) '' Icc I.a I.b) := by
    refine le_csSup ⟨∫ u in I.a..I.b, ‖Y u‖, ?_⟩ ⟨t,ht',rfl⟩
    rintro _ ⟨v,hv,rfl⟩
    exact (norm_snd_le (impulseVec I.h (I.from' b) v Y)).trans (square_impulse_prefix_norm I ht hh b v hv Y hY)
  rw [intervalIntegral.integral_add (hy.add (hi f hf)) (hi g hg),
    intervalIntegral.integral_add hy (hi f hf)]
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add he (pth_ref_integral I ht hh b t ht' V f hf)))
    (pth_ref_integral I ht hh b t ht' V g hg))

end ChaosF.Proofs
