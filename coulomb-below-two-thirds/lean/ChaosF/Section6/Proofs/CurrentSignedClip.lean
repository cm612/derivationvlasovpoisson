module
public import ChaosF.Section6.Proofs.CurrentSignedPairMeasurable

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory ChaosF.S6 ChaosF.S7
open scoped ENNReal

noncomputable def currentClippedPairValue {N : ℕ} (F : Pred) (L : Restart N) (χ : ℝ→ℝ)
    (Zh : Config N) (i j : Fin N) (xy : Pos×Pos) : ℝ :=
  currentPairValue F L χ Zh i j (clip xy.1,clip xy.2)

theorem current_clip_norm (x : Pos) : ‖clip x‖≤1 := by
  unfold clip
  split_ifs
  · assumption
  · simp

theorem current_clip_meas : Measurable (clip : Pos→Pos) := by
  unfold clip
  exact Measurable.ite (measurableSet_le continuous_norm.measurable measurable_const)
    measurable_id measurable_const

theorem current_clipped_pair_value_eq {N : ℕ} (F : Pred) (L : Restart N) (χ : ℝ→ℝ)
    (Zh : Config N) (i j : Fin N) (xy : Pos×Pos) (hx : ‖xy.1‖≤1) (hy : ‖xy.2‖≤1) :
    currentClippedPairValue F L χ Zh i j xy=currentPairValue F L χ Zh i j xy := by
  unfold currentClippedPairValue clip
  rw [if_pos hx,if_pos hy]

theorem current_clipped_pair_value_measurable {N : ℕ} (F : Pred) (L : Restart N)
    (χ : ℝ→ℝ) (hχ : RadialCutoff χ) (Zh : Config N) (i j : Fin N)
    (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf Λ : ℝ) (hF : F.Setup L.I.a P Bs T pad Cf cf N)
    (hL : L.Ok F Λ) (hP : P.Ok) : Measurable (currentClippedPairValue F L χ Zh i j) :=
  (current_pair_value_measurable F L χ hχ Zh i j P Bs T pad Cf cf Λ hF hL hP).comp
    ((current_clip_meas.comp measurable_fst).prodMk (current_clip_meas.comp measurable_snd))

end ChaosF.Proofs
