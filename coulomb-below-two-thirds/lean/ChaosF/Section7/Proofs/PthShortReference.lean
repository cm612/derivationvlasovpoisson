module

public import ChaosF.Section7.Proofs.ArrStepCover
public import ChaosF.Section4.Proofs.MissPath

/-! # A cover of a reference trajectory during a short step -/

@[expose] public section

namespace ChaosF.Proofs

open Set

theorem pth_short_reference {N : ℕ} (I : Step N) (E : Env) (Z : ℝ → Config N)
    {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) (ht : I.InTime E.T)
    (hh : 0 < I.h) (hh₁ : I.h ≤ 1) (b : Bool) (k : Fin N) :
    ∃ C : Finset Pos, (C.card : ℝ) ≤ 1 + ‖(Z (I.from' b) k).2‖ + |Cf| ∧
      ∀ t ∈ Icc I.a I.b, ∃ c ∈ C, ‖(I.ref E Z b t k).1 - c‖ ≤ I.h := by
  let s := I.from' b
  let z := Z s k
  let X := fun t => (E.φ t s z).1
  let M := ‖z.2‖ + |Cf|
  let f := fun t => (t - I.a) * M
  have hM : 0 ≤ M := add_nonneg (norm_nonneg _) (abs_nonneg _)
  have hs := miss_from_mem ht b
  have hwin := miss_padded hE ht
  have hv (t : ℝ) (hmem : t ∈ Icc I.a I.b) : ‖(E.φ t s z).2‖ ≤ M := by
    have hs' : s ∈ Icc I.a (I.a + (I.b - I.a)) := by simpa using hs
    have ht' : t ∈ Icc I.a (I.a + (I.b - I.a)) := by simpa using hmem
    have hw' : Icc I.a (I.a + (I.b - I.a)) ⊆ paddedWindow E.T pad := by simpa using hwin
    have hvel := coarse_abs_velocity_drift hE.data hE.flow hs' hw' z t ht'
    have hsum : Cf * (I.b - I.a) ≤ |Cf| :=
      (mul_le_of_le_one_right hE.data.C_pos.le (ht.length.trans hh₁)).trans (le_abs_self _)
    have hnorm := norm_add_le ((E.φ t s z).2 - z.2) z.2
    rw [sub_add_cancel] at hnorm
    exact hnorm.trans ((add_le_add (hvel.trans hsum) le_rfl).trans_eq (add_comm _ _))
  have hd (v : ℝ) (hmem : v ∈ Icc I.a I.b) :
      HasDerivWithinAt X ((E.φ v s z).2) (Icc I.a I.b) v :=
    ((ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt v
      (hE.flow.deriv s (hwin hs) v (hwin hmem) z)).hasDerivWithinAt
  have hf : ContinuousOn f (Icc I.a I.b) := (continuousOn_id.sub continuousOn_const).mul continuousOn_const
  obtain ⟨C, hC, hcover⟩ := arr_step_cover X I.a I.b I.h ht.order hh f hf (by
    intro u hu v hv' huv
    have h := (convex_Icc I.a I.b).norm_image_sub_le_of_norm_hasDerivWithin_le hd hv hu hv'
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr huv)] at h
    exact h.trans_eq (by dsimp only [f]; ring))
  have hb : (f I.b - f I.a) / I.h ≤ M := by
    apply (div_le_iff₀ hh).mpr
    calc
      _ = (I.b - I.a) * M := by dsimp only [f]; ring
      _ ≤ I.h * M := mul_le_mul_of_nonneg_right ht.length hM
      _ = _ := mul_comm _ _
  exact ⟨C, hC.trans (by dsimp only [M, z, s] at hb ⊢; linarith), hcover⟩

end ChaosF.Proofs
