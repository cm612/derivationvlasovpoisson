module

public import ChaosF.Section9.LongDefs
public import ChaosF.Section3.Proofs.MeetProb
public import ChaosF.Section3.Proofs.RegBasicRef
public import ChaosF.Section3.Proofs.SparseCells

/-! # Part F, Section 9: speed bound for long-interval reference paths -/

@[expose] public section

namespace ChaosF.Proofs

open S3 S9 Set

lemma lngA_launch_speed {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f)
    {N : ℕ} (hN : 2 ≤ N) (D : Block N) (hφ : ReferenceFlow T pad f D.φ)
    (ht : D.t₀ ∈ Icc 0 T) (hpad : 3 * sc xT N < pad)
    (hc : max 1 Cf * (3 * sc xT N) ≤ 1 / 21)
    (hsp : ∀ i, i ∉ D.O → ‖(D.γ 0 i).2‖ ≤ logScale N ^ 2 ∧ ‖D.γ 0 i‖ ≤ N) :
    ∀ u ∈ Icc 0 (3 * sc xT N), ∀ i, i ∉ D.O → ‖(D.bar u i).2‖ ≤ 2 * logScale N ^ 2 := by
  intro u hu i hi
  have htpad : D.t₀ ∈ paddedWindow T pad :=
    ⟨by linarith [ht.1, hf.pad_pos], by linarith [ht.2, hf.pad_pos]⟩
  have hwin (x : ℝ) (hx : x ∈ Icc 0 u) : D.t₀ + x ∈ paddedWindow T pad :=
    ⟨by linarith [ht.1, hx.1, hf.pad_pos], by linarith [ht.2, hx.2, hu.2]⟩
  have hder (x : ℝ) (hx : x ∈ Icc 0 u) :
      HasDerivWithinAt (fun y => (D.bar y i).2) (E f (D.t₀ + x) (D.bar x i).1) (Icc 0 u) x := by
    have h := sp_ref_deriv T pad f D.φ hφ D.t₀ x htpad (hwin x hx) (D.γ 0 i)
    exact ((ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt x h).hasDerivWithinAt
  have hbound (x : ℝ) (hx : x ∈ Icc 0 u) :
      ‖E f (D.t₀ + x) (D.bar x i).1‖ ≤ Cf := rg_E_bound hf (hwin x hx) _
  have hvel := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hder hbound (convex_Icc 0 u)
    (show (0 : ℝ) ∈ Icc 0 u from ⟨le_rfl, hu.1⟩) (show u ∈ Icc 0 u from ⟨hu.1, le_rfl⟩)
  rw [sub_zero, Real.norm_of_nonneg hu.1] at hvel
  have hinit : D.bar 0 i = D.γ 0 i := by rw [Block.bar, ref, add_zero, hφ.self D.t₀ htpad]
  have hCfu : Cf * u ≤ 1 / 21 :=
    (mul_le_mul (le_max_right 1 Cf) hu.2 hu.1 (by positivity)).trans hc
  have hlog : 1 ≤ logScale N ^ 2 := one_le_pow₀ (st_logScale_one hN)
  have hlaunch := (hsp i hi).1
  calc
    ‖(D.bar u i).2‖ ≤ ‖(D.bar 0 i).2‖ + ‖(D.bar u i).2 - (D.bar 0 i).2‖ := by
      have htri := norm_add_le (D.bar 0 i).2 ((D.bar u i).2 - (D.bar 0 i).2)
      rwa [add_comm, sub_add_cancel] at htri
    _ ≤ _ := by
      rw [hinit] at hvel ⊢
      linarith

end ChaosF.Proofs
