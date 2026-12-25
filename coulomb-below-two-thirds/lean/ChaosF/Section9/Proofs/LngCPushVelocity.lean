module

public import ChaosF.Section9.Proofs.LngBMotion
public import ChaosF.Section9.Proofs.LongParams

/-! # Transporting the reference velocity condition to launch time -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block ref sc)
open S9 Set

private lemma lngC_push_bar_velocity {N : ℕ} {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ}
    (D : Block N) (hD : Physical D T pad f) (hf : ChaosData T pad Cf cf f)
    (hend : D.t₀ + D.tf ≤ T) {u : ℝ} (hu : u ∈ Icc 0 D.tf) (j : Fin N) :
    ‖(D.bar u j).2 - (D.γ 0 j).2‖ ≤ Cf * u := by
  have hpad := hf.pad_pos
  have h₀ : D.t₀ ∈ paddedWindow T pad := ⟨by linarith [hD.start.1], by linarith [hD.start.2]⟩
  have ht (v : ℝ) (hv : v ∈ Icc 0 u) : D.t₀ + v ∈ paddedWindow T pad :=
    ⟨by linarith [hD.start.1, hv.1], by linarith [hv.2, hu.2]⟩
  have hzero : D.bar 0 j = D.γ 0 j := by
    unfold Block.bar ref
    rw [add_zero]
    exact hD.flow.self D.t₀ h₀ _
  have hder : ∀ v ∈ Icc 0 u, HasDerivWithinAt (fun v => (D.bar v j).2)
      (ChaosF.E f (D.t₀ + v) (D.bar v j).1) (Icc 0 u) v := by
    intro v hv
    have h := hD.flow.deriv D.t₀ h₀ (D.t₀ + v) (ht v hv) (D.γ 0 j)
    have hshift : HasDerivAt (fun w : ℝ => D.t₀ + w) 1 v := by
      simpa using (hasDerivAt_id v).const_add D.t₀
    have hv' : HasDerivAt (fun w => D.bar w j)
        ((D.bar v j).2, ChaosF.E f (D.t₀ + v) (D.bar v j).1) v := by
      simpa [Function.comp_def, Block.bar, ref] using h.scomp v hshift
    exact ((ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt v hv').hasDerivWithinAt
  have hbound : ∀ v ∈ Icc 0 u, ‖ChaosF.E f (D.t₀ + v) (D.bar v j).1‖ ≤ Cf :=
    fun v hv => rg_E_bound hf (ht v hv) _
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hder hbound (convex_Icc 0 u)
    (show (0 : ℝ) ∈ Icc 0 u from ⟨le_rfl, hu.1⟩) (show u ∈ Icc 0 u from ⟨hu.1, le_rfl⟩)
  rwa [hzero, sub_zero, Real.norm_of_nonneg hu.1] at h

theorem lngC_push_velocity (Cf : ℝ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N → ∀ (P : Pm), 0 < P.κ →
      ∀ (T pad cf : ℝ) (f : ℝ → Phase → ℝ) (D : Block N),
        Ready P D T pad Cf cf f → D.t₀ + D.tf ≤ T →
        ∀ x ∈ Icc xe xD, ∀ u ∈ Icc 0 D.tf, ∀ i j,
          ‖(D.bar u i).2 - (D.bar u j).2‖ ≤ P.Lv N * sc (xVp x) N →
          ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ ≤ P.Lv N * sc (xVs x) N := by
  obtain ⟨N₀, hN₀⟩ := lp_absorb (4 * |Cf| + 1) (1 / 200) (by norm_num)
  refine ⟨N₀, ?_⟩
  intro N hN' hN P hk T pad cf f D hR hend x hx u hu i j hij
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hn := zero_lt_one.trans_le hN₁
  have hLv : 1 ≤ P.Lv N := Real.one_le_rpow hN₁ (div_nonneg hk.le (by norm_num))
  have hL₀ := zero_le_one.trans hLv
  have hCf := hR.data.C_pos.le
  have hxi := level_exponents_proof x hx
  have hTv : xT ≤ xVp x := by
    have hxd : xT ≤ xVd + 1 / 1000 := by norm_num [xT, xVd, eta]
    exact hxd.trans hxi.1.le
  have hsc : sc xT N ≤ sc (xVp x) N := Real.rpow_le_rpow_of_exponent_le hN₁ hTv
  have hVp : 0 ≤ sc (xVp x) N := Real.rpow_nonneg hn.le _
  have hi := lngC_push_bar_velocity D hR.physical hR.data hend hu i
  have hj := lngC_push_bar_velocity D hR.physical hR.data hend hu j
  have htime : Cf * u ≤ Cf * (2 * sc (xVp x) N) :=
    mul_le_mul_of_nonneg_left (hu.2.trans (hR.physical.range.2.trans
      (mul_le_mul_of_nonneg_left hsc (by norm_num)))) hCf
  calc
    _ ≤ ‖(D.γ 0 i).2 - (D.bar u i).2‖ + (‖(D.bar u i).2 - (D.bar u j).2‖ +
        ‖(D.bar u j).2 - (D.γ 0 j).2‖) :=
      (norm_sub_le_norm_sub_add_norm_sub _ ((D.bar u i).2) _).trans
        (add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub _ ((D.bar u j).2) _))
    _ ≤ Cf * (2 * sc (xVp x) N) + (P.Lv N * sc (xVp x) N + Cf * (2 * sc (xVp x) N)) := by
      rw [norm_sub_rev (D.γ 0 i).2]
      exact add_le_add (hi.trans htime) (add_le_add hij (hj.trans htime))
    _ ≤ (4 * |Cf| + 1) * (P.Lv N * sc (xVp x) N) := by
      rw [abs_of_nonneg hCf]
      nlinarith only [mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hVp hLv)
        (show 0 ≤ 4 * Cf by positivity)]
    _ ≤ (N : ℝ) ^ (1 / 200 : ℝ) * (P.Lv N * sc (xVp x) N) :=
      mul_le_mul_of_nonneg_right (hN₀ N hN') (mul_nonneg hL₀ hVp)
    _ = P.Lv N * sc (xVp x + 1 / 200) N := by
      unfold sc
      rw [Real.rpow_add hn]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN₁ hxi.2.1.le) hL₀

end ChaosF.Proofs
