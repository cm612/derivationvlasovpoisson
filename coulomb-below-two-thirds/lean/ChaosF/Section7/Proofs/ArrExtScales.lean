module

public import ChaosF.Section7.Proofs.ArrRepeatSetup
public import ChaosF.Section7.Proofs.StgBdyD

/-! # Cutoff and impulse scales of a restart step -/

@[expose] public section
namespace ChaosF.Proofs

open S6 S7

private theorem arr_ext_cutoff_scales {N : ℕ} (hn : 2 ≤ N) {h : ℝ}
    (hqh : charge N ≤ h) (hh : h ≤ sch1 N) :
    h ≤ 1 ∧ charge N ≤ dPlus h N ∧ dPlus h N ≤ 1 ∧ scTau N^3*h ≤ dPlus h N := by
  have hN₁ : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hNp := zero_lt_one.trans_le hN₁
  have hq : 0 < charge N := inv_pos.mpr hNp
  have hpos := hq.trans_le hqh
  have hh₁ : h ≤ 1 := hh.trans
    (Real.rpow_le_one_of_one_le_of_nonpos hN₁ (by norm_num [eta]))
  have hbase : (1:ℝ) ≤ N*h := by
    have hmul := mul_le_mul_of_nonneg_left hqh hNp.le
    unfold charge at hmul
    rwa [mul_inv_cancel₀ hNp.ne'] at hmul
  have hmid : (N:ℝ)^(-(1/2:ℝ)) ≤ dPlus h N :=
    Real.rpow_le_rpow_of_nonpos (by positivity)
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hh₁ hNp.le) (by norm_num)
  refine ⟨hh₁, ?_, Real.rpow_le_one_of_one_le_of_nonpos hbase (by norm_num), ?_⟩
  · change (N:ℝ)⁻¹ ≤ _
    rw [← Real.rpow_neg_one]
    exact (Real.rpow_le_rpow_of_exponent_le hN₁ (by norm_num)).trans hmid
  · calc
      _ ≤ scTau N^3*sch1 N := mul_le_mul_of_nonneg_left hh
        (pow_nonneg (Real.rpow_nonneg hNp.le _) _)
      _ ≤ _ := by
        refine le_trans ?_ hmid
        unfold scTau sch1 powScale
        rw [← Real.rpow_mul_natCast hNp.le, ← Real.rpow_add hNp]
        exact Real.rpow_le_rpow_of_exponent_le hN₁ (by norm_num [eta])

private theorem arr_ext_cutoff_identities {N : ℕ} (hn : 0 < N) (L : Restart N)
    (hh : 0 < L.I.h) :
    L.I.h*dPlus L.I.h N = L.sq ∧ charge N = L.sq*dPlus L.I.h N := by
  have hN : (0:ℝ) < N := Nat.cast_pos.mpr hn
  have hq : 0 < charge N := inv_pos.mpr hN
  have hb : 0 < (N:ℝ)*L.I.h := by positivity
  have hd : 0 < dPlus L.I.h N := Real.rpow_pos_of_pos hb _
  have hd₂ : dPlus L.I.h N ^ 2 = ((N:ℝ)*L.I.h)⁻¹ := by
    unfold dPlus
    rw [← Real.rpow_mul_natCast hb.le]
    norm_num [Real.rpow_neg_one]
  have hmul : L.I.h*(dPlus L.I.h N)^2 = charge N := by
    rw [hd₂]
    unfold charge
    field_simp
  have hs : L.I.h*dPlus L.I.h N = L.sq := by
    apply (sq_eq_sq₀ (mul_nonneg hh.le hd.le) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (mul_nonneg hq.le hh.le), mul_pow, ← hmul]
    ring
  refine ⟨hs, ?_⟩
  rw [← hs, ← hmul, mul_assoc, pow_two]

theorem arr_ext_scales {F : Pred} {N : ℕ} (L : Restart N) (hn : 2 ≤ N)
    (ho : ∃ A, L.Ok F A) :
    charge N ≤ L.I.h ∧ L.I.h ≤ sch1 N ∧ L.I.h ≤ 1 ∧ charge N ≤ dPlus L.I.h N ∧
      dPlus L.I.h N ≤ 1 ∧ scTau N^3 * L.I.h ≤ dPlus L.I.h N ∧
      L.I.h*dPlus L.I.h N = L.sq ∧ charge N = L.sq*dPlus L.I.h N := by
  obtain ⟨A,hA⟩ := ho
  have hN₁ : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hqh : charge N ≤ L.I.h := by
    change (N:ℝ)⁻¹ ≤ _
    rw [← Real.rpow_neg_one]
    rcases hA.level with he | he <;> rw [he.1] <;>
      exact Real.rpow_le_rpow_of_exponent_le hN₁ (by norm_num [eta])
  have hh := stg_h_le L A hA (by omega)
  obtain ⟨hh₁,hqd,hd,hτ⟩ := arr_ext_cutoff_scales hn hqh hh
  obtain ⟨hs,hq⟩ := arr_ext_cutoff_identities (by omega) L (arr_rep_time hn hA).1
  exact ⟨hqh,hh,hh₁,hqd,hd,hτ,hs,hq⟩

end ChaosF.Proofs
