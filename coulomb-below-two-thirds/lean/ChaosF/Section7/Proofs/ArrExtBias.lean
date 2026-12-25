module

public import ChaosF.Section7.Proofs.ArrExtDefs
public import ChaosF.Section2.Proofs.ImpBias
public import ChaosF.Section2.Proofs.ImpRows
public import ChaosF.Section4.Proofs.MissPath

/-! # Bias of the exterior field when three labels are omitted -/

@[expose] public section
namespace ChaosF.Proofs

open Set MeasureTheory

private theorem arr_ext_bias_three (m d K L : ℝ) (hm : 3 ≤ m) (hd : m⁻¹ ≤ d)
    (hK : 0 ≤ K) (hL : 0 ≤ L) (p v : Pos) (hv : ‖v‖ ≤ L)
    (hp : ‖p - (m-1)⁻¹ • v‖ ≤ K*m⁻¹*(d+m⁻¹)) :
    ‖(m-3) • p - v‖ ≤ (2*K+3*L)*d := by
  have hmp : 0 < m := by linarith
  have hm1 : 0 < m-1 := by linarith
  have hm3 : 0 ≤ m-3 := by linarith
  have hq : 0 ≤ m⁻¹ := inv_nonneg.mpr hmp.le
  have hmul : (m-3)*m⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hmp]
    linarith
  have hdiv : 2/(m-1) ≤ 3*d := by
    calc
      _ ≤ 3/m := (div_le_div_iff₀ hm1 hmp).mpr (by linarith)
      _ = 3*m⁻¹ := by rw [div_eq_mul_inv]
      _ ≤ _ := mul_le_mul_of_nonneg_left hd (by norm_num)
  have he : (m-3)*(m-1)⁻¹ + 2/(m-1) = 1 := by field_simp; ring
  have heq : (m-3) • p - v =
      (m-3) • (p-(m-1)⁻¹ • v) - (2/(m-1)) • v := by
    rw [smul_sub, smul_smul, sub_sub, ← add_smul, he, one_smul]
  rw [heq]
  calc
    _ ≤ ‖(m-3) • (p-(m-1)⁻¹ • v)‖ + ‖(2/(m-1)) • v‖ := norm_sub_le _ _
    _ = (m-3)*‖p-(m-1)⁻¹ • v‖ + (2/(m-1))*‖v‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hm3, Real.norm_of_nonneg (by positivity)]
    _ ≤ (m-3)*(K*m⁻¹*(d+m⁻¹)) + (2/(m-1))*L :=
      add_le_add (mul_le_mul_of_nonneg_left hp hm3) (mul_le_mul_of_nonneg_left hv (by positivity))
    _ = K*((m-3)*m⁻¹)*(d+m⁻¹) + L*(2/(m-1)) := by ring
    _ ≤ K*1*(2*d) + L*(3*d) := by
      have hd₀ : 0 ≤ d := hq.trans hd
      gcongr
      linarith
    _ = _ := by ring

theorem arr_ext_bias (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (pad Cf cf : ℝ) :
    ∃ C : ℝ, 0<C ∧ ∀ {N : ℕ}, 3 ≤ N → ∀ (E : Env) (I : Step N),
      E.Good pad Cf cf → I.InTime E.T → E.ε N ≤ dPlus I.h N / 16 →
      charge N ≤ dPlus I.h N →
      ∀ (b : Bool) (x : Phase) (u : ℝ), u ∈ Icc I.a I.b →
      ‖((N:ℝ)-3) • (∫ z, arr_ext_g E I b χ x u z ∂RepulsiveChaos.markLaw E.f (I.from' b)) -
        ChaosF.E E.f u (E.φ u (I.from' b) x).1‖ ≤ C*dPlus I.h N := by
  let K := 3*RepulsiveChaos.ballVol*RepulsiveChaos.rhoBound Cf cf+2*Cf
  let C := 2*max 0 K + 3*max 0 Cf + 1
  have h₁ : 0 ≤ max 0 K := le_max_left _ _
  have h₂ : 0 ≤ max 0 Cf := le_max_left _ _
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro N hn E I hE ht hεd hqd b x u hu
  let d := dPlus I.h N
  have hN : (3:ℝ) ≤ N := by exact_mod_cast hn
  have hNp : 0 < (N:ℝ) := by linarith
  have hd : 0 < d := (inv_pos.mpr hNp).trans_le hqd
  have hε : 0 < E.ε N := Real.rpow_pos_of_pos hNp _
  have hpad := miss_padded hE ht
  have hb := hpad (miss_from_mem ht b)
  have hu' := hpad hu
  have hCf := hE.data.C_pos.le
  have hball : 0 ≤ RepulsiveChaos.ballVol := measureReal_nonneg
  have hK : 0 ≤ K := add_nonneg
    (mul_nonneg (by positivity) (RepulsiveChaos.rhoBound_nonneg hCf)) (by positivity)
  have hbias := ib_pointwise hχ hE.cut hE.data hE.flow hb hu' hε hεd hd N (by omega) x
  have hv := ro_E_bound hE.data hu' (E.φ u (I.from' b) x).1
  refine (arr_ext_bias_three (N:ℝ) d K Cf hN hqd hK hCf _ _ hv hbias).trans ?_
  dsimp only [C]
  rw [max_eq_right hK, max_eq_right hCf]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hd.le

end ChaosF.Proofs
