module

public import RieszChaos.ProofsB.Cut.RepSymPath
public import RieszChaos.ProofsB.SignCore.SgeSymbolTarget

@[expose] public section

open Set Filter
open scoped ContDiff

namespace RieszChaos.ProofsB

/-- A restricted polynomial jet estimate gives the estimate on the tested endpoints. -/
theorem sge_symbol_local (D : CutTrial) (J : ℕ) {κ : ℝ} (hκ : 0 < κ)
    (hsm : ∀ N : ℕ, 1 ≤ N → ∀ t ∈ profileTimeInterval D.T, ContDiff ℝ ∞ (D.a N t))
    {K : ℕ} {C : ℝ} (hC : 0 ≤ C) (hcase : K = 0 ∨ BaseProfile D.α D.T D.g)
    (hjet : ∀ N : ℕ, 1 ≤ N → ∀ t ∈ profileTimeInterval D.T, ∀ z, ∀ j ≤ J,
      ‖iteratedFDeriv ℝ j (D.a N t) z‖ ≤ C * (N : ℝ)^(κ/2) * japaneseBracket z ^ K) :
    SgeSymbolTarget D J κ := by
  refine ⟨hsm, ?_⟩
  rcases hcase with rfl | hbase
  · refine ⟨1,zero_lt_one,C,hC,?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    intro d hd s hs n hn i j k Z hij hk hZ u hu m hm
    refine (hjet N hN _ (flowClamp_mem D.hT _) _ m hm).trans ?_
    rw [pow_zero,mul_one]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by linarith)) hC
  · obtain ⟨B,hB,hpath⟩ := cut_repeat_sym_good_phase (flow := D.flow) D.hα hbase D.hχ D.hrow D.hd
    let δ := (κ/2) / ((K : ℝ)+1)
    have hδ : 0 < δ := by unfold δ; positivity
    refine ⟨δ,hδ,C*(1+B)^K,by positivity,?_⟩
    filter_upwards [hpath,eventually_ge_atTop (1 : ℕ)] with N hpath hN
    intro d hd s hs n hn i j k Z hij hk hZ u hu m hm
    let w := predictedPath D.α D.χ D.row D.flow.Φ n s N i j k u Z
    have h0 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hP : phaseNorm w ≤ B * japaneseBracket (Z k) := hpath s hs n hn i j k Z hij hk hZ.1 u hu
    have hM : japaneseBracket (Z k) ≤ (N : ℝ)^δ :=
      (hZ.2 k).le.trans (Real.rpow_le_rpow_of_exponent_le h0 hd)
    have hw₀ : 0 ≤ phaseNorm w := Real.sqrt_nonneg _
    have hwb : japaneseBracket w ≤ 1 + phaseNorm w := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by linarith, ?_⟩
      nlinarith [phaseNorm_sq w]
    have hw : japaneseBracket w ≤ (1+B)*(N : ℝ)^δ := by
      have hp := Real.one_le_rpow h0 hδ.le
      have hp' := hP.trans (mul_le_mul_of_nonneg_left hM hB)
      calc
        japaneseBracket w ≤ 1 + B*(N : ℝ)^δ := hwb.trans (add_le_add le_rfl hp')
        _ ≤ (N : ℝ)^δ + B*(N : ℝ)^δ := add_le_add hp le_rfl
        _ = _ := by ring
    have hK : ((N : ℝ)^δ)^K ≤ (N : ℝ)^(κ/2) := by
      rw [← Real.rpow_mul_natCast (Nat.cast_nonneg N)]
      apply Real.rpow_le_rpow_of_exponent_le h0
      have hδK : δ * ((K : ℝ)+1) = κ/2 := div_mul_cancel₀ _ (by positivity)
      nlinarith
    have hNpos : 0 < (N : ℝ) := by linarith
    refine (hjet N hN _ (flowClamp_mem D.hT _) w m hm).trans ?_
    calc
      C * (N : ℝ)^(κ/2) * japaneseBracket w ^ K
          ≤ C * (N : ℝ)^(κ/2) * (((1+B)*(N : ℝ)^δ)^K) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) hw _) (by positivity)
      _ = (C*(1+B)^K) * ((N : ℝ)^(κ/2) * ((N : ℝ)^δ)^K) := by rw [mul_pow]; ring
      _ ≤ (C*(1+B)^K) * ((N : ℝ)^(κ/2) * (N : ℝ)^(κ/2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hK (by positivity)) (by positivity)
      _ = _ := by rw [← Real.rpow_add hNpos]; congr 2 <;> ring

#print axioms sge_symbol_local

end RieszChaos.ProofsB
