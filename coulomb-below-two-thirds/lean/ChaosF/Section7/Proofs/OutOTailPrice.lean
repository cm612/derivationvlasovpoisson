module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.OutOTailScale
public import ChaosF.Section7.Proofs.OutOTailCombine

/-! # Conditional price of the clipped excess for a single time weight -/

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set S6 S7
open scoped ENNReal

theorem out_o_tail_price (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf a : ℝ)
    (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∃ n : ℕ, ∀ {N : ℕ}, n ≤ N → ∀ (F : Pred) (L : Restart N),
      F.E.Good pad Cf cf → F.E.T = T → L.I.InTime F.E.T → L.Outer →
      ∀ (b : Bool) (J : Finset (Fin N)) (w : ℝ → ℝ), Continuous w →
      (∀ u ∈ Icc L.I.a L.I.b, |w u| ≤ 1) →
      let R := out_o_excess F L b χ w J
      Measurable (Function.uncurry R) ∧ (∀ Z x, 0 ≤ R Z x ∧ R Z x ≤ (N:ℝ)^3/2) ∧
      SampleGood a 1 (productLaw F.E.f (L.I.from' b) N)
        {Z | (∫⁻ x, ENNReal.ofReal (R Z x) ∂RepulsiveChaos.markLaw F.E.f (L.I.from' b)) ≤
            ENNReal.ofReal (C*logScale N^3*L.sq)} := by
  obtain ⟨K,hK,n₁,hD⟩ := out_o_tail_diff_good χ hχ T pad Cf cf (a+1) (by linarith)
  obtain ⟨n₂,hY⟩ := out_o_tail_far_mean χ hχ T pad Cf cf (a+1) (by linarith)
  obtain ⟨n₃,hscale⟩ := out_o_tail_scales 1
  obtain ⟨n₄,hfar⟩ := out_o_far_scale 1 1 one_pos one_pos
  refine ⟨1+K,by positivity,n₁+n₂+n₃+n₄,?_⟩
  intro N hn F L h hT ht ho b J w hw hwb R
  obtain ⟨hn₃,hh,hh₁,hq,hr₁,hcap,_⟩ := hscale (N:=N) (by omega) L ho
  obtain ⟨_,_,hrd,hd₁,_⟩ := hfar (N:=N) (by omega) L ho
  have hn₂ : 2 ≤ N := by omega
  have hn₁ : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hp : 1 ≤ likelihoodScale N := Real.one_le_rpow hn₁ (by norm_num [eta])
  have hl : 0 < scLam N := Real.rpow_pos_of_pos (zero_lt_one.trans_le hn₁) _
  have hs : 0 ≤ L.sq := Real.sqrt_nonneg _
  have hlog : 1 ≤ logScale N^3 := one_le_pow₀ (st_logScale_one hn₂)
  have h0 : 0 ≤ T0 L := mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hs
  have hme := out_o_tail_meas χ hχ T pad Cf cf hn₂ F.E L.I h hT ht hh hh₁
  obtain ⟨hm,hb,_⟩ := hme (rr L) hq hr₁ b J w hw hwb
  have hR : Measurable (Function.uncurry R) :=
    measurable_const.mul (measurable_const.max (hm.norm.sub measurable_const))
  refine ⟨hR,?_,?_⟩
  · intro Z x
    refine ⟨mul_nonneg hl.le (le_max_left _ _), le_trans ?_ hcap⟩
    apply mul_le_mul_of_nonneg_left _ hl.le
    exact max_le (by positivity) ((sub_le_self _ (by positivity)).trans (hb Z x))
  let μ := RepulsiveChaos.markLaw F.E.f (L.I.from' b)
  have : IsProbabilityMeasure μ :=
    (dns_markLaw_facts h.data.toDensData _ (miss_padded h ht (miss_from_mem ht b))).1
  let X := out_o_tail_Z F.E L.I b χ (rr L) w J
  let Y := out_o_tail_Z F.E L.I b χ (out_o_far N) w J
  let D := out_o_diff F.E L.I b χ (rr L) (out_o_far N) w J
  have hy := (hme (out_o_far N) (hq.trans hrd) hd₁ b J w hw hwb).1
  have hY' := hY (N:=N) (by omega) F.E L h hT ht ho b J w hw hwb
  have hD' := hD (N:=N) (by omega) F.E L h hT ht ho b J w hw hwb
  refine out_o_join_mean (μ:=μ) hp hl.le (div_nonneg hs hl.le)
    (mul_nonneg (mul_nonneg hK.le (zero_le_one.trans hlog)) (div_nonneg hs hl.le))
    (fun Z x => max 0 (‖Y Z x‖ - T0 L/8)) (fun Z x => max 0 (‖D Z x‖ - T0 L/8))
    R hR (measurable_const.max (hy.norm.sub measurable_const)) ?_ hY' hD' ?_
  · intro Z x
    refine ⟨le_max_left _ _,le_max_left _ _,mul_le_mul_of_nonneg_left ?_ hl.le⟩
    apply max_le (add_nonneg (le_max_left _ _) (le_max_left _ _))
    have hhx : ‖X Z x‖ ≤ ‖Y Z x‖ + ‖D Z x‖ := by
      have he : X Z x = Y Z x + D Z x := by unfold D out_o_diff X Y; abel
      exact (congrArg norm he).le.trans (norm_add_le _ _)
    change ‖X Z x‖ - _ ≤ _
    linarith only [hhx,le_max_right 0 (‖Y Z x‖ - T0 L/8),le_max_right 0 (‖D Z x‖ - T0 L/8)]
  calc
    _ = (1 + K*logScale N^3)*L.sq := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hlog]) hs

end ChaosF.Proofs
