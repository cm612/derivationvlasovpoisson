module

public import RieszChaos.ProofsB.Cut.ClipAssembly

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Filter Set
open scoped ENNReal

/-- E8a on either row, including the N-dependent law. The clipping preserves
the first norm, and the source needs only the stated second norm. -/
theorem cut_clip_assembly (h0 : cut_E0) (h6 : cut_E6b) (h7 : cut_E7)
    (hsource : cut_E8source) : cut_E8a := by
  intro D
  obtain ⟨δ,hδ,h6'⟩ := h6 D
  obtain ⟨B,hB,hsrc⟩ := hsource D
  refine ⟨min δ (1/10), lt_min hδ (by norm_num), ?_⟩
  unfold cut_uniform at h6' ⊢
  filter_upwards [h0 D, h6', h7 D] with n hreg hraw hmoment
  intro η hη
  obtain ⟨C,hC,hsmall⟩ := hraw η hη
  obtain ⟨A,hA,h64⟩ := hmoment (1/200) (by norm_num)
  refine ⟨C + B * A^32, by positivity, ?_⟩
  filter_upwards [hreg, hsmall, h64, hsrc, eventually_ge_atTop (1 : ℕ)]
    with N hregN hsmallN h64N hsrcN hN
  intro s hs
  have hs' : s ∈ profileTimeInterval D.T := ⟨hs.1, by linarith [hs.2]⟩
  have : IsProbabilityMeasure (vlasovMeasure (D.F N) s) := D.prob N hN s hs'
  have : IsFiniteMeasure (productLaw (D.F N) s N) := by rw [productLaw_eq_pi]; infer_instance
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  obtain ⟨hm,ht,_,_,hi⟩ := hregN
  obtain ⟨hp,he⟩ := hsmallN s hs
  obtain ⟨h2,h2b⟩ := hsrcN s hs
  have h64s := h64N s hs
  rw [mul_assoc, ← Real.rpow_add hn, neg_div, ← sub_eq_add_neg] at h64s
  obtain ⟨hm',ht',hb',hi',he'⟩ := cut_truncation_conditional (D.hS N) D.hT hN
    (cut_primitive D n N) (cut_Q D N) hs' (D.meas N hN s hs') ht hm (hi s hs)
    (η := 1/200) hA hB h64s h2 h2b he
  have budget := cut_clip_budget D hN (δ := δ) hη hC hA hB
  refine ⟨hm',ht',hb',hi',?_,he'.trans budget⟩
  have hclip : configL1Norm (D.F N) s (cut_clipped D n N s) ≤
      configL1Norm (D.F N) s (cut_primitive D n N s) := by
    apply integral_mono hi'.1.abs (hi s hs).1.abs
    intro Z
    exact mid_trunc_abs_le_abs (lam := cut_threshold N) (by unfold cut_threshold; positivity) _
  have htail : 0 ≤ B * A^32 * (N : ℝ)^(32 * (1/200 : ℝ) - 31/100) := by positivity
  exact hclip.trans (hp.trans (mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_right htail).trans budget) (signH_pos'' D.row hN).le))

end RieszChaos.ProofsB
