module

public import RieszChaos.ProofsB.OrdMicro.OrdPre
public import RieszChaos.ProofsB.OrdMicro.OrdE6b

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Filter Set
open scoped ENNReal

/-- E0 on all trials, without any transport estimate. -/
theorem ord_E0 (hgood : cut_forest_mixture cut_mix_good_at) (signed : cut_signed_rows) :
    cut_E0 :=
  (ord_pre hgood signed).1

/-- The body of `cut_E8a` for one trial. -/
def ord_E8a_at (D : CutTrial) : Prop := cut_gain D fun n N s B =>
  let P := cut_clipped D n N
  Measurable (Function.uncurry P) ∧ TransportDifferentiable D.T (D.S N) P ∧
  (∀ Z, |P s Z| ≤ 2 * cut_threshold N) ∧
  MicroIntegrable D.T (D.F N) (D.S N) P (cut_Q D N) s ∧
  configL1Norm (D.F N) s (P s) ≤ signH D.row N * B ∧
  midResidualL1 D.T (D.F N) (D.S N) P (cut_Q D N) s ≤ B

/-- The clipping step of `cut_clip_assembly` for one trial. -/
theorem ord_clip_at (D : CutTrial) (h0 : cut_E0) (h6 : ord_E6b_at D) (h7 : cut_E7)
    (hsource : cut_E8source) : ord_E8a_at D := by
  unfold ord_E6b_at cut_gain at h6
  unfold ord_E8a_at cut_gain
  obtain ⟨δ,hδ,h6'⟩ := h6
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

/-- E8a for one trial, using the transport estimate of that trial only. -/
theorem ord_E8a (hgood : cut_forest_mixture cut_mix_good_at) (signed : cut_signed_rows)
    (D : CutTrial) (hT : cut_transport_at D) : ord_E8a_at D := by
  obtain ⟨h0,h1,h3,h4,h5,h6,h7,hsource,hI⟩ := ord_pre hgood signed
  have hscore : cut_forest_mixture cut_path_score_at :=
    fun D hm ha _ he => cut_mix_score_phase_growth D hm ha he
  have hRef := cut_asm_ref_all cut_path_flow_all cut_path_symbol_all hscore h1 h4 h5
  have hJ : ∀ D : CutTrial, cut_asm_e6b_integrability D :=
    fun D => cut_final_joint h1 hscore D (hI D)
  exact ord_clip_at D h0 (ord_E6b D cut_path_flow_all cut_path_symbol_all hJ hT h1 h3 h4 h5 h6
    hRef) h7 hsource

end RieszChaos.ProofsB
