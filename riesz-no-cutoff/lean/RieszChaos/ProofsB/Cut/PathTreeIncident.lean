module

public import RieszChaos.ProofsB.Cut.TreeCompleteAllocation
public import RieszChaos.ProofsB.Cut.PathTreeAllocationMoment
public import RieszChaos.ProofsB.Cut.PathTreeRowAssemble
public import RieszChaos.ProofsB.Cut.TreeNumericBudget
public import RieszChaos.ProofsB.Cut.TreeSampleMarks

@[expose] public section
namespace RieszChaos.ProofsB

open Filter Set MeasureTheory
open scoped ENNReal

set_option maxHeartbeats 780000 in
/-- The selected forest pays the exact label count of every
incident assignment, for both the pure and linear rows. -/
theorem cut_path_tree_assignment (D : CutTrial) (henv : cut_path_envelope_at D)
    (hloc : cut_path_local_at D) (hlip : cut_path_lip_at D) :
    cut_tree_assignment_bound D := by
  classical
  unfold cut_tree_assignment_bound
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  intro η hη
  have hη' : 0 < η/256 := by positivity
  obtain ⟨δ,hδ,C,hC,HM⟩ := cut_path_tree_allocation_moment D henv hloc hlip 224 hη'
  obtain ⟨L,hL,HL⟩ := cut_repeat_dyadic_count (η/256) hη'
  let K := max 1 C.toReal
  let L' := 1+L
  let J := (2*4^224 : ℝ≥0∞)^(3*224)
  have hJ : J ≠ ⊤ := by unfold J; finiteness
  refine ⟨δ,hδ,J.toReal*K^128*L'^64,by dsimp [L',K]; positivity,?_⟩
  filter_upwards [HM,HL,eventually_ge_atTop (1:ℕ)] with N HM HL hN
  intro s hs ι _ A hA f hf B
  let V := cut_tree_active_marks B
  let : Fintype V := Fintype.ofFinite _
  let code := cut_tree_incident_code (r := 32) A hA
  have hv : Fintype.card V = (Finset.univ.image (code f)).card := by
    let e : V ≃ ↥(Finset.univ.image (code f)) :=
      Equiv.subtypeEquivRight (fun i => (cut_tree_sample_marks A hA f hf i).symm)
    rw [Fintype.card_congr e,Fintype.card_coe]
  have hv224 : Fintype.card V ≤ 224 := by
    rw [hv]
    exact Finset.card_image_le.trans (by simp [code])
  have hB : ∀ t, ∃ u, t ≠ u ∧
      (cut_tree_block_graph (fun a => cut_tree_block_marks (B a))).Reachable t u :=
    cut_tree_occurrence_component (fun a => cut_tree_block_marks (A a)) f hf
  obtain ⟨P,S,W,E,_,_,_,_,T,⟨Z⟩,c,hpred,hcount⟩ :=
    cut_tree_complete_allocation B hB hv224
  have hcard : Fintype.card P + 2*Fintype.card S + Fintype.card E = 64 := by
    have H := Fintype.card_congr Z.occurrence
    simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] at H
    omega
  have hw : Fintype.card W ≤ 64 := by
    simpa using Fintype.card_le_of_injective Z.visit Z.visit.injective
  have hT : Fintype.card (P ⊕ S ⊕ W) ≤ 224 := by
    simp only [Fintype.card_sum]
    omega
  let G := cut_tri_good_marks D s N δ
  have hG : MeasurableSet G := cut_path_marks_measurable D (cut_path_trial D) s hs N δ
  let R := signRstar D.row N
  let h := signH D.row N
  let d : ℝ := D.row.d
  let ν := ((Finset.range (Nat.log 2 N+2)).card:ℝ)
  have hlog : ν ≤ L' * (N:ℝ)^(η/256) := by
    have h₀ : 0 ≤ ν := Nat.cast_nonneg _
    change ‖ν‖ ≤ L*(N:ℝ)^(η/256)*‖(1:ℝ)‖ at HL
    have H : ν ≤ L*(N:ℝ)^(η/256) := by
      simpa only [Real.norm_of_nonneg h₀,norm_one,mul_one] using HL
    exact H.trans (mul_le_mul_of_nonneg_right (by dsimp [L']; linarith) (by positivity))
  have hchart : (2*4^224 : ℝ≥0∞)^Module.finrank ℝ ((P ⊕ S ⊕ W) → Pos) ≤ J :=
    cut_tree_chart_uniform (P ⊕ S ⊕ W) le_rfl hT
  have hK : C ≤ ENNReal.ofReal K := by
    rw [← ENNReal.ofReal_toReal hC]
    exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
  have hJn : J = ENNReal.ofReal J.toReal := (ENNReal.ofReal_toReal hJ).symm
  let loss := η/256
  let q := Fintype.card P + 2*Fintype.card S + Fintype.card W + Fintype.card E
  let U := fun Z' => ∏ t, cut_tree_block_impulse D n N s (B t) Z'
  have hu (Z') : 0 ≤ U Z' := by
    apply Finset.prod_nonneg
    intro t _
    unfold cut_tree_block_impulse
    have ha : 0 ≤ cut_triple_abs_visit D n N s (B t).i (B t).j Z' :=
      intervalIntegral.integral_nonneg (signH_pos D.row hN).le (fun _ _ => abs_nonneg _)
    have hb : 0 ≤ (B t).k.elim (1:ℝ) (fun k => switchS D.row N (Z' (B t).i) (Z' k)) := by
      cases (B t).k
      · exact zero_le_one
      · exact (cut_triple_switch_le_one D.row N _ _).1
    exact mul_nonneg (mul_nonneg (by positivity) ha) hb
  have he (Z') : ENNReal.ofReal (U Z') = ∏ t, ENNReal.ofReal (cut_tree_block_impulse D n N s (B t) Z') := by
    apply ENNReal.ofReal_prod_of_nonneg
    intro t _
    unfold cut_tree_block_impulse
    have ha : 0 ≤ cut_triple_abs_visit D n N s (B t).i (B t).j Z' :=
      intervalIntegral.integral_nonneg (signH_pos D.row hN).le (fun _ _ => abs_nonneg _)
    have hb : 0 ≤ (B t).k.elim (1:ℝ) (fun k => switchS D.row N (Z' (B t).i) (Z' k)) := by
      cases (B t).k
      · exact zero_le_one
      · exact (cut_triple_switch_le_one D.row N _ _).1
    exact mul_nonneg (mul_nonneg (by positivity) ha) hb
  have Hjoint := HM s hs n hn (Fin 32 × Bool) P S W E B T ⟨Z⟩
  have hnorm : (∫ Z' in G, U Z' ∂productLaw (D.F N) s N) ≤
      (∫⁻ Z' in G, ENNReal.ofReal (U Z') ∂productLaw (D.F N) s N).toReal := by
    refine (le_abs_self _).trans ?_
    simpa only [Real.norm_eq_abs,abs_of_nonneg (hu _)] using
      norm_integral_le_lintegral_norm (μ := (productLaw (D.F N) s N).restrict G) U
  refine hnorm.trans (ENNReal.toReal_le_of_le_ofReal (by positivity) ?_)
  simp_rw [he]
  refine Hjoint.trans ?_
  have hn' : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have hh : 0 ≤ h := (signH_pos D.row hN).le
  have hR : 0 ≤ R := (signRstar_pos D.row hN).le
  have hM : 0 ≤ signM D.row N := by unfold signM signm signB lengthScale; positivity
  have hA' : 0 ≤ signA D.row N := (signA_pos D.row hN).le
  have hK1 : 1 ≤ K := le_max_left _ _
  have hL1 : 1 ≤ L' := le_add_of_nonneg_right hL
  have hν : 0 ≤ ν := Nat.cast_nonneg _
  have Hnum := cut_tree_numeric_budget D.row D.hrow hN hpred hcount hcard hw hη
    hL1 hK1 (ENNReal.toReal_nonneg (a := J)) hν hlog
  have Hbound : ENNReal.ofReal (J.toReal * (K*(N:ℝ)^loss)^q * ν^(2*Fintype.card S) *
        ((N:ℝ)⁻¹)^64 * (h*R^(1+d))^Fintype.card P * (h*R^(2*d))^Fintype.card S *
        signM D.row N^Fintype.card W * (signA D.row N^(-1+d))^Fintype.card E) ≤
        ENNReal.ofReal ((J.toReal*K^128*L'^64) *
          (N:ℝ)^(η-192/100-((Finset.univ.image (code f)).card:ℝ))) := by
    apply ENNReal.ofReal_le_ofReal
    rw [← hv]
    simpa only [Real.rpow_mul hA',Real.rpow_natCast] using Hnum
  refine le_trans ?_ Hbound
  dsimp only [q,ν,loss]
  simp (disch := positivity) only [ENNReal.ofReal_mul, ENNReal.ofReal_pow, ← hJn,
    ENNReal.ofReal_natCast,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  gcongr

theorem cut_path_tree_incident (D : CutTrial) (henv : cut_path_envelope_at D)
    (hloc : cut_path_local_at D) (hlip : cut_path_lip_at D)
    (hamp : cut_path_amplitude_at D) (ht : cut_path_tail_at D) :
    cut_tree_incident_row_at D :=
  cut_path_tree_row_of_assignments D hamp ht (cut_path_tree_assignment D henv hloc hlip)

end RieszChaos.ProofsB
