module

public import RieszChaos.ProofsB.Cut.TreeChargeChart
public import RieszChaos.ProofsB.Cut.TreeRemainderScales
public import RieszChaos.ProofsB.Cut.TreeShellBudget

@[expose] public section
namespace RieszChaos.ProofsB

open Set Finset MeasureTheory
open scoped ENNReal

variable {N q : ℕ}

theorem cut_charge_leaf_inl (f : Fin q → CutChargeIndex N) (t : Fin q) (b : Bool) :
    Sum.inl (t,b) ∈ cut_tube_leaves (cut_charge_seed f) ↔
      (f t).2.1.val.1 ≠ (f t).2.2.val.1 := by
  rw [cut_tube_leaves, Finset.mem_sdiff, and_iff_right (Finset.mem_univ _)]
  simp only [cut_tube_slots,Finset.mem_biUnion,Finset.mem_insert,Finset.mem_singleton,
    cut_charge_seed,Function.Embedding.coeFn_mk,Sum.inl.injEq,Prod.mk.injEq]
  constructor
  · intro h he
    cases b
    · exact h ⟨⟨t,he⟩,mem_univ _,Or.inl ⟨rfl,rfl⟩⟩
    · exact h ⟨⟨t,he⟩,mem_univ _,Or.inr ⟨rfl,rfl⟩⟩
  · intro h
    rintro ⟨a,_,⟨ha,_⟩|⟨ha,_⟩⟩ <;> exact h (ha ▸ a.property)

theorem cut_charge_leaf_inr (f : Fin q → CutChargeIndex N) (t : CutChargeLeaves f) :
    Sum.inr t ∈ cut_tube_leaves (cut_charge_seed f) := by
  classical
  simp [cut_tube_leaves,cut_tube_slots,cut_charge_seed]

theorem cut_charge_leaves_prod (f : Fin q → CutChargeIndex N)
    (E : CutChargeEdges f → ℝ≥0∞) :
    (∏ a ∈ cut_tube_leaves (cut_charge_seed f), E a) =
      ∏ t : CutChargeLeaves f, E (.inl (t,false)) * E (.inl (t,true)) * E (.inr t) := by
  classical
  let e : CutChargeLeaves f × Fin 3 ↪ CutChargeEdges f := {
    toFun t := if t.2 = 0 then .inl (t.1,false) else if t.2 = 1 then .inl (t.1,true) else .inr t.1
    inj' := by
      rintro ⟨i,a⟩ ⟨j,b⟩
      fin_cases a <;> fin_cases b <;> simp <;> exact Subtype.ext }
  have he : univ.map e = cut_tube_leaves (cut_charge_seed f) := by
    ext a
    rw [mem_map]
    rcases a with ⟨t,b⟩|t
    · rw [cut_charge_leaf_inl]
      constructor
      · rintro ⟨⟨v,k⟩,_,hk⟩
        fin_cases k <;> simp [e] at hk
        · exact hk.1 ▸ v.property
        · exact hk.1 ▸ v.property
      · intro ht
        cases b
        · exact ⟨(⟨t,ht⟩,0),mem_univ _,by simp [e]⟩
        · exact ⟨(⟨t,ht⟩,1),mem_univ _,by simp [e]⟩
    · exact ⟨fun _ => cut_charge_leaf_inr f t,
        fun _ => ⟨(t,2),mem_univ _,by simp [e]⟩⟩
  rw [← he,Finset.prod_map,Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [Fin.prod_univ_three]
  norm_num [e]
  ac_rfl

theorem cut_charge_seed_rate (row : ScalesRow) (hr : IsSignScaleRow row) (hN : 1 ≤ N)
    (triangle : Bool) :
    let H := signH row N
    let R := signRstar row N ^ (1+(row.d:ℝ))
    let M := signM row N
    (N:ℝ)⁻¹ * H * (if triangle then R * cut_tri_scale row N * M else R * M * M) ≤
      5 * (N:ℝ)^(-3/100:ℝ) * (((N:ℝ)^(if triangle then (3:ℕ) else 4))⁻¹) := by
  intro H R M
  have hnp : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have hs := cut_tree_remainder_seed_scales row hr hN
  change (N:ℝ)^3 * (H*R) * M^2 + (N:ℝ)^2 * (H*R) * M * cut_tri_scale row N ≤ _ at hs
  have hm : 0 ≤ M := by unfold M signM signm signB lengthScale; positivity
  have hh : 0 ≤ H := (signH_pos row hN).le
  have hR : 0 ≤ R := Real.rpow_nonneg (signRstar_pos row hN).le _
  have htri : 0 ≤ cut_tri_scale row N := by
    have hb := signB_pos row hN
    have hm' := signm_pos row hN
    have hθ := predictionTheta_pos row hN hb
    unfold cut_tri_scale
    positivity
  cases triangle
  · simp only [Bool.false_eq_true,ite_false,← div_eq_mul_inv]
    apply (le_div_iff₀ (pow_pos hnp _)).mpr
    calc
      _ = (N:ℝ)^3 * (H*R) * M^2 := by field_simp
      _ ≤ _ := (le_add_of_nonneg_right (by positivity)).trans hs
  · simp only [ite_true,← div_eq_mul_inv]
    apply (le_div_iff₀ (pow_pos hnp _)).mpr
    calc
      _ = (N:ℝ)^2 * (H*R) * M * cut_tri_scale row N := by field_simp
      _ ≤ _ := (le_add_of_nonneg_left (by positivity)).trans hs

end RieszChaos.ProofsB
