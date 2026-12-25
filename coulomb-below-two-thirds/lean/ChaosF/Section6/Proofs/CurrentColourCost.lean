module
public import ChaosF.Section6.Proofs.CurrentImpulseKernel
public import ChaosF.Section6.Proofs.CurrentColourEdgesMeas
public import ChaosF.Section6.Proofs.CurrentColourSum

@[expose] public section
namespace ChaosF.Proofs
open Set Finset MeasureTheory ChaosF.S6 ChaosF.S7 Classical
open scoped ENNReal

noncomputable def currentRed {N : ℕ} (c : Fin N→ Bool) : Finset (Fin N) :=
  Finset.univ.filter (fun i=>c i=true)

noncomputable def currentColourCost {F : Pred} {N : ℕ} (L : Restart N) (χ : ℝ→ℝ)
    (μ : Measure Phase) (adj hit : Phase→ Phase→ Prop) (fast : Phase→ Prop) (m : ℕ)
    (B : ℝ) (Z : Config N) (c : Fin N→ Bool) : ℝ :=
  ∑ a∈currentRedEdges Z (currentRed c) adj hit fast m,
    B*sSup ((fun t=>‖∑ k,if c k=false then currentCenteredImpulse F L χ μ (Z a.1) (Z k) t else 0‖) ''
      Icc L.I.a L.I.b)

/-- A generic measurable adaptive cost. -/
theorem current_colour_cost_meas_model {α : Type*} [MeasurableSpace α] {N : ℕ}
    (a b : ℝ) (hab : a≤b) (v : α→α→ℝ→Pos)
    (hvm : ∀ t∈Icc a b,Measurable (fun p : α×α=>v p.1 p.2 t))
    (hvc : ∀ z w,ContinuousOn (v z w) (Icc a b))
    (adj hit : α→α→Prop) (fast : α→Prop) (m : ℕ) (B : ℝ)
    (hA : MeasurableSet {p : α×α | adj p.1 p.2})
    (hH : MeasurableSet {p : α×α | hit p.1 p.2})
    (hf : MeasurableSet {z | fast z}) :
    Measurable (fun p : (Fin N→α)×(Fin N→Bool)=>
      ∑ e∈currentRedEdges p.1 (currentRed p.2) adj hit fast m,
        B*sSup ((fun t=>‖∑ k,if p.2 k=false then v (p.1 e.1) (p.1 k) t else 0‖) '' Icc a b)) := by
  apply measurable_from_prod_countable_left
  intro c
  let C := fun (Z : Fin N→α) (i : Fin N)=>sSup ((fun t=>‖∑ k,if c k=false then v (Z i) (Z k) t else 0‖) '' Icc a b)
  have hC (i : Fin N) : Measurable (fun Z : Fin N→α=>C Z i) := by
    unfold C
    apply xv_sup_meas hab
    · intro t ht
      apply Measurable.norm
      apply Finset.measurable_sum
      intro k _
      by_cases hk : c k=false
      · simp only [if_pos hk]
        change Measurable ((fun p : α×α=>v p.1 p.2 t) ∘ fun Z : Fin N→α=>(Z i,Z k))
        exact (hvm t ht).comp (show Measurable (fun Z : Fin N→α=>(Z i,Z k)) from (measurable_pi_apply i).prodMk (measurable_pi_apply k))
      · simp only [if_neg hk]; exact measurable_const
    · intro Z
      apply ContinuousOn.norm
      apply continuousOn_finsetSum
      intro k _
      by_cases hk : c k=false
      · simpa only [if_pos hk] using hvc (Z i) (Z k)
      · simp only [if_neg hk]; exact continuousOn_const
  have hEq : (fun Z : Fin N→α=>∑ e∈currentRedEdges Z (currentRed c) adj hit fast m,B*C Z e.1)=
      fun Z=>∑ e : Fin N×Fin N,if e∈currentRedEdges Z (currentRed c) adj hit fast m then B*C Z e.1 else 0 := by
    funext Z
    rw [←sum_filter,filter_mem_eq_inter,Finset.univ_inter]
  change Measurable (fun Z : Fin N→α=>∑ e∈currentRedEdges Z (currentRed c) adj hit fast m,B*C Z e.1)
  rw [hEq]
  exact Finset.measurable_sum _ (fun e _=>Measurable.ite
    (current_red_edges_meas (currentRed c) adj hit fast m hA hH hf e) ((hC e.1).const_mul B) measurable_const)

/-- Measurability is joint in the array and colour, for the actual
receiver-selected weighted supremum. -/
theorem current_colour_cost_meas {F : Pred} {N : ℕ} (L : Restart N) (χ : ℝ→ℝ) (hχ : RadialCutoff χ)
    (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf Λ : ℝ) (hF : F.Setup L.I.a P Bs T pad Cf cf N) (hL : L.Ok F Λ)
    (hr : 0<rCur L) (μ : Measure Phase) [IsProbabilityMeasure μ]
    (adj hit : Phase→Phase→Prop) (fast : Phase→Prop) (m : ℕ) (B : ℝ)
    (hA : MeasurableSet {p : Phase×Phase | adj p.1 p.2})
    (hH : MeasurableSet {p : Phase×Phase | hit p.1 p.2})
    (hf : MeasurableSet {z | fast z}) :
    Measurable (Function.uncurry (currentColourCost (F:=F) L χ μ adj hit fast m B)) := by
  have hd := current_centered_impulse_data L χ hχ P Bs T pad Cf cf Λ hF hL hr μ
  exact current_colour_cost_meas_model L.I.a L.I.b hL.order (currentCenteredImpulse F L χ μ)
    hd.1 hd.2.1 adj hit fast m B hA hH hf

/-- Uniform deterministic cap for the coloured cost; used only in the
exceptional colour-average term, not as the signed variance. -/
theorem current_colour_cost_cap {F : Pred} {N : ℕ} (L : Restart N) (χ : ℝ→ℝ) (hχ : RadialCutoff χ)
    (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf Λ : ℝ) (hF : F.Setup L.I.a P Bs T pad Cf cf N) (hL : L.Ok F Λ)
    (hr : 0< rCur L) (μ : Measure Phase) [IsProbabilityMeasure μ]
    (adj hit : Phase→ Phase→ Prop) (fast : Phase→ Prop) (m : ℕ) (B : ℝ) (hB : 0≤ B)
    (Z : Config N) (c : Fin N→ Bool) :
    currentColourCost (F:=F) L χ μ adj hit fast m B Z c≤
      (N:ℝ)^2*B*((N:ℝ)*(2*charge N*(16/rCur L^2)*L.I.h)) := by
  have hd := current_centered_impulse_data L χ hχ P Bs T pad Cf cf Λ hF hL hr μ
  have hh : 0≤ L.I.h := (sub_nonneg.mpr hL.order).trans hL.len
  have hq : 0≤ charge N := by unfold charge; positivity
  let M := 2*charge N*(16/rCur L^2)*L.I.h
  have hM : 0≤ M := by unfold M; positivity
  let E := currentRedEdges Z (currentRed c) adj hit fast m
  have hsup (i : Fin N) : sSup ((fun t=>‖∑ k,if c k=false then currentCenteredImpulse F L χ μ (Z i) (Z k) t else 0‖) '' Icc L.I.a L.I.b)≤(N:ℝ)*M := by
    apply csSup_le ((Set.nonempty_Icc.mpr hL.order).image _)
    rintro _ ⟨t,ht,rfl⟩
    calc
      _ ≤ ∑ k,‖if c k=false then currentCenteredImpulse F L χ μ (Z i) (Z k) t else 0‖ := norm_sum_le _ _
      _ ≤ ∑ _k : Fin N,M := by
        apply sum_le_sum
        intro k _
        split_ifs
        · exact hd.2.2 _ _ t ht
        · simpa using hM
      _ = _ := by simp [nsmul_eq_mul]
  have hcard : (E.card:ℝ)≤(N:ℝ)^2 := by
    exact_mod_cast ((Finset.card_le_univ E).trans_eq (by simp [Fintype.card_prod,pow_two]))
  unfold currentColourCost
  change ∑ a∈E,_≤_
  calc
    _ ≤ ∑ a∈E,B*((N:ℝ)*M) := sum_le_sum fun a _=>mul_le_mul_of_nonneg_left (hsup a.1) hB
    _ = (E.card:ℝ)*(B*((N:ℝ)*M)) := by simp [nsmul_eq_mul]
    _ ≤ _ := (mul_le_mul_of_nonneg_right hcard (by positivity : 0≤ B*((N:ℝ)*M))).trans_eq (by unfold M; ring)

end ChaosF.Proofs
