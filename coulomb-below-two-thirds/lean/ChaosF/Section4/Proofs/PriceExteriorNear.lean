module
public import ChaosF.Section4.Proofs.PriceDyadCompare

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset
set_option backward.isDefEq.respectTransparency false

/-- The common absolute near-remainder bound for the full array controls
the difference of exterior rows for every source colour/sublist. -/
theorem price_ext_near_compare {N : ℕ} (I : Step N) (E : Env) {pad Cf cf : ℝ}
    (hE : E.Good pad Cf cf) (ht : I.InTime E.T) (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (R D : ℝ) (hR : 0<R) (hD : 0<D) (he : 0<E.ε N) (back : Bool)
    (S : Finset (Fin N)) (Z : Config N) (i : Fin N) :
    ∫ v in uIoc (I.from' back) (I.to' back),
      ‖priceExtRow I E χ D back S Z v i-priceExtRow I E χ R back S Z v i‖ ≤
    ∑ j∈univ.filter (fun j => j≠i), ∫ v in uIoc (I.from' back) (I.to' back),
      charge N*‖outForce χ E.ζ (E.ε N) D ((I.path E back v (Z i)).1-(I.path E back v (Z j)).1)-
        outForce χ E.ζ (E.ε N) R ((I.path E back v (Z i)).1-(I.path E back v (Z j)).1)‖ := by
  obtain ⟨ha,hb,htime,_⟩ := price_step_ends ht back
  let s := I.from' back
  let t := I.to' back
  let J := uIoc s t
  let k := ro_cl s t
  let X := fun j v => (I.path E back (k v) (Z i)).1-(I.path E back (k v) (Z j)).1
  let F := fun j v => charge N*‖outForce χ E.ζ (E.ε N) D (X j v)-outForce χ E.ζ (E.ε N) R (X j v)‖
  have hq : 0≤charge N := by unfold charge; positivity
  have hF0 (j : Fin N) v : 0≤F j v := mul_nonneg hq (norm_nonneg _)
  have hX (j : Fin N) : Continuous (X j) :=
    (ro_phi_cont hE.flow hE.data.pad_pos ha hb (Z i)).fst.sub (ro_phi_cont hE.flow hE.data.pad_pos ha hb (Z j)).fst
  have hKd := miss_out_cont χ E.ζ hχ hE.cut (E.ε N) D he hD
  have hKr := miss_out_cont χ E.ζ hχ hE.cut (E.ε N) R he hR
  have hFc (j : Fin N) : Continuous (F j) := continuous_const.mul (((hKd.comp (hX j)).sub (hKr.comp (hX j))).norm)
  have hFi (j : Fin N) : IntegrableOn (F j) J volume := (hFc j).intervalIntegrable s t |>.def'
  have hpoint (v : ℝ) : ‖priceExtRow I E χ D back S Z v i-priceExtRow I E χ R back S Z v i‖≤∑ j∈S.erase i,F j v := by
    unfold priceExtRow outRow
    rw [←sum_sub_distrib]
    have heq : (∑ j∈S.erase i, ((charge N • outForce χ E.ζ (E.ε N) D (X j v) - ((N:ℝ)-1)⁻¹ • RepulsiveChaos.E E.f (k v) (I.path E back (k v) (Z i)).1) -
      (charge N • outForce χ E.ζ (E.ε N) R (X j v) - ((N:ℝ)-1)⁻¹ • RepulsiveChaos.E E.f (k v) (I.path E back (k v) (Z i)).1))) =
      ∑ j∈S.erase i,charge N•(outForce χ E.ζ (E.ε N) D (X j v)-outForce χ E.ζ (E.ε N) R (X j v)) := by
      apply sum_congr rfl
      intro j hj
      rw [smul_sub]
      abel
    change ‖_‖≤_
    rw [heq]
    refine (norm_sum_le _ _).trans ?_
    apply sum_le_sum
    intro j hj
    unfold F
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hq]
  let W := fun v => ‖priceExtRow I E χ D back S Z v i-priceExtRow I E χ R back S Z v i‖
  have hWm : Measurable W := ((price_ext_row_meas I E hE ht χ hχ D hD he back S i).comp (measurable_const.prodMk measurable_id) |>.sub
    ((price_ext_row_meas I E hE ht χ hχ R hR he back S i).comp (measurable_const.prodMk measurable_id))).norm
  have hsumI : IntegrableOn (fun v => ∑ j∈S.erase i,F j v) J volume := integrable_finsetSum _ fun j _ => hFi j
  have hWi : IntegrableOn W J volume := hsumI.mono' hWm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun v => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpoint v)
  change (∫ v in J,W v)≤_
  calc
    _ ≤ ∫ v in J,∑ j∈S.erase i,F j v := setIntegral_mono_on hWi hsumI measurableSet_uIoc (fun v _ => hpoint v)
    _ = ∑ j∈S.erase i,∫ v in J,F j v := integral_finsetSum _ fun j _ => hFi j
    _ ≤ ∑ j∈univ.filter (fun j => j≠i),∫ v in J,F j v :=
      sum_le_sum_of_subset_of_nonneg (fun j hj => mem_filter.mpr ⟨mem_univ _,ne_of_mem_erase hj⟩)
        (fun j _ _ => setIntegral_nonneg measurableSet_uIoc fun v _ => hF0 j v)
    _ = _ := by
      apply sum_congr rfl
      intro j hj
      apply setIntegral_congr_fun measurableSet_uIoc
      intro v hv
      simp [F,X,k,ro_id (uIoc_subset_uIcc hv)]
end ChaosF.Proofs
