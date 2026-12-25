module

public import ChaosF.Section7.Proofs.OutOClip

/-! # A conditional test for a shifted three-label price -/

@[expose] public section
namespace ChaosF.Proofs
open Set S6 S7 Classical MeasureTheory
open scoped ENNReal

variable {N : ℕ} (F : Pred) (L : Restart N) (b : Bool) (H : out_o_H)

noncomputable def out_o_P (z : Phase) :=
  ∫⁻ w in arr_ext_E F L b, H z w ∂Measure.pi fun _ : Fin 2 =>
    RepulsiveChaos.markLaw F.E.f (L.I.from' b)

variable (K : Finset (Fin N)) (M U : ℝ)

noncomputable def out_o_keep (Z : Config N) :=
  K.filter fun k => out_o_P F L b H (Z k) ≤ ENNReal.ofReal (M / likelihoodScale N)

noncomputable def out_o_guard (g : Phase → (Fin 2 → Phase) → ℝ)
    (Z : Config N) (w : Fin 2 → Phase) :=
  let S := out_o_keep F L b H K M Z
  if (∑ k ∈ S, out_o_P F L b H (Z k)) ≤ ENNReal.ofReal U then ∑ k ∈ S, g (Z k) w else 0

variable [IsProbabilityMeasure (RepulsiveChaos.markLaw F.E.f (L.I.from' b))]

theorem out_o_guard_meas (hh : Measurable (Function.uncurry H))
    (g : Phase → (Fin 2 → Phase) → ℝ) (hg : Measurable (Function.uncurry g)) :
    Measurable (Function.uncurry (out_o_guard F L b H K M U g)) := by
  have hp : Measurable (out_o_P F L b H) := hh.lintegral_prod_right'
  unfold Function.uncurry out_o_guard out_o_keep
  simp_rw [Finset.sum_filter]
  have hx (k : Fin N) : Measurable (fun p : Config N × (Fin 2 → Phase) => p.1 k) :=
    (measurable_pi_apply k).comp measurable_fst
  have hm (k : Fin N) := hp.comp (hx k)
  refine Measurable.ite (measurableSet_le ?_ measurable_const) ?_ measurable_const
  · exact Finset.measurable_sum _ fun k _ =>
      Measurable.ite (measurableSet_le (hm k) measurable_const) (hm k) measurable_const
  exact Finset.measurable_sum _ fun k _ =>
    Measurable.ite (measurableSet_le (hm k) measurable_const)
      (hg.comp ((hx k).prodMk measurable_snd)) measurable_const

theorem out_o_guard_bound (hh : Measurable (Function.uncurry H)) (hu : 0 ≤ U) :
    out_o_Envelope F L b K (out_o_guard F L b H K M U (fun z w => out_o_clip N (H z w)))
      ((N:ℝ)^2*U) := by
  have hg : Measurable (Function.uncurry (fun z w => out_o_clip N (H z w))) :=
    (measurable_const.min hh).ennreal_toReal
  refine ⟨by positivity,out_o_guard_meas F L b H K M U hh _ hg,?_,?_⟩
  · intro X Y he
    have he' : out_o_keep F L b H K M X = out_o_keep F L b H K M Y := by
      exact Finset.filter_congr fun i hi => by rw [he i hi]
    have hx (i) (hi : i ∈ out_o_keep F L b H K M Y) := he i (Finset.mem_filter.mp hi).1
    have ht : (∑ k ∈ out_o_keep F L b H K M Y, out_o_P F L b H (X k)) =
        ∑ k ∈ out_o_keep F L b H K M Y, out_o_P F L b H (Y k) :=
      Finset.sum_congr rfl fun i hi => by rw [hx i hi]
    funext w
    simp only [out_o_guard,he',ht]
    split
    · exact Finset.sum_congr rfl fun i hi => by rw [hx i hi]
    · rfl
  intro X
  rw [ENNReal.ofReal_mul (sq_nonneg _),ENNReal.ofReal_pow (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast]
  refine mul_le_mul_of_nonneg_left ?_ bot_le
  let S := out_o_keep F L b H K M X
  by_cases h : (∑ k ∈ S, out_o_P F L b H (X k)) ≤ ENNReal.ofReal U
  · have he (w : Fin 2 → Phase) :
        ENNReal.ofReal (out_o_guard F L b H K M U (fun z w => out_o_clip N (H z w)) X w) ≤
          ∑ k ∈ S, H (X k) w := by
      simp only [out_o_guard,show out_o_keep F L b H K M X = S from rfl,ite_eq_left h]
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => show 0 ≤ out_o_clip N (H (X i) w) from ENNReal.toReal_nonneg)]
      exact Finset.sum_le_sum fun k _ => by rw [out_o_clip_eq]; exact min_le_right _ _
    apply (lintegral_mono he).trans
    rw [lintegral_finsetSum S (f:=fun k w => H (X k) w) (fun k _ => hh.of_uncurry_left)]
    exact h
  simp [out_o_guard,← show S = out_o_keep F L b H K M X from rfl,h]

theorem out_o_guard_shift (X : Config N) (w : Fin 2 → Phase) (ξ : Pos) (hξ : ‖ξ‖ ≤ 3) :
    out_o_guard F L b H K M U (out_o_floor N H) X w ≤
      out_o_guard F L b H K M U (fun z v => out_o_clip N (H z v)) X
        (Function.update w 1 ((w 1).1 + scRf N • ξ,(w 1).2)) := by
  simp only [out_o_guard]
  split
  · exact Finset.sum_le_sum fun _ _ => out_o_floor_le _ _ _ _ _ hξ
  · exact le_rfl

end ChaosF.Proofs
