module

public import ChaosF.Section6.Proofs.XvalMeas
public import ChaosF.Section6.Proofs.PairCapGeometry

/-! # Measurability of the fine probe event -/

@[expose] public section

namespace ChaosF.Proofs

open Set MeasureTheory S6

private lemma arr_probe_time_meas {X : Type*} [MeasurableSpace X] (g : X → ℝ → ℝ)
    (b e r : ℝ) (hc : ∀ z, ContinuousOn (g z) (Icc b e))
    (hm : ∀ t ∈ Icc b e, Measurable (fun z => g z t)) :
    MeasurableSet {z | ∃ t ∈ Icc b e, g z t ≤ r} := by
  classical
  obtain ⟨J, hJc, hJsub, hJdense⟩ := TopologicalSpace.exists_countable_dense_subset (Icc b e)
  have heq : {z | ∃ t ∈ Icc b e, g z t ≤ r} =
      ⋂ q : ℚ, if r < (q : ℝ) then ⋃ t ∈ J, {z | g z t < (q : ℝ)} else univ := by
    ext z
    simp only [mem_ofPred_eq, mem_iInter]
    constructor
    · rintro ⟨t, ht, htr⟩ q
      by_cases hq : r < (q : ℝ)
      · simp only [ite_eq_left hq, mem_iUnion, mem_ofPred_eq]
        by_contra! hn
        have hclosed : IsClosed (Icc b e ∩ g z ⁻¹' Ici (q : ℝ)) :=
          (hc z).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
        have hsub : J ⊆ Icc b e ∩ g z ⁻¹' Ici (q : ℝ) := fun u hu =>
          ⟨hJsub hu, hn u hu⟩
        exact (not_le_of_gt (htr.trans_lt hq)) ((closure_minimal hsub hclosed (hJdense ht)).2)
      · simp [hq]
    · intro h
      obtain ⟨q₀, hq₀, _⟩ := exists_rat_btwn (show r < r + 1 by linarith)
      have hne : (Icc b e).Nonempty := by
        have hq := h q₀
        simp only [ite_eq_left hq₀, mem_iUnion, mem_ofPred_eq] at hq
        obtain ⟨u, hu, _⟩ := hq
        exact ⟨u, hJsub hu⟩
      obtain ⟨t, ht, hmin⟩ := isCompact_Icc.exists_isMinOn hne (hc z)
      refine ⟨t, ht, ?_⟩
      by_contra! hgt
      obtain ⟨q, hq, hqt⟩ := exists_rat_btwn hgt
      have hq' := h q
      simp only [ite_eq_left hq, mem_iUnion, mem_ofPred_eq] at hq'
      obtain ⟨u, hu, huq⟩ := hq'
      exact (not_lt_of_ge (hmin (hJsub hu))) (huq.trans hqt)
  rw [heq]
  refine MeasurableSet.iInter fun q => ?_
  split_ifs
  · exact MeasurableSet.biUnion hJc fun t ht => measurableSet_lt (hm t (hJsub ht)) measurable_const
  · exact MeasurableSet.univ

theorem arr_probe_fine_meas {F : Pred} {N : ℕ} (s : ℝ) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (b T' r : ℝ)
    (hb : s ≤ b) (hT : T' ≤ F.θ) (i j : Fin N) :
    MeasurableSet {Z : Config N | scBf N / 2 ≤ ‖(F.rel s Z i j F.α).2‖ ∧
      ∃ t ∈ Icc b T', ‖(F.dz s Z i j t).1‖ ≤ r} := by
  have hsub : Icc b T' ⊆ Icc s F.θ := Icc_subset_Icc hb hT
  change MeasurableSet ({Z : Config N | scBf N / 2 ≤ ‖(F.rel s Z i j F.α).2‖} ∩
    {Z : Config N | ∃ t ∈ Icc b T', ‖(F.dz s Z i j t).1‖ ≤ r})
  refine (measurableSet_le measurable_const (xv_speed_meas s i j P Bs T pad Cf cf h).norm).inter ?_
  refine arr_probe_time_meas (fun Z t => ‖(F.dz s Z i j t).1‖) b T' r ?_ ?_
  · intro Z
    apply ContinuousOn.norm
    intro t ht
    exact ((cap_pred_deriv s Z P Bs T pad Cf cf h i j t (hsub ht)).sub
      (cap_pred_deriv s Z P Bs T pad Cf cf h j i t (hsub ht))).continuousAt.continuousWithinAt
  · intro t ht
    have hm (i j : Fin N) : Measurable (fun Z : Config N => F.pred s Z i j t) := by
      have he : (fun Z => xvPred (F := F) s i j (Z, t)) = fun Z => F.pred s Z i j t :=
        funext fun Z => xv_pred_eq s i j (Z, t) P Bs T pad Cf cf h (hsub ht)
      rw [← he]
      exact (xv_pred_meas s i j P Bs T pad Cf cf h).comp (measurable_id.prodMk measurable_const)
    exact ((hm i j).sub (hm j i)).fst.norm

end ChaosF.Proofs
