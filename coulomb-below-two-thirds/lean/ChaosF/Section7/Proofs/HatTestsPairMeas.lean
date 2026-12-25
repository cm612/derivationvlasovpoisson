module

public import ChaosF.Section7.Proofs.SignedShiftRegular
public import ChaosF.Section6.Proofs.ProbeEvent
public import ChaosF.Section7.RestartDefs
public import ChaosF.Section7.Proofs.QDerivativeTime

/-! # Measurable actual translated fine visits -/

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set S6 S7

theorem hat_tests_time_meas {X : Type*} [MeasurableSpace X] (g : X → ℝ → ℝ)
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

attribute [local irreducible] signedShiftExt Jhat Qhat

set_option maxHeartbeats 650000 in
/-- The compact suffix hit, with the actual multiplier gate, is
measurable jointly in the hatted and reconstructed configurations. In
particular this gives a measurable majorant with no enlargement. -/
theorem hat_tests_pair_meas {F : Pred} {N : ℕ} (L : Restart N) (χ : ℝ → ℝ)
    (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (hχ : RadialCutoff χ)
    (h : F.Setup L.I.a P Bs T pad Cf cf N) {Λ : ℝ} (hL : L.Ok F Λ)
    (i j : Fin N) (r : ℝ) :
    MeasurableSet {p : Config N × Config N |
      Fine F L false p.2 (fun i j t => ypos F L false p.2 i j t +
        if F.mult L.I.a p.2 i j = 0 then 0 else Qhat F L χ p.1 p.2 i j t)
        1 r (Icc L.I.b L.T') i j} := by
  let Ω := Config N × Config N
  let m (p : Ω) := F.mult L.I.a p.2 i j
  have hN : 0 < N := lt_of_lt_of_le (by decide) h.two
  have hsub : Icc L.I.b L.T' ⊆ Icc L.I.a F.θ := Icc_subset_Icc hL.order hL.stop
  have hwin : Icc F.α F.θ ⊆ Icc 0 F.E.T := Icc_subset_Icc h.ok.start h.ok.stop
  have hJ : Icc L.I.b L.T' ⊆ Icc 0 F.E.T :=
    fun _ ht => hwin ⟨hL.start.trans (hL.order.trans ht.1), ht.2.trans hL.stop⟩
  have hb := hJ (left_mem_Icc.mpr hL.suffix)
  have hJhat : Measurable (fun Zh : Config N => Jhat F L χ Zh) := by
    apply Measurable.of_eval
    intro k
    exact jhat_measurable F L χ h.env hχ (hwin h.mem) hb hN k
  have hm : Measurable m :=
    (xv_mult_meas L.I.a i j P Bs T pad Cf cf h (h.prof.symm ▸ hP)).comp measurable_snd
  let y (p : Ω) (t : ℝ) := ypos F L false p.2 i j t
  let Q (p : Ω) (t : ℝ) := Qhat F L χ p.1 p.2 i j t
  let f (p : Ω) (t : ℝ) := ‖y p t + if m p = 0 then 0 else Q p t‖
  have hfcont (p : Ω) : ContinuousOn (f p) (Icc L.I.b L.T') := by
    have hy : ContinuousOn (y p) (Icc L.I.b L.T') := by
      intro t ht
      exact ((cap_pred_deriv L.I.a p.2 P Bs T pad Cf cf h i j t (hsub ht)).sub
        (cap_pred_deriv L.I.a p.2 P Bs T pad Cf cf h j i t (hsub ht))).continuousAt.continuousWithinAt
    have hq : ContinuousOn (Q p) (Icc L.I.b L.T') := by
      intro t ht
      exact (q_derivative_time L P Bs T pad Cf cf Λ h hL χ p.1 p.2 i j t ht).continuousAt.continuousWithinAt
    unfold f
    split_ifs
    · exact (hy.add continuousOn_const).norm
    · exact (hy.add hq).norm
  have hfmeas (t : ℝ) (ht : t ∈ Icc L.I.b L.T') : Measurable (fun p : Ω => f p t) := by
    have hy : Measurable (fun p : Ω => y p t) := by
      have he : (fun p : Ω => y p t) = fun p =>
          (xvPred (F := F) L.I.a i j (p.2,t) - xvPred (F := F) L.I.a j i (p.2,t)).1 := by
        funext p
        unfold y ypos Step.from' Pred.dz
        rw [xv_pred_eq L.I.a i j (p.2,t) P Bs T pad Cf cf h (hsub ht),
          xv_pred_eq L.I.a j i (p.2,t) P Bs T pad Cf cf h (hsub ht)]
        simp
      rw [he]
      exact (probe_dz_meas L.I.a P Bs T pad Cf cf h i j).comp (measurable_snd.prodMk measurable_const)
    let W := (Config N × (Fin N → Phase)) × ℝ
    let H : Ω → W := fun p => ((p.2,Jhat F L χ p.1),t)
    have hH : Measurable H :=
      ((measurable_snd.prodMk (hJhat.comp measurable_fst)).prodMk measurable_const)
    have hq (i j : Fin N) : Measurable (fun p : Ω => signedShiftExt F L p.2 (Jhat F L χ p.1) i j t) := by
      let f : W → Pos := fun p => signedShiftExt F L p.1.1 p.1.2 i j p.2
      have hf : Measurable f := (signedShiftExt_continuous F L h.env h.ok i j).measurable
      change Measurable (f ∘ H)
      exact hf.comp hH
    have hQ : Measurable (fun p : Ω => Q p t) := by
      have he : (fun p : Ω => Q p t) =
          fun p => signedShiftExt F L p.2 (Jhat F L χ p.1) i j t -
            signedShiftExt F L p.2 (Jhat F L χ p.1) j i t := by
        funext p
        rw [signedShiftExt_eq F L χ _ _ (hJ ht) (hwin h.mem) hb,
          signedShiftExt_eq F L χ _ _ (hJ ht) (hwin h.mem) hb]
        unfold Q Qhat dzQ
        rfl
      rw [he]
      exact (hq i j).sub (hq j i)
    exact (hy.add (Measurable.ite (measurableSet_eq_fun hm measurable_const) measurable_const hQ)).norm
  have htime := hat_tests_time_meas f L.I.b L.T' r hfcont hfmeas
  by_cases hij : i = j
  · simp [Fine, hij]
  · have hspeed : MeasurableSet {p : Ω | scBf N/2 ≤ spd F L false p.2 i j} :=
      measurable_snd (measurableSet_le measurable_const (xv_speed_meas L.I.a i j P Bs T pad Cf cf h).norm)
    have he : {p : Ω |
        Fine F L false p.2 (fun i j t => ypos F L false p.2 i j t +
          if F.mult L.I.a p.2 i j = 0 then 0 else Qhat F L χ p.1 p.2 i j t)
          1 r (Icc L.I.b L.T') i j} =
        {p : Ω | scBf N/2 ≤ spd F L false p.2 i j} ∩
          {p : Ω | ∃ t ∈ Icc L.I.b L.T', f p t ≤ r} := by
      ext p
      simp [Fine,hij,f,y,Q,m]
    rw [he]
    exact hspeed.inter htime

end ChaosF.Proofs
