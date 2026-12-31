module

public import RieszChaos.ProofsB.Cut.MixEnvelope
public import RieszChaos.ProofsB.Cut.PathField
public import RieszChaos.ProofsB.M3.RowMass
public import RieszChaos.ProofsB.VarSup.EncounterVolume

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory RieszChaos.Proofs
open scoped ENNReal

/-- Slice domination on the full time strip used by the transported shell. -/
theorem cut_mix_profile_envelope (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) :
    ∃ (C : ℝ) (ν : Measure Pos), 0 ≤ C ∧ IsFiniteMeasure ν ∧
      ν ≤ ENNReal.ofReal C • (volume : Measure Pos) ∧
      ∀ N, 1 ≤ N → ∀ t ∈ profileTimeInterval D.T, vlasovMeasure (D.F N) t ≤ volume.prod ν := by
  obtain ⟨C,hC,H⟩ := cut_mix_density_decay D hm 8
  let ν := (volume : Measure Pos).withDensity (cut_chart_weight C)
  let _ : IsFiniteMeasure ν := cut_chart_weight_finite C
  refine ⟨C,ν,hC,inferInstance,?_,?_⟩
  · rw [← withDensity_const]
    exact withDensity_mono (ae_of_all _ (cut_chart_weight_bound hC))
  intro N hN t ht
  refine cut_forest_envelope (D.meas N hN t ht) (cut_chart_weight_meas C) ?_
  intro z
  apply ENNReal.ofReal_le_ofReal
  have hn : ‖velocity z‖ ≤ ‖z‖ := norm_snd_le z
  have hpol : (1+‖velocity z‖^2)^4 ≤ (1+‖z‖)^8 := by
    rw [show (8:ℕ) = 2*4 by norm_num, pow_mul]
    have hh := pow_le_pow_left₀ (norm_nonneg (velocity z)) hn 2
    exact pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg z]) 4
  have hpos : 0 < 1+‖velocity z‖^2 := by positivity
  change D.F N t z ≤ C * (1+‖velocity z‖^2)^(-4:ℝ)
  rw [show (-4:ℝ) = -((4:ℕ):ℝ) by norm_num,Real.rpow_neg hpos.le,
    Real.rpow_natCast,← div_eq_mul_inv]
  exact (le_div_iff₀ (pow_pos hpos _)).2
    ((mul_le_mul_of_nonneg_left hpol (H N t ht z).1).trans (H N t ht z).2)

/-- A transported mixture mark visits a ball with its spatial-volume bound. -/
theorem cut_mix_one_radius (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (hpush : ∀ N, 1 ≤ N → ∀ s ∈ profileTimeInterval D.T, ∀ t ∈ profileTimeInterval D.T,
      MeasurePreserving (D.flow.Φ t s) (vlasovMeasure (D.F N) s) (vlasovMeasure (D.F N) t)) :
    ∃ M ≥ 0, ∀ N, 1 ≤ N → ∀ s ∈ profileTimeInterval D.T, ∀ t ∈ profileTimeInterval D.T,
      ∀ (x : Pos) (b : ℝ), 0 < b →
        vlasovMeasure (D.F N) s {z : Phase | ‖position (D.flow.Φ t s z)-x‖ ≤ b} ≤
          ENNReal.ofReal (M*b^3) := by
  obtain ⟨C,ν,hC,hν,hνv,H⟩ := cut_mix_profile_envelope D hm
  let _ := hν
  have hνf : ν univ ≠ ⊤ := measure_ne_top _ _
  refine ⟨varSupW*(ν univ).toReal,by positivity [varSupW_pos],?_⟩
  intro N hN s hs t ht x b hb
  have hpres := hpush N hN s hs t ht
  let K := Metric.closedBall x b
  have hK : MeasurableSet K := measurableSet_closedBall
  have hKu : MeasurableSet (K ×ˢ (univ : Set Pos)) := hK.prod MeasurableSet.univ
  have he : {z : Phase | ‖position (D.flow.Φ t s z)-x‖ ≤ b} =
      (D.flow.Φ t s) ⁻¹' (K ×ˢ (univ : Set Pos)) := by
    ext z
    simp [K,Metric.mem_closedBall,dist_eq_norm,position]
  rw [he, ← Measure.map_apply hpres.measurable hKu,hpres.map_eq]
  refine (H N hN t ht _).trans_eq ?_
  rw [Measure.prod_prod,varSup_volume_closedBall x hb.le,← ENNReal.ofReal_toReal hνf,
    ← ENNReal.ofReal_mul (by positivity [varSupW_pos])]
  rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
  congr 1
  ring

theorem cut_mix_two_radius (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (hpush : ∀ N, 1 ≤ N → ∀ s ∈ profileTimeInterval D.T, ∀ t ∈ profileTimeInterval D.T,
      MeasurePreserving (D.flow.Φ t s) (vlasovMeasure (D.F N) s) (vlasovMeasure (D.F N) t)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ u₀ : ℝ, 0 < u₀ ∧ u₀ ≤ 1 ∧
      ∀ N, 1 ≤ N → ∀ s ∈ profileTimeInterval D.T, ∀ u : ℝ, 0 ≤ u → u ≤ u₀ → s + u ∈ profileTimeInterval D.T →
        ∀ a b : ℝ, 0 < a → 0 < b → ∀ ζ x₁ : Pos,
          vlasovMeasure (D.F N) s {w : Phase |
              ‖position w - ζ‖ ≤ a ∧ ‖position (D.flow.Φ (s + u) s w) - x₁‖ ≤ b} ≤
            ENNReal.ofReal (C * visitBound2 a b u) := by
  obtain ⟨L,hL0,hL'⟩ := (cut_path_trial D).field_boundedLipschitz.lipschitz
  have hL (t : ℝ) (ht : t ∈ profileTimeInterval D.T) (x y : Pos) :
      ‖rieszField D.α D.g t x-rieszField D.α D.g t y‖ ≤ L*‖x-y‖ := by
    simpa [position,phaseDist_same_vel] using hL' t ht ((x,(0:Pos)):Phase) ((y,(0:Pos)):Phase)
  have hTaylor : ∀ r ∈ profileTimeInterval D.T, ∀ r' ∈ profileTimeInterval D.T,
      L*|r'-r|^2 ≤ 1 → ∀ x v₁ v₂ : Pos,
        ‖position (D.flow.Φ r' r (x,v₁)) - position (D.flow.Φ r' r (x,v₂)) -
          (r'-r) • (v₁-v₂)‖ ≤ (L/2)*|r'-r|^3*‖v₁-v₂‖ := by
    intro r hr r' hr' hl x v₁ v₂
    rcases le_total r r' with h | h
    · have ha : |r'-r| = r'-r := abs_of_nonneg (sub_nonneg.mpr h)
      simpa only [ha] using trajectory_position_taylor_forward_aux D.frame L hL0 hL
        hr hr' h x v₁ v₂ (by simpa only [ha] using hl)
    · have ha : |r'-r| = r-r' := by rw [abs_of_nonpos (sub_nonpos.mpr h)]; ring
      simpa only [ha] using trajectory_position_taylor_backward_aux D.frame L hL0 hL
        hr hr' h x v₁ v₂ (by simpa only [ha] using hl)
  obtain ⟨C1,hC10,hC1⟩ := cut_mix_one_radius D hm hpush
  obtain ⟨M,hM0,hM⟩ := cut_mix_density_decay D hm 0
  have hμ (N : ℕ) (t : ℝ) (hN : 1 ≤ N) (ht : t ∈ profileTimeInterval D.T) :
      vlasovMeasure (D.F N) t ≤ ENNReal.ofReal M • (volume : Measure Phase) := by
    unfold vlasovMeasure
    rw [← withDensity_const]
    apply withDensity_mono
    exact ae_of_all _ fun z => ENNReal.ofReal_le_ofReal
      (by simpa only [pow_zero,mul_one] using (hM N t ht z).2)
  set V : ℝ := ((volume : Measure Pos) (Metric.ball (0 : Pos) 1)).toReal with hVdef
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  set K : ℝ := C1 + M * (64 * V ^ 2) with hKdef
  have hK0 : 0 ≤ K := by positivity
  have hK1 : ∀ p : ℝ, 0 ≤ p → C1 * p ≤ K * p := fun p hp =>
    mul_le_mul_of_nonneg_right (by rw [hKdef]; nlinarith [mul_nonneg hM0 (sq_nonneg V)]) hp
  set u₀ : ℝ := 1 / (L + 1) with hu₀def
  have hu₀pos : 0 < u₀ := by positivity
  have hu₀le : u₀ ≤ 1 := by
    rw [hu₀def, div_le_one (by linarith)]; linarith
  have hLu₀ : L * u₀ ^ 2 ≤ 1 := by
    rw [hu₀def, div_pow, one_pow, ← mul_div_assoc, div_le_one (by positivity)]
    nlinarith
  refine ⟨K, hK0, u₀, hu₀pos, hu₀le, fun N hN s hs u hu0 hu hsu a b ha hb ζ x₁ => ?_⟩
  have hLu : L * |s + u - s| ^ 2 ≤ 1 := by
    rw [add_sub_cancel_left, abs_of_nonneg hu0]
    have h1 : u ^ 2 ≤ u₀ ^ 2 := pow_le_pow_left₀ hu0 hu 2
    nlinarith
  -- the first constraint alone, at time `s`
  have hfirst : vlasovMeasure (D.F N) s {w : Phase | ‖position w - ζ‖ ≤ a} ≤
      ENNReal.ofReal (C1 * a ^ 3) := by
    have := hC1 N hN s hs s hs ζ a ha
    simpa [D.frame.characteristics.identity s hs] using this
  have hsub1 : {w : Phase |
      ‖position w - ζ‖ ≤ a ∧ ‖position (D.flow.Φ (s + u) s w) - x₁‖ ≤ b} ⊆
      {w : Phase | ‖position w - ζ‖ ≤ a} := fun w hw => hw.1
  have hsecond : vlasovMeasure (D.F N) s {w : Phase |
      ‖position w - ζ‖ ≤ a ∧ ‖position (D.flow.Φ (s + u) s w) - x₁‖ ≤ b} ≤
      ENNReal.ofReal (C1 * b ^ 3) := by
    refine le_trans (measure_mono ?_) (hC1 N hN s hs (s + u) hsu x₁ b hb)
    intro w hw; exact hw.2
  have hbound1 : vlasovMeasure (D.F N) s {w : Phase |
      ‖position w - ζ‖ ≤ a ∧ ‖position (D.flow.Φ (s + u) s w) - x₁‖ ≤ b} ≤
      ENNReal.ofReal (K * a ^ 3) :=
    (measure_mono hsub1).trans hfirst |>.trans (ENNReal.ofReal_le_ofReal (hK1 _ (by positivity)))
  have hbound2 : vlasovMeasure (D.F N) s {w : Phase |
      ‖position w - ζ‖ ≤ a ∧ ‖position (D.flow.Φ (s + u) s w) - x₁‖ ≤ b} ≤
      ENNReal.ofReal (K * b ^ 3) :=
    hsecond.trans (ENNReal.ofReal_le_ofReal (hK1 _ (by positivity)))
  rcases eq_or_lt_of_le hu0 with hu00 | hupos
  · -- `u = 0`: the bound is `min (a³) (b³)`
    subst hu00
    have hvb : visitBound2 a b 0 = min (a ^ 3) (b ^ 3) := by
      unfold visitBound2; simp
    rw [hvb]
    exact shl_le_min2 (by simpa [add_zero] using hbound1) (by simpa [add_zero] using hbound2)
  · -- `u > 0`: the three bounds
    have hvb : visitBound2 a b u = min (a ^ 3) (min (b ^ 3) (a ^ 3 * b ^ 3 / u ^ 3)) := by
      unfold visitBound2; rw [if_neg hupos.ne']
    rw [hvb]
    have hEmeas : MeasurableSet {w : Phase |
        ‖position w - ζ‖ ≤ a ∧ ‖position (D.flow.Φ (s + u) s w) - x₁‖ ≤ b} := by
      have hc : Continuous (fun w : Phase => D.flow.Φ (s + u) s w) :=
        flow_two_time_continuous D.frame hs hsu
      have h1 : Measurable (fun w : Phase => ‖position w - ζ‖) :=
        (continuous_norm.comp (continuous_fst.sub continuous_const)).measurable
      have h2 : Measurable (fun w : Phase => ‖position (D.flow.Φ (s + u) s w) - x₁‖) :=
        (continuous_norm.comp ((continuous_fst.comp hc).sub continuous_const)).measurable
      exact (measurableSet_le h1 measurable_const).inter (measurableSet_le h2 measurable_const)
    have hleb := shl_leb_two_radius D.frame hL0 hTaylor hs hsu
      (by intro h; linarith [h, hupos]) hLu ha hb ζ x₁
    have hab : |s + u - s| = u := by rw [add_sub_cancel_left, abs_of_nonneg hu0]
    have hV : (volume : Measure Phase) {w : Phase |
        ‖position w - ζ‖ ≤ a ∧ ‖position (D.flow.Φ (s + u) s w) - x₁‖ ≤ b} ≤
        ENNReal.ofReal (64 * V ^ 2 * (a ^ 3 * b ^ 3 / u ^ 3)) := by
      have h := hleb
      rw [hab] at h
      exact h
    have hthird : vlasovMeasure (D.F N) s {w : Phase |
        ‖position w - ζ‖ ≤ a ∧ ‖position (D.flow.Φ (s + u) s w) - x₁‖ ≤ b} ≤
        ENNReal.ofReal (K * (a ^ 3 * b ^ 3 / u ^ 3)) := by
      have ht : 0 ≤ a ^ 3 * b ^ 3 / u ^ 3 := by positivity
      have hX : 0 ≤ M * (64 * V ^ 2 * (a ^ 3 * b ^ 3 / u ^ 3)) := by positivity
      calc vlasovMeasure (D.F N) s {w : Phase |
              ‖position w - ζ‖ ≤ a ∧ ‖position (D.flow.Φ (s + u) s w) - x₁‖ ≤ b}
          ≤ ENNReal.ofReal M * (volume : Measure Phase) {w : Phase |
              ‖position w - ζ‖ ≤ a ∧ ‖position (D.flow.Φ (s + u) s w) - x₁‖ ≤ b} :=
            (hμ N s hN hs _).trans_eq (by rw [Measure.smul_apply]; rfl)
        _ ≤ ENNReal.ofReal M * ENNReal.ofReal (64 * V ^ 2 * (a ^ 3 * b ^ 3 / u ^ 3)) :=
            by gcongr
        _ = ENNReal.ofReal (M * (64 * V ^ 2 * (a ^ 3 * b ^ 3 / u ^ 3))) :=
            (ENNReal.ofReal_mul hM0).symm
        _ ≤ ENNReal.ofReal (K * (a ^ 3 * b ^ 3 / u ^ 3)) := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [hKdef]
            nlinarith [mul_nonneg hC10 ht]
    exact shl_le_min3 hbound1 hbound2 hthird

end RieszChaos.ProofsB
