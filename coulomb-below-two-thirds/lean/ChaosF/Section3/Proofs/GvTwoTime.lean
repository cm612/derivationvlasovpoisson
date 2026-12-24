module

public import ChaosF.Section3.Proofs.GvNearFree
public import ChaosF.Section3.Proofs.MeetProb
public import ChaosF.Section3.Proofs.VisitOne
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # Part F, Section 3: volume bounds for near-free maps (JOB 2)

Part (a): a map `g : Phase → Phase` which is close to the identity (`‖(g z - g z') - (z - z')‖ ≤ ‖z - z'‖/2`) satisfies
`volume (g ⁻¹' S) ≤ C * volume S` for every set `S`, with `C` depending only on the dimension.
The proof transports `Phase` to the sup-norm space `(Fin 3 ⊕ Fin 3 → ℝ)`, where the Hausdorff measure is the Lebesgue measure,
and uses that the inverse of `g` on its range is `2`-Lipschitz. -/

@[expose] public section

open MeasureTheory Set Classical
open scoped ENNReal NNReal

namespace ChaosF.Proofs

open ChaosF

/-- The coordinates of a phase point, as a continuous linear equivalence onto `(Fin 3 ⊕ Fin 3 → ℝ)` (sup norm). -/
noncomputable def gtL : Phase ≃L[ℝ] (Fin 3 ⊕ Fin 3 → ℝ) :=
  ((LinearEquiv.prodCongr (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)) (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ))).trans
    (LinearEquiv.sumArrowLequivProdArrow (Fin 3) (Fin 3) ℝ ℝ).symm).toContinuousLinearEquiv

/-- The coordinate change `gtL` preserves volume. -/
lemma gt_L_measurePreserving : MeasurePreserving (fun z : Phase => gtL z) volume volume := by
  have hc : MeasurePreserving (fun x : Pos => (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)) x) volume volume :=
    PiLp.volume_preserving_ofLp (Fin 3)
  have hp : MeasurePreserving (fun z : Phase => ((WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)) z.1,
      (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)) z.2)) volume volume := by
    rw [Measure.volume_eq_prod]
    exact hc.prod hc
  have hs := volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin 3 ⊕ Fin 3 => ℝ)
  have := hs.comp hp
  convert this using 1
  funext z
  rfl

/-- `gtL` is a measurable embedding. -/
lemma gt_L_emb : MeasurableEmbedding (fun z : Phase => gtL z) :=
  gtL.toHomeomorph.toMeasurableEquiv.measurableEmbedding

/-- The coordinate space carries the Lebesgue measure as its Hausdorff measure. -/
lemma gt_pi_hausdorff : (volume : Measure (Fin 3 ⊕ Fin 3 → ℝ)) =
    Measure.hausdorffMeasure (Fintype.card (Fin 3 ⊕ Fin 3) : ℝ) :=
  hausdorffMeasure_pi_real.symm

/-- **Job 2 (a).** A map close to the identity pulls back every set to a set of volume at most a fixed
multiple of its volume. -/
theorem gt_preimage_vol : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ g : Phase → Phase,
    (∀ z z' : Phase, ‖(g z - g z') - (z - z')‖ ≤ ‖z - z'‖ / 2) → ∀ S : Set Phase,
      volume (g ⁻¹' S) ≤ C * volume S := by
  obtain ⟨Kl, hLl⟩ : ∃ K : NNReal, LipschitzWith K gtL := ⟨_, gtL.toContinuousLinearMap.lipschitz⟩
  obtain ⟨Kl', hLs⟩ : ∃ K : NNReal, LipschitzWith K gtL.symm := ⟨_, gtL.symm.toContinuousLinearMap.lipschitz⟩
  set K : NNReal := Kl * (2 * Kl') with hK
  refine ⟨((K : NNReal) : ℝ≥0∞) ^ (Fintype.card (Fin 3 ⊕ Fin 3) : ℝ), ?_, ?_⟩
  · exact ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.coe_ne_top
  intro g hg S
  have hinj : Function.Injective g := by
    intro z z' hzz
    have h := hg z z'
    rw [hzz, sub_self, zero_sub, norm_neg] at h
    have h0 : ‖z - z'‖ = 0 := by linarith [norm_nonneg (z - z')]
    exact sub_eq_zero.1 (norm_eq_zero.1 h0)
  set h : Phase → Phase := Function.invFun g with hh
  have hleft : ∀ z, h (g z) = z := fun z => Function.leftInverse_invFun hinj z
  have hLipT : ∀ z z' : Phase, ‖z - z'‖ ≤ 2 * ‖g z - g z'‖ := by
    intro z z'
    have h1 := hg z z'
    have h2 : ‖z - z'‖ ≤ ‖g z - g z'‖ + ‖(g z - g z') - (z - z')‖ := by
      have := norm_sub_le (g z - g z') ((g z - g z') - (z - z'))
      rwa [sub_sub_cancel] at this
    linarith
  set T' : Set Phase := S ∩ range g with hT'
  set Y : Set (Fin 3 ⊕ Fin 3 → ℝ) := gtL '' T' with hY
  set F : (Fin 3 ⊕ Fin 3 → ℝ) → (Fin 3 ⊕ Fin 3 → ℝ) := fun x => gtL (h (gtL.symm x)) with hF
  have hFY : LipschitzOnWith K F Y := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨w, hw, rfl⟩ _ ⟨w', hw', rfl⟩
    obtain ⟨z, hz⟩ := hw.2
    obtain ⟨z', hz'⟩ := hw'.2
    have hTwo : dist (h w) (h w') ≤ 2 * dist w w' := by
      rw [dist_eq_norm, dist_eq_norm, ← hz, ← hz', hleft, hleft]
      exact hLipT z z'
    have hb : dist w w' ≤ (Kl' : ℝ) * dist (gtL w) (gtL w') := by
      have := hLs.dist_le_mul (gtL w) (gtL w')
      simpa using this
    have hF1 : F (gtL w) = gtL (h w) := by simp [hF]
    have hF2 : F (gtL w') = gtL (h w') := by simp [hF]
    rw [hF1, hF2]
    calc dist (gtL (h w)) (gtL (h w')) ≤ (Kl : ℝ) * dist (h w) (h w') := hLl.dist_le_mul _ _
      _ ≤ (Kl : ℝ) * (2 * dist w w') := mul_le_mul_of_nonneg_left hTwo (by positivity)
      _ ≤ (Kl : ℝ) * (2 * ((Kl' : ℝ) * dist (gtL w) (gtL w'))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (by norm_num)) (by positivity)
      _ = (K : ℝ) * dist (gtL w) (gtL w') := by rw [hK]; push_cast; ring
  have hA : g ⁻¹' S ⊆ h '' T' := by
    intro z hz
    exact ⟨g z, ⟨hz, ⟨z, rfl⟩⟩, hleft z⟩
  have hFimg : F '' Y = gtL '' (h '' T') := by
    rw [hY, Set.image_image, Set.image_image]
    rfl
  have hpre : gtL ⁻¹' (F '' Y) = h '' T' := by
    rw [hFimg]
    exact Set.preimage_image_eq _ gtL.injective
  have hvolY : volume Y = volume T' := by
    have h1 := (gt_L_measurePreserving.measure_preimage_emb gt_L_emb Y)
    rw [show (fun z : Phase => gtL z) ⁻¹' Y = T' from Set.preimage_image_eq _ gtL.injective] at h1
    exact h1.symm
  have hvolF : volume (F '' Y) = volume (h '' T') := by
    have h1 := (gt_L_measurePreserving.measure_preimage_emb gt_L_emb (F '' Y))
    rw [hpre] at h1
    exact h1.symm
  calc volume (g ⁻¹' S) ≤ volume (h '' T') := measure_mono hA
    _ = volume (F '' Y) := hvolF.symm
    _ ≤ ((K : NNReal) : ℝ≥0∞) ^ (Fintype.card (Fin 3 ⊕ Fin 3) : ℝ) * volume Y := by
        rw [gt_pi_hausdorff]
        exact hFY.hausdorffMeasure_image_le (by positivity)
    _ = ((K : NNReal) : ℝ≥0∞) ^ (Fintype.card (Fin 3 ⊕ Fin 3) : ℝ) * volume T' := by rw [hvolY]
    _ ≤ ((K : NNReal) : ℝ≥0∞) ^ (Fintype.card (Fin 3 ⊕ Fin 3) : ℝ) * volume S :=
        mul_le_mul_of_nonneg_left (measure_mono inter_subset_left) (by positivity)

/-- The constant of `gt_preimage_vol` as a real number. -/
lemma gt_const : ∃ c0 : ℝ, 0 ≤ c0 ∧ ∀ g : Phase → Phase,
    (∀ z z' : Phase, ‖(g z - g z') - (z - z')‖ ≤ ‖z - z'‖ / 2) → ∀ S : Set Phase,
      volume (g ⁻¹' S) ≤ ENNReal.ofReal c0 * volume S := by
  obtain ⟨C, hC, hpre⟩ := gt_preimage_vol
  exact ⟨C.toReal, ENNReal.toReal_nonneg, fun g hg S => by
    rw [ENNReal.ofReal_toReal hC]
    exact hpre g hg S⟩

/-- A map whose two components are close to the identity in the components is close to the identity. -/
lemma gt_antilip_of_comps (g : Phase → Phase)
    (h1 : ∀ z z' : Phase, ‖(g z - g z').1 - (z - z').1‖ ≤ ‖z - z'‖ / 2)
    (h2 : ∀ z z' : Phase, ‖(g z - g z').2 - (z - z').2‖ ≤ ‖z - z'‖ / 2) :
    ∀ z z' : Phase, ‖(g z - g z') - (z - z')‖ ≤ ‖z - z'‖ / 2 := by
  intro z z'
  rw [Prod.norm_def]
  apply max_le
  · have := h1 z z'
    simpa [Prod.fst_sub] using this
  · have := h2 z z'
    simpa [Prod.snd_sub] using this

/-- The components of the difference of a near-free map, against the free flow. -/
lemma gt_comp_bound (G : Phase → Phase) (H C t : ℝ) (hG : NearFree H t C G) (ht : |t| ≤ 3 * H)
    (hH : 0 ≤ H) (hC : 0 ≤ C) (z z' : Phase) :
    ‖(G z - G z').1 - (z - z').1‖ ≤ (3 * H + C * H ^ 2) * ‖z - z'‖ ∧
      ‖(G z - G z').2 - (z - z').2‖ ≤ C * H * ‖z - z'‖ := by
  obtain ⟨h1, h2⟩ := hG z z'
  have hd : 0 ≤ ‖z - z'‖ := norm_nonneg _
  have hs2 : ‖(z - z').2‖ ≤ ‖z - z'‖ := norm_snd_le _
  have e : (G z - G z').1 - (z - z').1 =
      ((G z - G z').1 - ((z - z').1 + t • (z - z').2)) + t • (z - z').2 := by abel
  have k1 : |t| * ‖(z - z').2‖ ≤ 3 * H * ‖z - z'‖ := mul_le_mul ht hs2 (norm_nonneg _) (by positivity)
  constructor
  · rw [e]
    have := norm_add_le ((G z - G z').1 - ((z - z').1 + t • (z - z').2)) (t • (z - z').2)
    rw [gn_smul_norm] at this
    nlinarith [this, h1, k1]
  · exact h2.trans (by nlinarith)

/-- The map `z ↦ ((G₁ z).1, (t₂ - t₁)⁻¹ • ((G₂ z).1 - (G₁ z).1))` is close to the identity. -/
lemma gt_antilip_pair (G₁ G₂ : Phase → Phase) (H C t₁ t₂ D : ℝ) (hC : 0 ≤ C) (hH : 0 ≤ H)
    (h₁ : NearFree H t₁ C G₁) (h₂ : NearFree H t₂ C G₂) (ht₁ : |t₁| ≤ 3 * H)
    (hsm : 3 * H + C * H ^ 2 ≤ 1 / 2) (hD : 100 * C * H ^ 2 ≤ D) (hDt : D ≤ |t₂ - t₁|) (hD0 : 0 < D) :
    ∀ z z' : Phase, ‖(((G₁ z).1, (t₂ - t₁)⁻¹ • ((G₂ z).1 - (G₁ z).1)) : Phase) -
      (((G₁ z').1, (t₂ - t₁)⁻¹ • ((G₂ z').1 - (G₁ z').1)) : Phase) - (z - z')‖ ≤ ‖z - z'‖ / 2 := by
  have hΔ : t₂ - t₁ ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hDt; linarith
  have hdΔ : 0 < |t₂ - t₁| := lt_of_lt_of_le hD0 hDt
  apply gt_antilip_of_comps (fun z => ((G₁ z).1, (t₂ - t₁)⁻¹ • ((G₂ z).1 - (G₁ z).1)))
  · intro z z'
    have hb := (gt_comp_bound G₁ H C t₁ h₁ ht₁ hH hC z z').1
    have hd : 0 ≤ ‖z - z'‖ := norm_nonneg _
    have hsm' : (3 * H + C * H ^ 2) * ‖z - z'‖ ≤ ‖z - z'‖ / 2 := by
      have := mul_le_mul_of_nonneg_right hsm hd
      linarith
    simp only [Prod.fst_sub] at hb ⊢
    linarith
  · intro z z'
    have hd : 0 ≤ ‖z - z'‖ := norm_nonneg _
    set u := (z - z').2 with hu
    set X : Pos := ((G₂ z - G₂ z').1 - ((z - z').1 + t₂ • u)) - ((G₁ z - G₁ z').1 - ((z - z').1 + t₁ • u))
      with hX
    have hA : (G₂ z).1 - (G₁ z).1 - ((G₂ z').1 - (G₁ z').1) = (t₂ - t₁) • u + X := by
      simp only [hX, Prod.fst_sub]
      rw [sub_smul]
      abel
    have hL : ((((G₁ z).1, (t₂ - t₁)⁻¹ • ((G₂ z).1 - (G₁ z).1)) : Phase) -
        (((G₁ z').1, (t₂ - t₁)⁻¹ • ((G₂ z').1 - (G₁ z').1)) : Phase)).2 - u = (t₂ - t₁)⁻¹ • X := by
      simp only [Prod.snd_sub]
      rw [← smul_sub, hA, smul_add, inv_smul_smul₀ hΔ]
      abel
    rw [hL, norm_smul, Real.norm_eq_abs, abs_inv]
    have hE1 := (h₁ z z').1
    have hE2 := (h₂ z z').1
    have hXn : ‖X‖ ≤ 2 * (C * H ^ 2 * ‖z - z'‖) := by
      have := norm_sub_le ((G₂ z - G₂ z').1 - ((z - z').1 + t₂ • u))
        ((G₁ z - G₁ z').1 - ((z - z').1 + t₁ • u))
      have e2 : ‖(G₂ z - G₂ z').1 - ((z - z').1 + t₂ • u)‖ ≤ C * H ^ 2 * ‖z - z'‖ := hE2
      have e1 : ‖(G₁ z - G₁ z').1 - ((z - z').1 + t₁ • u)‖ ≤ C * H ^ 2 * ‖z - z'‖ := hE1
      linarith
    have hCH : 0 ≤ C * H ^ 2 := by positivity
    have hmain : |t₂ - t₁|⁻¹ * ‖X‖ ≤ ‖z - z'‖ / 2 := by
      rw [inv_mul_le_iff₀ hdΔ]
      nlinarith
    exact hmain

/-- A slab `{(p, w) : ‖p - a₁‖ ≤ B₁, ‖p + Δ w - a₂‖ ≤ B₂}` has volume at most the product of the two ball volumes. -/
lemma gt_slab_vol (a₁ a₂ : Pos) (Δ B₁ B₂ : ℝ) (hΔ : Δ ≠ 0) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) :
    volume {x : Phase | ‖x.1 - a₁‖ ≤ B₁ ∧ ‖x.1 + Δ • x.2 - a₂‖ ≤ B₂} ≤
      ENNReal.ofReal (sp_C0 * B₁ ^ 3) * ENNReal.ofReal (sp_C0 * (B₂ / |Δ|) ^ 3) := by
  set S : Set Phase := {x : Phase | ‖x.1 - a₁‖ ≤ B₁ ∧ ‖x.1 + Δ • x.2 - a₂‖ ≤ B₂} with hS
  have c1 : IsClosed {x : Phase | ‖x.1 - a₁‖ ≤ B₁} := isClosed_le (by fun_prop) continuous_const
  have c2 : IsClosed {x : Phase | ‖x.1 + Δ • x.2 - a₂‖ ≤ B₂} := isClosed_le (by fun_prop) continuous_const
  have hmeas : MeasurableSet S := (c1.inter c2).measurableSet
  have hΔpos : 0 < |Δ| := abs_pos.2 hΔ
  rw [Measure.volume_eq_prod, Measure.prod_apply hmeas]
  calc ∫⁻ p, volume (Prod.mk p ⁻¹' S) ∂volume
      ≤ ∫⁻ p, (Metric.closedBall a₁ B₁).indicator
          (fun _ => ENNReal.ofReal (sp_C0 * (B₂ / |Δ|) ^ 3)) p ∂volume := by
        apply lintegral_mono
        intro p
        dsimp only
        by_cases hp : p ∈ Metric.closedBall a₁ B₁
        · rw [Set.indicator_of_mem hp]
          have hsub : Prod.mk p ⁻¹' S ⊆ Metric.closedBall (Δ⁻¹ • (a₂ - p)) (B₂ / |Δ|) := by
            intro w hw
            have hw2 : ‖p + Δ • w - a₂‖ ≤ B₂ := hw.2
            rw [Metric.mem_closedBall, dist_eq_norm, le_div_iff₀ hΔpos]
            have e2 : Δ • (w - Δ⁻¹ • (a₂ - p)) = p + Δ • w - a₂ := by
              rw [smul_sub, smul_smul, mul_inv_cancel₀ hΔ, one_smul]
              abel
            have hn : ‖Δ • (w - Δ⁻¹ • (a₂ - p))‖ = |Δ| * ‖w - Δ⁻¹ • (a₂ - p)‖ := by
              rw [norm_smul, Real.norm_eq_abs]
            rw [e2] at hn
            rw [mul_comm]
            linarith
          calc volume (Prod.mk p ⁻¹' S) ≤ volume (Metric.closedBall (Δ⁻¹ • (a₂ - p)) (B₂ / |Δ|)) :=
                measure_mono hsub
            _ = ENNReal.ofReal (sp_C0 * (B₂ / |Δ|) ^ 3) := vp_vol_ball _ _ (by positivity)
        · have hempty : Prod.mk p ⁻¹' S = ∅ := by
            apply Set.eq_empty_iff_forall_notMem.2
            intro w hw
            apply hp
            have hw1 : ‖p - a₁‖ ≤ B₁ := hw.1
            rw [Metric.mem_closedBall, dist_eq_norm]
            exact hw1
          rw [Set.indicator_of_notMem hp, hempty, measure_empty]
    _ = volume (Metric.closedBall a₁ B₁) * ENNReal.ofReal (sp_C0 * (B₂ / |Δ|) ^ 3) := by
        rw [lintegral_indicator_const measurableSet_closedBall, mul_comm]
    _ = ENNReal.ofReal (sp_C0 * B₁ ^ 3) * ENNReal.ofReal (sp_C0 * (B₂ / |Δ|) ^ 3) := by
        rw [vp_vol_ball a₁ B₁ hB₁]

/-- **Job 2 (b), `gt_pos_pos`.** Two visits at positions: the volume of the set of marks whose positions at two times,
`(G₁ z).1` near `a₁` and `(G₂ z).1` near `a₂`, are within `B₁`, `B₂`, is at most `C' B₁³ B₂³ / |t₁ - t₂|³`.
Hypotheses: `H ≤ 1/7` (through `3H + CH² ≤ 1/2`), `|tᵢ| ≤ 3H`, `100 C H² ≤ D ≤ |t₁ - t₂|`. -/
theorem gt_pos_pos : ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (G₁ G₂ : Phase → Phase) (H C D t₁ t₂ : ℝ), 0 ≤ C → 0 ≤ H →
    NearFree H t₁ C G₁ → NearFree H t₂ C G₂ → |t₁| ≤ 3 * H → |t₂| ≤ 3 * H →
    3 * H + C * H ^ 2 ≤ 1 / 2 → 100 * C * H ^ 2 ≤ D → D ≤ |t₁ - t₂| → 0 < D →
    ∀ a₁ a₂ : Pos, ∀ B₁ B₂ : ℝ, 0 ≤ B₁ → 0 ≤ B₂ →
      volume {z : Phase | ‖(G₁ z).1 - a₁‖ ≤ B₁ ∧ ‖(G₂ z).1 - a₂‖ ≤ B₂} ≤
        ENNReal.ofReal (C' * B₁ ^ 3 * B₂ ^ 3 / |t₁ - t₂| ^ 3) := by
  obtain ⟨c0, hc0, hpre⟩ := gt_const
  refine ⟨c0 * sp_C0 ^ 2, by positivity, ?_⟩
  intro G₁ G₂ H C D t₁ t₂ hC hH h₁ h₂ ht₁ ht₂ hsm hD hDt hD0 a₁ a₂ B₁ B₂ hB₁ hB₂
  have hΔ : t₂ - t₁ ≠ 0 := by
    intro h0
    have h1 : t₁ - t₂ = 0 := by linarith
    rw [h1, abs_zero] at hDt
    linarith
  set gB : Phase → Phase := fun z => ((G₁ z).1, (t₂ - t₁)⁻¹ • ((G₂ z).1 - (G₁ z).1)) with hgB
  have hanti := gt_antilip_pair G₁ G₂ H C t₁ t₂ D hC hH h₁ h₂ ht₁ hsm hD
    (by rw [abs_sub_comm]; exact hDt) hD0
  have hS := hpre gB hanti {x : Phase | ‖x.1 - a₁‖ ≤ B₁ ∧ ‖x.1 + (t₂ - t₁) • x.2 - a₂‖ ≤ B₂}
  have hsub : {z : Phase | ‖(G₁ z).1 - a₁‖ ≤ B₁ ∧ ‖(G₂ z).1 - a₂‖ ≤ B₂} ⊆
      gB ⁻¹' {x : Phase | ‖x.1 - a₁‖ ≤ B₁ ∧ ‖x.1 + (t₂ - t₁) • x.2 - a₂‖ ≤ B₂} := by
    intro z hz
    have e : (G₁ z).1 + (t₂ - t₁) • ((t₂ - t₁)⁻¹ • ((G₂ z).1 - (G₁ z).1)) = (G₂ z).1 := by
      rw [smul_inv_smul₀ hΔ]
      abel
    show ‖(gB z).1 - a₁‖ ≤ B₁ ∧ ‖(gB z).1 + (t₂ - t₁) • (gB z).2 - a₂‖ ≤ B₂
    refine ⟨hz.1, ?_⟩
    have hgB1 : (gB z).1 = (G₁ z).1 := rfl
    have hgB2 : (gB z).2 = (t₂ - t₁)⁻¹ • ((G₂ z).1 - (G₁ z).1) := rfl
    rw [hgB1, hgB2, e]
    exact hz.2
  have hslab := gt_slab_vol a₁ a₂ (t₂ - t₁) B₁ B₂ hΔ hB₁ hB₂
  calc volume {z : Phase | ‖(G₁ z).1 - a₁‖ ≤ B₁ ∧ ‖(G₂ z).1 - a₂‖ ≤ B₂}
      ≤ volume (gB ⁻¹' {x : Phase | ‖x.1 - a₁‖ ≤ B₁ ∧ ‖x.1 + (t₂ - t₁) • x.2 - a₂‖ ≤ B₂}) :=
        measure_mono hsub
    _ ≤ ENNReal.ofReal c0 * volume {x : Phase | ‖x.1 - a₁‖ ≤ B₁ ∧ ‖x.1 + (t₂ - t₁) • x.2 - a₂‖ ≤ B₂} := hS
    _ ≤ ENNReal.ofReal c0 * (ENNReal.ofReal (sp_C0 * B₁ ^ 3) * ENNReal.ofReal (sp_C0 * (B₂ / |t₂ - t₁|) ^ 3)) :=
        mul_le_mul_of_nonneg_left hslab (by simp)
    _ = ENNReal.ofReal (c0 * sp_C0 ^ 2 * B₁ ^ 3 * B₂ ^ 3 / |t₁ - t₂| ^ 3) := by
        rw [← ENNReal.ofReal_mul (mul_nonneg sp_C0_nonneg (pow_nonneg hB₁ 3)), ← ENNReal.ofReal_mul hc0]
        congr 1
        rw [abs_sub_comm t₁ t₂]
        ring

/-- **Job 2 (c), `gt_vel_pos`.** The velocity of one mark at one time and the position of another at another time. -/
theorem gt_vel_pos : ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (G₁ G₂ : Phase → Phase) (H C t₁ t₂ : ℝ), 0 ≤ C → 0 ≤ H →
    NearFree H t₁ C G₁ → NearFree H t₂ C G₂ → |t₂| ≤ 3 * H →
    3 * H + C * H ^ 2 ≤ 1 / 2 → C * H ≤ 1 / 2 →
    ∀ a₁ a₂ : Pos, ∀ U₁ B₂ : ℝ, 0 ≤ U₁ → 0 ≤ B₂ →
      volume {z : Phase | ‖(G₁ z).2 - a₁‖ ≤ U₁ ∧ ‖(G₂ z).1 - a₂‖ ≤ B₂} ≤
        ENNReal.ofReal (C' * U₁ ^ 3 * B₂ ^ 3) := by
  obtain ⟨c0, hc0, hpre⟩ := gt_const
  refine ⟨c0 * sp_C0 ^ 2, by positivity, ?_⟩
  intro G₁ G₂ H C t₁ t₂ hC hH h₁ h₂ ht₂ hsm hCH a₁ a₂ U₁ B₂ hU₁ hB₂
  set gc : Phase → Phase := fun z => ((G₂ z).1, (G₁ z).2) with hgc
  have hanti : ∀ z z' : Phase, ‖(gc z - gc z') - (z - z')‖ ≤ ‖z - z'‖ / 2 := by
    apply gt_antilip_of_comps gc
    · intro z z'
      have hb := (gt_comp_bound G₂ H C t₂ h₂ ht₂ hH hC z z').1
      have hd : 0 ≤ ‖z - z'‖ := norm_nonneg _
      have hsm' : (3 * H + C * H ^ 2) * ‖z - z'‖ ≤ ‖z - z'‖ / 2 := by
        have := mul_le_mul_of_nonneg_right hsm hd
        linarith
      simp only [hgc, Prod.fst_sub] at hb ⊢
      linarith
    · intro z z'
      have hb := (h₁ z z').2
      have hd : 0 ≤ ‖z - z'‖ := norm_nonneg _
      have hCH' := mul_le_mul_of_nonneg_right hCH hd
      simp only [hgc, Prod.snd_sub] at hb ⊢
      linarith
  have hS := hpre gc hanti (Metric.closedBall a₂ B₂ ×ˢ Metric.closedBall a₁ U₁)
  have hsub : {z : Phase | ‖(G₁ z).2 - a₁‖ ≤ U₁ ∧ ‖(G₂ z).1 - a₂‖ ≤ B₂} ⊆
      gc ⁻¹' (Metric.closedBall a₂ B₂ ×ˢ Metric.closedBall a₁ U₁) := by
    intro z hz
    exact ⟨by rw [Metric.mem_closedBall, dist_eq_norm]; exact hz.2,
      by rw [Metric.mem_closedBall, dist_eq_norm]; exact hz.1⟩
  have hbox := sp_vol_box ((a₂, a₁) : Phase) B₂ U₁ hB₂ hU₁
  calc volume {z : Phase | ‖(G₁ z).2 - a₁‖ ≤ U₁ ∧ ‖(G₂ z).1 - a₂‖ ≤ B₂}
      ≤ volume (gc ⁻¹' (Metric.closedBall a₂ B₂ ×ˢ Metric.closedBall a₁ U₁)) := measure_mono hsub
    _ ≤ ENNReal.ofReal c0 * volume (Metric.closedBall a₂ B₂ ×ˢ Metric.closedBall a₁ U₁) := hS
    _ = ENNReal.ofReal c0 * (ENNReal.ofReal (sp_C0 * B₂ ^ 3) * ENNReal.ofReal (sp_C0 * U₁ ^ 3)) := by
        rw [hbox]
    _ = ENNReal.ofReal (c0 * sp_C0 ^ 2 * U₁ ^ 3 * B₂ ^ 3) := by
        rw [← ENNReal.ofReal_mul (mul_nonneg sp_C0_nonneg (pow_nonneg hB₂ 3)),
          ← ENNReal.ofReal_mul hc0]
        congr 1
        ring

/-- **Job 2 (d), `gt_one`.** A single near-free map: the marks whose position is near `a₁` and velocity near `a₂`
form a set of volume at most `C' B³ U³`. -/
theorem gt_one : ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (G : Phase → Phase) (H C t : ℝ), 0 ≤ C → 0 ≤ H →
    NearFree H t C G → |t| ≤ 3 * H → 3 * H + C * H ^ 2 ≤ 1 / 2 → C * H ≤ 1 / 2 →
    ∀ a₁ a₂ : Pos, ∀ B U : ℝ, 0 ≤ B → 0 ≤ U →
      volume {z : Phase | ‖(G z).1 - a₁‖ ≤ B ∧ ‖(G z).2 - a₂‖ ≤ U} ≤
        ENNReal.ofReal (C' * B ^ 3 * U ^ 3) := by
  obtain ⟨c0, hc0, hpre⟩ := gt_const
  refine ⟨c0 * sp_C0 ^ 2, mul_nonneg hc0 (sq_nonneg _), ?_⟩
  intro G H C t hC hH hG ht hsm hCH a₁ a₂ B U hB hU
  have h1 : ∀ z z' : Phase, ‖(G z - G z').1 - (z - z').1‖ ≤ ‖z - z'‖ / 2 := by
    intro z z'
    have hb := (gt_comp_bound G H C t hG ht hH hC z z').1
    have hd := norm_nonneg (z - z')
    have := mul_le_mul_of_nonneg_right hsm hd
    linarith
  have h2 : ∀ z z' : Phase, ‖(G z - G z').2 - (z - z').2‖ ≤ ‖z - z'‖ / 2 := by
    intro z z'
    have hb := (gt_comp_bound G H C t hG ht hH hC z z').2
    have hd := norm_nonneg (z - z')
    have := mul_le_mul_of_nonneg_right hCH hd
    linarith
  have hanti := gt_antilip_of_comps G h1 h2
  have hS := hpre G hanti (Metric.closedBall a₁ B ×ˢ Metric.closedBall a₂ U)
  have hsub : {z : Phase | ‖(G z).1 - a₁‖ ≤ B ∧ ‖(G z).2 - a₂‖ ≤ U} ⊆
      G ⁻¹' (Metric.closedBall a₁ B ×ˢ Metric.closedBall a₂ U) := by
    intro z hz
    exact ⟨by rw [Metric.mem_closedBall, dist_eq_norm]; exact hz.1,
      by rw [Metric.mem_closedBall, dist_eq_norm]; exact hz.2⟩
  have hbox := sp_vol_box ((a₁, a₂) : Phase) B U hB hU
  calc volume {z : Phase | ‖(G z).1 - a₁‖ ≤ B ∧ ‖(G z).2 - a₂‖ ≤ U}
      ≤ volume (G ⁻¹' (Metric.closedBall a₁ B ×ˢ Metric.closedBall a₂ U)) := measure_mono hsub
    _ ≤ ENNReal.ofReal c0 * volume (Metric.closedBall a₁ B ×ˢ Metric.closedBall a₂ U) := hS
    _ = ENNReal.ofReal c0 * (ENNReal.ofReal (sp_C0 * B ^ 3) * ENNReal.ofReal (sp_C0 * U ^ 3)) := by
        rw [hbox]
    _ = ENNReal.ofReal (c0 * sp_C0 ^ 2 * B ^ 3 * U ^ 3) := by
        rw [← ENNReal.ofReal_mul (mul_nonneg sp_C0_nonneg (pow_nonneg hB 3)),
          ← ENNReal.ofReal_mul hc0]
        congr 1
        ring

end ChaosF.Proofs

end
