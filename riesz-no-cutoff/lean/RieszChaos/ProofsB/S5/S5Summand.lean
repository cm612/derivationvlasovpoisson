module

public import RieszChaos.ProofsB.S5.S5Majorant

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

namespace RieszChaos

/-! ## Integrated one-summand difference -/

/-- Difference of the scaled velocity summand due to one pair of input paths
against the independent paths, bounded by `9 C_1 H ε`. -/
lemma scaledVelocitySummand_diff_le
    {α : ℝ} {χ : ℝ → ℝ} {row : ScalesRow} {N : ℕ} {lval : ℝ}
    {Φ : ℝ → ℝ → Phase → Phase}
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) < 1) (hN : 1 ≤ N)
    (hlval : lval = signB row N ∨ lval = signBPrime row N)
    (hlh : lval ≤ signH row N)
    (hQ : PredictionScaledForceDerivInput α χ row N lval 1)
    {s : ℝ} {γ₁ γ₂ : ℝ → Phase → Phase} {w₀ : Phase × Phase} {ε u : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) (signH row N))
    (hε0 : 0 ≤ ε)
    (hε : signBPrime row N * ε * (predictionP row + 1) ≤ lval / 2)
    (hclose : ∀ r ∈ Set.Icc (0 : ℝ) (signH row N),
      ‖scaledRelativePath (signBPrime row N) (signH row N) γ₁ γ₂ r w₀ -
        scaledRelativePath (signBPrime row N) (signH row N)
          (fun r z => independentPath Φ s r z)
          (fun r z => independentPath Φ s r z) r w₀‖ ≤ ε)
    (hcont_act : ContinuousOn
      (fun r : ℝ => scaledRelativePath (signBPrime row N) (signH row N) γ₁ γ₂ r w₀)
      (Set.Icc (0 : ℝ) (signH row N)))
    (hcont_ind : ContinuousOn
      (fun r : ℝ => scaledRelativePath (signBPrime row N) (signH row N)
        (fun r z => independentPath Φ s r z)
        (fun r z => independentPath Φ s r z) r w₀)
      (Set.Icc (0 : ℝ) (signH row N)))
    (hMcont : ContinuousOn
      (fun r : ℝ => predictionMAt row N lval Φ s r
        (unscalePhase (signBPrime row N) (signH row N) w₀.1)
        (unscalePhase (signBPrime row N) (signH row N) w₀.2))
      (Set.Icc (0 : ℝ) (signH row N))) :
    ‖scaledVelocitySummand α χ row N lval (signBPrime row N) (signH row N)
          γ₁ γ₂ u w₀ -
        scaledVelocitySummand α χ row N lval (signBPrime row N) (signH row N)
          (fun r z => independentPath Φ s r z)
          (fun r z => independentPath Φ s r z) u w₀‖ ≤
      9 * (hQ.C 1) * predictionHAt row N lval Φ s
        (unscalePhase (signBPrime row N) (signH row N) w₀.1)
        (unscalePhase (signBPrime row N) (signH row N) w₀.2) * ε := by
  let b : ℝ := signBPrime row N
  let h : ℝ := signH row N
  have hbpos : 0 < b := signBPrime_pos' row hN
  have hhpos : 0 < h := signH_pos'' row hN
  have hlpos : 0 < lval := by
    rcases hlval with hv | hv <;> rw [hv]
    · exact signB_pos' row hN
    · exact signBPrime_pos' row hN
  have hu0 : 0 ≤ u := hu.1
  have huh : u ≤ h := hu.2
  have huIcc : u ∈ Set.Icc (0 : ℝ) h := ⟨hu0, huh⟩
  let F : Phase → Pos := fun q => scaledPredictionQ α χ row N lval b h q
  have hFcont' : Continuous F := by
    unfold F scaledPredictionQ
    have hlin : Continuous (fun q : Phase => (b • q.1, (b / h : ℝ) • q.2)) := by fun_prop
    exact ((continuous_predictionQ hχ row N lval).comp hlin).const_smul (h / b)
  let ind : ℝ → Phase → Phase := fun r z => independentPath Φ s r z
  let relA : ℝ → Phase := fun r => scaledRelativePath b h γ₁ γ₂ r w₀
  let relI : ℝ → Phase := fun r => scaledRelativePath b h ind ind r w₀
  let Δ : ℝ → Pos := fun r => F (relA r) - F (relI r)
  have hFa_cont : ContinuousOn (fun r : ℝ => F (relA r)) (Set.Icc (0 : ℝ) h) :=
    hFcont'.continuousOn.comp hcont_act (fun r _ => Set.mem_univ _)
  have hFb_cont : ContinuousOn (fun r : ℝ => F (relI r)) (Set.Icc (0 : ℝ) h) :=
    hFcont'.continuousOn.comp hcont_ind (fun r _ => Set.mem_univ _)
  have hFa_int : IntervalIntegrable (fun r : ℝ => F (relA r)) volume (0 : ℝ) u := by
    refine (hFa_cont.mono ?_).intervalIntegrable
    rw [uIcc_of_le hu0]
    intro r hr
    exact ⟨hr.1, le_trans hr.2 huh⟩
  have hFb_int : IntervalIntegrable (fun r : ℝ => F (relI r)) volume (0 : ℝ) u := by
    refine (hFb_cont.mono ?_).intervalIntegrable
    rw [uIcc_of_le hu0]
    intro r hr
    exact ⟨hr.1, le_trans hr.2 huh⟩
  have hΔint : IntervalIntegrable Δ volume (0 : ℝ) u := hFa_int.sub hFb_int
  have hnormint : IntervalIntegrable (fun r : ℝ => ‖Δ r‖) volume (0 : ℝ) u :=
    hΔint.norm
  have hMcont_u : ContinuousOn
      (fun r : ℝ => predictionMAt row N lval Φ s r
        (unscalePhase b h w₀.1) (unscalePhase b h w₀.2)) (Set.Icc (0 : ℝ) u) := by
    refine hMcont.mono ?_
    intro r hr
    exact ⟨hr.1, le_trans hr.2 huh⟩
  have hMcont_h : ContinuousOn
      (fun r : ℝ => predictionMAt row N lval Φ s r
        (unscalePhase b h w₀.1) (unscalePhase b h w₀.2)) (Set.Icc (0 : ℝ) h) := hMcont
  let maj : ℝ → ℝ := fun r => 9 * (hQ.C 1) * h *
    predictionMAt row N lval Φ s r
      (unscalePhase b h w₀.1) (unscalePhase b h w₀.2) * ε
  have hmaj_cont_h : ContinuousOn maj (Set.Icc (0 : ℝ) h) := by
    exact (hMcont_h.const_mul (9 * (hQ.C 1) * h)).mul_const ε
  have hmaj_cont_u : ContinuousOn maj (Set.Icc (0 : ℝ) u) := by
    exact (hMcont_u.const_mul (9 * (hQ.C 1) * h)).mul_const ε
  have hsum_int : IntervalIntegrable maj volume (0 : ℝ) h := by
    have h' : ContinuousOn maj (Set.uIcc (0 : ℝ) h) := by
      rwa [uIcc_of_le hhpos.le]
    exact h'.intervalIntegrable
  have hpt : ∀ r ∈ Set.Icc (0 : ℝ) h, ‖Δ r‖ ≤ maj r :=
    scaledPredictionQ_diff_bound hχ hrow hd hN hlval hlh hQ hε hclose
  have hmono : ∫ r in (0 : ℝ)..u, ‖Δ r‖ ≤ ∫ r in (0 : ℝ)..u, maj r := by
    refine intervalIntegral.integral_mono_on hu0 hnormint ?_ ?_
    · have h' : ContinuousOn maj (Set.uIcc (0 : ℝ) u) := by
        rwa [uIcc_of_le hu0]
      exact h'.intervalIntegrable
    · intro r hr
      exact hpt r ⟨hr.1, le_trans hr.2 huh⟩
  have htail : ∫ r in (0 : ℝ)..u, maj r ≤ ∫ r in (0 : ℝ)..h, maj r := by
    have hnonneg : ∀ r ∈ Set.Icc (0 : ℝ) h, 0 ≤ maj r := by
      intro r hr
      have hMnn : 0 ≤ predictionMAt row N lval Φ s r
          (unscalePhase b h w₀.1) (unscalePhase b h w₀.2) := by
        unfold predictionMAt predictionM
        have hbase : 0 < predictionRadius row N lval
            (velocity (independentRel Φ s r (unscalePhase b h w₀.1)
              (unscalePhase b h w₀.2))) +
            ‖position (independentRel Φ s r (unscalePhase b h w₀.1)
              (unscalePhase b h w₀.2))‖ :=
          add_pos_of_pos_of_nonneg (predictionRadius_pos row hN hlpos _) (norm_nonneg _)
        have := Real.rpow_nonneg hbase.le (-3 + (row.d : ℝ))
        linarith
      have hC1 : 0 ≤ hQ.C 1 := hQ.C_nonneg 1
      have h1 : 0 ≤ 9 * (hQ.C 1) * h :=
        mul_nonneg (mul_nonneg (by norm_num) hC1) hhpos.le
      exact mul_nonneg (mul_nonneg h1 hMnn) hε0
    have hf : 0 ≤ᵐ[volume.restrict (Set.Ioc (0 : ℝ) h)] maj :=
      (ae_restrict_iff' measurableSet_Ioc).2
        (Filter.Eventually.of_forall fun r hr => hnonneg r ⟨hr.1.le, hr.2⟩)
    exact intervalIntegral.integral_mono_interval (le_refl (0 : ℝ)) hu0 huh hf hsum_int
  have hHdef : predictionHAt row N lval Φ s
      (unscalePhase b h w₀.1) (unscalePhase b h w₀.2) =
      (h / (N : ℝ)) * ∫ r in (0 : ℝ)..h,
        predictionMAt row N lval Φ s r
          (unscalePhase b h w₀.1) (unscalePhase b h w₀.2) := rfl
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_lt_of_lt hN)
  have hdiff_eq : scaledVelocitySummand α χ row N lval b h γ₁ γ₂ u w₀ -
        scaledVelocitySummand α χ row N lval b h ind ind u w₀ =
      (N : ℝ)⁻¹ • ∫ r in (0 : ℝ)..u, Δ r := by
    simp only [scaledVelocitySummand, Δ, relA, relI, F, ind, b, h]
    rw [← smul_sub, ← intervalIntegral.integral_sub hFa_int hFb_int]
  rw [hdiff_eq]
  calc ‖(N : ℝ)⁻¹ • ∫ r in (0 : ℝ)..u, Δ r‖
      ≤ (N : ℝ)⁻¹ * ∫ r in (0 : ℝ)..u, ‖Δ r‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hNpos)]
        have h1 : ‖∫ r in (0 : ℝ)..u, Δ r‖ ≤ ∫ r in (0 : ℝ)..u, ‖Δ r‖ :=
          intervalIntegral.norm_integral_le_integral_norm hu0
        exact mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hNpos.le)
    _ ≤ (N : ℝ)⁻¹ * ∫ r in (0 : ℝ)..u, maj r := by
        gcongr
    _ ≤ (N : ℝ)⁻¹ * ∫ r in (0 : ℝ)..h, maj r := by
        gcongr
    _ = 9 * (hQ.C 1) * ((h / (N : ℝ)) * ∫ r in (0 : ℝ)..h,
          predictionMAt row N lval Φ s r
            (unscalePhase b h w₀.1) (unscalePhase b h w₀.2)) * ε := by
        dsimp [maj]
        rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
        field_simp [hNpos.ne']
    _ = 9 * (hQ.C 1) * predictionHAt row N lval Φ s
          (unscalePhase b h w₀.1) (unscalePhase b h w₀.2) * ε := by
        rw [hHdef]

/-- Continuity in the upper limit of the scaled velocity summand. -/
lemma continuousOn_scaledVelocitySummand
    {α : ℝ} {χ : ℝ → ℝ} {row : ScalesRow} {N : ℕ} {lval b h : ℝ}
    {γ₁ γ₂ : ℝ → Phase → Phase} {w₀ : Phase × Phase}
    (hχ : SmoothCutoff χ) (hN : 1 ≤ N) (hb : 0 < b) (hh : 0 < h)
    (hcont : ContinuousOn
      (fun r : ℝ => scaledRelativePath b h γ₁ γ₂ r w₀) (Set.Icc (0 : ℝ) h)) :
    ContinuousOn
      (fun r : ℝ => scaledVelocitySummand α χ row N lval b h γ₁ γ₂ r w₀)
      (Set.Icc (0 : ℝ) h) := by
  let F : Phase → Pos := fun q => scaledPredictionQ α χ row N lval b h q
  have hFcont : Continuous F := by
    unfold F scaledPredictionQ
    have hlin : Continuous (fun q : Phase => (b • q.1, (b / h : ℝ) • q.2)) := by fun_prop
    exact ((continuous_predictionQ hχ row N lval).comp hlin).const_smul (h / b)
  have hFrel_cont : ContinuousOn (fun r : ℝ => F (scaledRelativePath b h γ₁ γ₂ r w₀))
      (Set.Icc (0 : ℝ) h) :=
    hFcont.continuousOn.comp hcont (fun r _ => Set.mem_univ _)
  have hint0 : IntervalIntegrable (fun r : ℝ => F (scaledRelativePath b h γ₁ γ₂ r w₀))
      volume (0 : ℝ) h := by
    have h' : ContinuousOn (fun r : ℝ => F (scaledRelativePath b h γ₁ γ₂ r w₀))
        (Set.uIcc (0 : ℝ) h) := by rwa [uIcc_of_le hh.le]
    exact h'.intervalIntegrable
  have hprim := intervalIntegral.continuousOn_primitive_interval' hint0 (left_mem_uIcc (a := (0 : ℝ)) (b := h))
  have hprim' : ContinuousOn
      (fun r : ℝ => ∫ q in (0 : ℝ)..r, F (scaledRelativePath b h γ₁ γ₂ q w₀))
      (Set.Icc (0 : ℝ) h) := by
    rwa [uIcc_of_le hh.le] at hprim
  have hsm := hprim'.const_smul (N : ℝ)⁻¹
  change ContinuousOn
      (fun r : ℝ => (N : ℝ)⁻¹ • ∫ q in (0 : ℝ)..r,
        F (scaledRelativePath b h γ₁ γ₂ q w₀)) (Set.Icc (0 : ℝ) h) at hsm
  simpa only [scaledVelocitySummand, F] using hsm

/-- Difference of the full scaled one-summand phase update (velocity and
position) against the independent paths. -/
lemma scaledSummandUpdate_diff_le
    {α : ℝ} {χ : ℝ → ℝ} {row : ScalesRow} {N : ℕ} {lval : ℝ}
    {Φ : ℝ → ℝ → Phase → Phase}
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) < 1) (hN : 1 ≤ N)
    (hlval : lval = signB row N ∨ lval = signBPrime row N)
    (hlh : lval ≤ signH row N)
    (hQ : PredictionScaledForceDerivInput α χ row N lval 1)
    {s : ℝ} {γ₁ γ₂ : ℝ → Phase → Phase} {w₀ : Phase × Phase} {ε u : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) (signH row N))
    (hε0 : 0 ≤ ε)
    (hε : signBPrime row N * ε * (predictionP row + 1) ≤ lval / 2)
    (hclose : ∀ r ∈ Set.Icc (0 : ℝ) (signH row N),
      ‖scaledRelativePath (signBPrime row N) (signH row N) γ₁ γ₂ r w₀ -
        scaledRelativePath (signBPrime row N) (signH row N)
          (fun r z => independentPath Φ s r z)
          (fun r z => independentPath Φ s r z) r w₀‖ ≤ ε)
    (hcont_act : ContinuousOn
      (fun r : ℝ => scaledRelativePath (signBPrime row N) (signH row N) γ₁ γ₂ r w₀)
      (Set.Icc (0 : ℝ) (signH row N)))
    (hcont_ind : ContinuousOn
      (fun r : ℝ => scaledRelativePath (signBPrime row N) (signH row N)
        (fun r z => independentPath Φ s r z)
        (fun r z => independentPath Φ s r z) r w₀)
      (Set.Icc (0 : ℝ) (signH row N)))
    (hMcont : ContinuousOn
      (fun r : ℝ => predictionMAt row N lval Φ s r
        (unscalePhase (signBPrime row N) (signH row N) w₀.1)
        (unscalePhase (signBPrime row N) (signH row N) w₀.2))
      (Set.Icc (0 : ℝ) (signH row N))) :
    ‖scaledSummandUpdate α χ row N lval (signBPrime row N) (signH row N)
          γ₁ γ₂ u w₀ -
        scaledSummandUpdate α χ row N lval (signBPrime row N) (signH row N)
          (fun r z => independentPath Φ s r z)
          (fun r z => independentPath Φ s r z) u w₀‖ ≤
      9 * (hQ.C 1) * predictionHAt row N lval Φ s
        (unscalePhase (signBPrime row N) (signH row N) w₀.1)
        (unscalePhase (signBPrime row N) (signH row N) w₀.2) * ε := by
  let b : ℝ := signBPrime row N
  let h : ℝ := signH row N
  have hbpos : 0 < b := signBPrime_pos' row hN
  have hhpos : 0 < h := signH_pos'' row hN
  have hu0 : 0 ≤ u := hu.1
  have huh : u ≤ h := hu.2
  let ind : ℝ → Phase → Phase := fun r z => independentPath Φ s r z
  let K : ℝ := 9 * (hQ.C 1) * predictionHAt row N lval Φ s
    (unscalePhase b h w₀.1) (unscalePhase b h w₀.2) * ε
  have hvel : ∀ r ∈ Set.Icc (0 : ℝ) h,
      ‖scaledVelocitySummand α χ row N lval b h γ₁ γ₂ r w₀ -
        scaledVelocitySummand α χ row N lval b h ind ind r w₀‖ ≤ K := by
    intro r hr
    exact scaledVelocitySummand_diff_le hχ hrow hd hN hlval hlh hQ hr hε0 hε hclose
      hcont_act hcont_ind hMcont
  have hVact_cont : ContinuousOn
      (fun r : ℝ => scaledVelocitySummand α χ row N lval b h γ₁ γ₂ r w₀)
      (Set.Icc (0 : ℝ) h) :=
    continuousOn_scaledVelocitySummand hχ hN hbpos hhpos hcont_act
  have hVind_cont : ContinuousOn
      (fun r : ℝ => scaledVelocitySummand α χ row N lval b h ind ind r w₀)
      (Set.Icc (0 : ℝ) h) :=
    continuousOn_scaledVelocitySummand hχ hN hbpos hhpos hcont_ind
  have hVact_int : IntervalIntegrable
      (fun r : ℝ => scaledVelocitySummand α χ row N lval b h γ₁ γ₂ r w₀)
      volume (0 : ℝ) u := by
    refine (hVact_cont.mono ?_).intervalIntegrable
    rw [uIcc_of_le hu0]
    intro r hr
    exact ⟨hr.1, le_trans hr.2 huh⟩
  have hVind_int : IntervalIntegrable
      (fun r : ℝ => scaledVelocitySummand α χ row N lval b h ind ind r w₀)
      volume (0 : ℝ) u := by
    refine (hVind_cont.mono ?_).intervalIntegrable
    rw [uIcc_of_le hu0]
    intro r hr
    exact ⟨hr.1, le_trans hr.2 huh⟩
  have hpos_component :
      ‖(h⁻¹ : ℝ) • ((∫ r in (0 : ℝ)..u,
            scaledVelocitySummand α χ row N lval b h γ₁ γ₂ r w₀) -
          (∫ r in (0 : ℝ)..u,
            scaledVelocitySummand α χ row N lval b h ind ind r w₀))‖ ≤ K := by
    rw [← intervalIntegral.integral_sub hVact_int hVind_int]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hhpos)]
    have h1 : ‖∫ r in (0 : ℝ)..u,
        (scaledVelocitySummand α χ row N lval b h γ₁ γ₂ r w₀ -
          scaledVelocitySummand α χ row N lval b h ind ind r w₀)‖ ≤
        ∫ r in (0 : ℝ)..u,
          ‖scaledVelocitySummand α χ row N lval b h γ₁ γ₂ r w₀ -
            scaledVelocitySummand α χ row N lval b h ind ind r w₀‖ :=
      intervalIntegral.norm_integral_le_integral_norm hu0
    have h2 : ∫ r in (0 : ℝ)..u,
        ‖scaledVelocitySummand α χ row N lval b h γ₁ γ₂ r w₀ -
          scaledVelocitySummand α χ row N lval b h ind ind r w₀‖ ≤ ∫ r in (0 : ℝ)..u, K := by
      refine intervalIntegral.integral_mono_on hu0 (IntervalIntegrable.norm (hVact_int.sub hVind_int)) ?_ ?_
      · exact intervalIntegrable_const
      · intro r hr
        exact hvel r ⟨hr.1, le_trans hr.2 huh⟩
    have h3 : ∫ r in (0 : ℝ)..u, K = u * K := by
      simp [intervalIntegral.integral_const]
    have hbound_norm : ∫ r in (0 : ℝ)..u,
        ‖scaledVelocitySummand α χ row N lval b h γ₁ γ₂ r w₀ -
          scaledVelocitySummand α χ row N lval b h ind ind r w₀‖ ≤ u * K :=
      h2.trans_eq h3
    have h4 : (h⁻¹ : ℝ) * ∫ r in (0 : ℝ)..u,
        ‖scaledVelocitySummand α χ row N lval b h γ₁ γ₂ r w₀ -
          scaledVelocitySummand α χ row N lval b h ind ind r w₀‖ ≤ h⁻¹ * (u * K) :=
      mul_le_mul_of_nonneg_left hbound_norm (inv_nonneg.mpr hhpos.le)
    have h5 : h⁻¹ * (u * K) ≤ K := by
      have hKnonneg : 0 ≤ K := by
        have h1' : 0 ≤ 9 * (hQ.C 1) * predictionHAt row N lval Φ s
            (unscalePhase b h w₀.1) (unscalePhase b h w₀.2) := by
          have hC1 : 0 ≤ hQ.C 1 := hQ.C_nonneg 1
          have hHnn : 0 ≤ predictionHAt row N lval Φ s
              (unscalePhase b h w₀.1) (unscalePhase b h w₀.2) := by
            unfold predictionHAt predictionM
            refine mul_nonneg (div_nonneg hhpos.le (Nat.cast_nonneg N)) ?_
            refine intervalIntegral.integral_nonneg hhpos.le (fun r hr => ?_)
            have hbase : 0 < predictionRadius row N lval
                (velocity (independentRel Φ s r (unscalePhase b h w₀.1)
                  (unscalePhase b h w₀.2))) +
                ‖position (independentRel Φ s r (unscalePhase b h w₀.1)
                  (unscalePhase b h w₀.2))‖ :=
              add_pos_of_pos_of_nonneg (predictionRadius_pos row hN
                (by
                  rcases hlval with hv | hv <;> rw [hv]
                  · exact signB_pos' row hN
                  · exact signBPrime_pos' row hN) _) (norm_nonneg _)
            have := Real.rpow_nonneg hbase.le (-3 + (row.d : ℝ))
            linarith
          positivity
        exact mul_nonneg h1' hε0
      have : h⁻¹ * (u * K) = (u / h) * K := by field_simp [hhpos.ne']
      rw [this]
      have hratio : u / h ≤ 1 := (div_le_one hhpos).mpr huh
      nlinarith [hKnonneg]
    calc (h⁻¹ : ℝ) * ‖∫ r in (0 : ℝ)..u,
          (scaledVelocitySummand α χ row N lval b h γ₁ γ₂ r w₀ -
            scaledVelocitySummand α χ row N lval b h ind ind r w₀)‖
        ≤ h⁻¹ * ∫ r in (0 : ℝ)..u,
          ‖scaledVelocitySummand α χ row N lval b h γ₁ γ₂ r w₀ -
            scaledVelocitySummand α χ row N lval b h ind ind r w₀‖ :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hhpos.le)
      _ ≤ h⁻¹ * (u * K) := h4
      _ ≤ K := h5
  have hprod : scaledSummandUpdate α χ row N lval b h γ₁ γ₂ u w₀ -
        scaledSummandUpdate α χ row N lval b h ind ind u w₀ =
      ( (h⁻¹ : ℝ) • ((∫ r in (0 : ℝ)..u,
            scaledVelocitySummand α χ row N lval b h γ₁ γ₂ r w₀) -
          (∫ r in (0 : ℝ)..u,
            scaledVelocitySummand α χ row N lval b h ind ind r w₀)),
        scaledVelocitySummand α χ row N lval b h γ₁ γ₂ u w₀ -
          scaledVelocitySummand α χ row N lval b h ind ind u w₀ ) := by
    apply Prod.ext
    · simp only [scaledSummandUpdate, Prod.fst_sub, Prod.fst_smul, smul_sub]
    · simp only [scaledSummandUpdate, Prod.snd_sub]
  rw [hprod, Prod.norm_def, max_le_iff]
  constructor
  · exact hpos_component
  · exact hvel u ⟨hu0, huh⟩



end RieszChaos
