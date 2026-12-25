module
public import ChaosF.Section4.Proofs.TrpMeanKerB

/-! # `trp_mean_stmt`, helpers for the mean bounds (prefix `trpc_`): the second-mark integrals of the
integrands `trpG` and of the impulse `trpPK`, by Fubini on the product of the mark law and the time. -/

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical

/-- The `z'`-integral of the integrand `trpG` at a fixed time is bounded by `|q| C_out + (N-1)⁻¹ Cf`. -/
theorem trpg_zint_le {N : ℕ} {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) (I : Step N) (ht : I.InTime E.T)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (back : Bool) (hN2 : 2 ≤ N) (u : ℝ) (z : Phase) :
    ∫ z', trpG χ E Cf I back z z' u ∂(RepulsiveChaos.markLaw E.f (I.from' back))
      ≤ |charge N| * (RepulsiveChaos.rhoBound Cf cf * (3 * RepulsiveChaos.ballVol) + 1)
        + ((N : ℝ) - 1)⁻¹ * Cf := by
  haveI : IsProbabilityMeasure (RepulsiveChaos.markLaw E.f (I.from' back)) :=
    (RepulsiveChaos.markLaw_facts hE.data.toRepulsive _ (trp_from_padded hE I ht back)).1
  obtain ⟨ha, hb, -, -⟩ := price_step_ends ht back
  have hφ := ro_joint hE.flow hE.data.pad_pos ha hb
  have hε : 0 < E.ε N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
  have hd := trp_dFlat_pos hN2
  have hσ := trp_ro_padded hE I ht back u
  have hcz : Continuous (fun z' : Phase => (I.path E back (ro_cl (I.from' back) (I.to' back) u) z').1) :=
    continuous_fst.comp (hφ.comp (continuous_const.prodMk continuous_id))
  have hmo' : Measurable (fun v : Pos => ‖outForce χ E.ζ (E.ε N) (Step.dFlat N) v‖) :=
    (xt_out_meas hχ hE.cut hε _).norm
  have hmo : Measurable (fun z' : Phase => ‖outForce χ E.ζ (E.ε N) (Step.dFlat N)
      ((I.path E back (ro_cl (I.from' back) (I.to' back) u) z).1
        - (I.path E back (ro_cl (I.from' back) (I.to' back) u) z').1)‖) :=
    Measurable.comp (g := fun v : Pos => ‖outForce χ E.ζ (E.ε N) (Step.dFlat N) v‖)
      (f := fun z' : Phase => (I.path E back (ro_cl (I.from' back) (I.to' back) u) z).1
        - (I.path E back (ro_cl (I.from' back) (I.to' back) u) z').1)
      hmo' (measurable_const.sub hcz.measurable)
  have hint : Integrable (fun z' : Phase => ‖outForce χ E.ζ (E.ε N) (Step.dFlat N)
      ((I.path E back (ro_cl (I.from' back) (I.to' back) u) z).1
        - (I.path E back (ro_cl (I.from' back) (I.to' back) u) z').1)‖)
      (RepulsiveChaos.markLaw E.f (I.from' back)) := by
    refine MeasureTheory.Integrable.of_bound hmo.aestronglyMeasurable (16 / Step.dFlat N ^ 2) (ae_of_all _ fun z' => ?_)
    rw [norm_norm]
    exact (xt_out_le hχ hE.cut hε hd _).2
  have hO := trp_out_flow_mean hE I ht χ hχ back hε hd _ hσ z
  have hsplit : ∫ z', trpG χ E Cf I back z z' u ∂(RepulsiveChaos.markLaw E.f (I.from' back))
      = |charge N| * ∫ z', ‖outForce χ E.ζ (E.ε N) (Step.dFlat N)
          ((I.path E back (ro_cl (I.from' back) (I.to' back) u) z).1
            - (I.path E back (ro_cl (I.from' back) (I.to' back) u) z').1)‖
          ∂(RepulsiveChaos.markLaw E.f (I.from' back)) + ((N : ℝ) - 1)⁻¹ * Cf := by
    simp only [trpG]
    rw [integral_add (hint.const_mul _) (integrable_const _), integral_const_mul, integral_const]
    simp
  rw [hsplit]
  linarith [mul_le_mul_of_nonneg_left hO (abs_nonneg (charge N))]

/-- The `z'`-integral of the integrated integrand `trpG` over the step is bounded by `K h`. -/
theorem trpg_J_le {N : ℕ} {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) (I : Step N) (ht : I.InTime E.T)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (back : Bool) (hN2 : 2 ≤ N) (z : Phase) :
    ∫ z', (∫ u, trpG χ E Cf I back z z' u ∂(trpNu I)) ∂(RepulsiveChaos.markLaw E.f (I.from' back))
      ≤ (|charge N| * |RepulsiveChaos.rhoBound Cf cf * (3 * RepulsiveChaos.ballVol) + 1|
          + ((N : ℝ) - 1)⁻¹ * Cf) * I.h := by
  haveI : IsProbabilityMeasure (RepulsiveChaos.markLaw E.f (I.from' back)) :=
    (RepulsiveChaos.markLaw_facts hE.data.toRepulsive _ (trp_from_padded hE I ht back)).1
  have hCf : 0 ≤ Cf := (norm_nonneg _).trans (ro_E_bound hE.data (trp_ro_padded hE I ht back 0) 0)
  have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hK0 : 0 ≤ |charge N| * |RepulsiveChaos.rhoBound Cf cf * (3 * RepulsiveChaos.ballVol) + 1|
      + ((N : ℝ) - 1)⁻¹ * Cf :=
    add_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (mul_nonneg (inv_nonneg.mpr (by linarith)) hCf)
  calc ∫ z', (∫ u, trpG χ E Cf I back z z' u ∂(trpNu I)) ∂(RepulsiveChaos.markLaw E.f (I.from' back))
      = ∫ u, (∫ z', trpG χ E Cf I back z z' u ∂(RepulsiveChaos.markLaw E.f (I.from' back))) ∂(trpNu I) :=
        integral_integral_swap (trpg_prod_int hE I ht χ hχ back hN2 z)
    _ ≤ ∫ u, (|charge N| * |RepulsiveChaos.rhoBound Cf cf * (3 * RepulsiveChaos.ballVol) + 1|
          + ((N : ℝ) - 1)⁻¹ * Cf) ∂(trpNu I) := by
        refine integral_mono_of_nonneg
          (ae_of_all _ fun u => integral_nonneg fun z' => (trpg_bd hE I ht χ hχ back hN2 z z' u).1)
          (integrable_const _) (ae_of_all _ fun u => ?_)
        have h1 := trpg_zint_le hE I ht χ hχ back hN2 u z
        have h3 := mul_le_mul_of_nonneg_left (le_abs_self (RepulsiveChaos.rhoBound Cf cf * (3 * RepulsiveChaos.ballVol) + 1))
          (abs_nonneg (charge N))
        linarith
    _ = (trpNu I).real univ * (|charge N| * |RepulsiveChaos.rhoBound Cf cf * (3 * RepulsiveChaos.ballVol) + 1|
          + ((N : ℝ) - 1)⁻¹ * Cf) := by
        rw [integral_const, smul_eq_mul]
    _ ≤ I.h * (|charge N| * |RepulsiveChaos.rhoBound Cf cf * (3 * RepulsiveChaos.ballVol) + 1|
          + ((N : ℝ) - 1)⁻¹ * Cf) := mul_le_mul_of_nonneg_right (trpNu_real_le ht) hK0
    _ = _ := mul_comm _ _

/-- Interchange of the interval integral in the time with the integral in the second mark. -/
theorem trpc_swap_interval {μ : Measure Phase} [IsProbabilityMeasure μ] (a b : ℝ) {F : Phase → ℝ → Pos}
    (hF : Measurable (fun p : Phase × ℝ => F p.1 p.2)) (C : ℝ) (hC : ∀ z u, ‖F z u‖ ≤ C) :
    ∫ z, (∫ u in a..b, F z u) ∂μ = ∫ u in a..b, ∫ z, F z u ∂μ := by
  have key : ∀ c d : ℝ, ∫ z, (∫ u in Ioc c d, F z u) ∂μ = ∫ u in Ioc c d, ∫ z, F z u ∂μ := by
    intro c d
    exact integral_integral_swap
      (MeasureTheory.Integrable.of_bound hF.aestronglyMeasurable C (ae_of_all _ fun p => hC p.1 p.2))
  rcases le_total a b with h | h
  · simp only [intervalIntegral.integral_of_le h]
    exact key a b
  · simp only [intervalIntegral.integral_symm b a, integral_neg, intervalIntegral.integral_of_le h, key b a]

/-- The push-forward of the mark law by the flow, for a vector-valued function of the displacement. -/
theorem trpc_push {N : ℕ} {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) (I : Step N) (ht : I.InTime E.T)
    (back : Bool) {σ : ℝ} (hσ : σ ∈ paddedWindow E.T pad) (z : Phase) (g : Pos → Pos) (hg : Measurable g) :
    ∫ z', g ((I.path E back σ z).1 - (I.path E back σ z').1) ∂(RepulsiveChaos.markLaw E.f (I.from' back))
      = ∫ p : Phase, g ((I.path E back σ z).1 - p.1) ∂(RepulsiveChaos.markLaw E.f σ) := by
  obtain ⟨hYc, hmap⟩ := coarse_reference_transport hE.data hE.flow (trp_from_padded hE I ht back) hσ
  have hgp : Measurable fun p : Phase => g ((I.path E back σ z).1 - p.1) :=
    hg.comp (measurable_const.sub measurable_fst)
  rw [← hmap, integral_map (φ := E.φ σ (I.from' back)) hYc.measurable.aemeasurable hgp.aestronglyMeasurable]
  rfl

/-- The integrand of the single-source impulse at the clamped time, `trpPK = ∫ ((τ-u)/h) • trpYf`. -/
noncomputable def trpYf {N : ℕ} (χ : ℝ → ℝ) (E : Env) (I : Step N) (back : Bool) (u : ℝ) (z z' : Phase) : Pos :=
  charge N • outForce χ E.ζ (E.ε N) (Step.dFlat N)
      ((I.path E back (ro_cl (I.from' back) (I.to' back) u) z).1
        - (I.path E back (ro_cl (I.from' back) (I.to' back) u) z').1)
    - ((N : ℝ) - 1)⁻¹ • RepulsiveChaos.E E.f (ro_cl (I.from' back) (I.to' back) u)
        (I.path E back (ro_cl (I.from' back) (I.to' back) u) z).1

theorem trpc_pk_eq {N : ℕ} (χ : ℝ → ℝ) (E : Env) (I : Step N) (back : Bool) (t : ℝ) (z z' : Phase) :
    trpPK I E χ back t z z' = ∫ u in I.from' back..ro_cl (I.from' back) (I.to' back) t,
      ((ro_cl (I.from' back) (I.to' back) t - u) / I.h) • trpYf χ E I back u z z' := rfl

theorem trpc_Yf_norm {N : ℕ} {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) (I : Step N) (ht : I.InTime E.T)
    (χ : ℝ → ℝ) (back : Bool) (hN2 : 2 ≤ N) (u : ℝ) (z z' : Phase) :
    ‖trpYf χ E I back u z z'‖ ≤ trpG χ E Cf I back z z' u :=
  trpg_Y_norm_le hE I ht χ back hN2 u z z'

/-- The mean over the second mark of the integrand is the mean-field error, bounded by `K q (d♭ + q)`. -/
theorem trpc_Yf_mean {N : ℕ} {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) (I : Step N) (ht : I.InTime E.T)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (back : Bool) (hN2 : 2 ≤ N) (hεd : E.ε N ≤ Step.dFlat N / 16)
    (u : ℝ) (z : Phase) :
    ‖∫ z', trpYf χ E I back u z z' ∂(RepulsiveChaos.markLaw E.f (I.from' back))‖
      ≤ |3 * RepulsiveChaos.ballVol * RepulsiveChaos.rhoBound Cf cf + 2 * Cf| * |charge N|
        * (Step.dFlat N + |charge N|) := by
  haveI : IsProbabilityMeasure (RepulsiveChaos.markLaw E.f (I.from' back)) :=
    (RepulsiveChaos.markLaw_facts hE.data.toRepulsive _ (trp_from_padded hE I ht back)).1
  obtain ⟨ha, hb, -, -⟩ := price_step_ends ht back
  have hφ := ro_joint hE.flow hE.data.pad_pos ha hb
  have hε : 0 < E.ε N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
  have hd := trp_dFlat_pos hN2
  have hσ := trp_ro_padded hE I ht back u
  have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hA : (0 : ℝ) ≤ (N : ℝ)⁻¹ := by positivity
  have hcz : Continuous (fun z' : Phase => (I.path E back (ro_cl (I.from' back) (I.to' back) u) z').1) :=
    continuous_fst.comp (hφ.comp (continuous_const.prodMk continuous_id))
  have hO : Measurable (fun z' : Phase => outForce χ E.ζ (E.ε N) (Step.dFlat N)
      ((I.path E back (ro_cl (I.from' back) (I.to' back) u) z).1
        - (I.path E back (ro_cl (I.from' back) (I.to' back) u) z').1)) :=
    Measurable.comp (g := fun v : Pos => outForce χ E.ζ (E.ε N) (Step.dFlat N) v)
      (f := fun z' : Phase => (I.path E back (ro_cl (I.from' back) (I.to' back) u) z).1
        - (I.path E back (ro_cl (I.from' back) (I.to' back) u) z').1)
      (xt_out_meas hχ hE.cut hε _) (measurable_const.sub hcz.measurable)
  have hIO : Integrable (fun z' : Phase => outForce χ E.ζ (E.ε N) (Step.dFlat N)
      ((I.path E back (ro_cl (I.from' back) (I.to' back) u) z).1
        - (I.path E back (ro_cl (I.from' back) (I.to' back) u) z').1))
      (RepulsiveChaos.markLaw E.f (I.from' back)) :=
    MeasureTheory.Integrable.of_bound hO.aestronglyMeasurable (16 / Step.dFlat N ^ 2)
      (ae_of_all _ fun z' => (xt_out_le hχ hE.cut hε hd _).2)
  have hgm := xt_out_meas hχ hE.cut hε (Step.dFlat N)
  have hpush : ∫ z', outForce χ E.ζ (E.ε N) (Step.dFlat N)
      ((I.path E back (ro_cl (I.from' back) (I.to' back) u) z).1
        - (I.path E back (ro_cl (I.from' back) (I.to' back) u) z').1)
      ∂(RepulsiveChaos.markLaw E.f (I.from' back))
      = ∫ y : Pos, CoulombCutoff.spatialDensity E.f (ro_cl (I.from' back) (I.to' back) u) y •
          outForce χ E.ζ (E.ε N) (Step.dFlat N) ((I.path E back (ro_cl (I.from' back) (I.to' back) u) z).1 - y) :=
    (trpc_push hE I ht back hσ z _ hgm).trans
      (xt_marg_vec hE.data hσ _ hgm (fun v => (xt_out_le hχ hE.cut hε hd v).2))
  have hYint : ∫ z', trpYf χ E I back u z z' ∂(RepulsiveChaos.markLaw E.f (I.from' back))
      = charge N • ∫ z', outForce χ E.ζ (E.ε N) (Step.dFlat N)
          ((I.path E back (ro_cl (I.from' back) (I.to' back) u) z).1
            - (I.path E back (ro_cl (I.from' back) (I.to' back) u) z').1)
          ∂(RepulsiveChaos.markLaw E.f (I.from' back))
        - ((N : ℝ) - 1)⁻¹ • RepulsiveChaos.E E.f (ro_cl (I.from' back) (I.to' back) u)
          (I.path E back (ro_cl (I.from' back) (I.to' back) u) z).1 := by
    have hI2 : Integrable (fun z' : Phase => charge N • outForce χ E.ζ (E.ε N) (Step.dFlat N)
        ((I.path E back (ro_cl (I.from' back) (I.to' back) u) z).1
          - (I.path E back (ro_cl (I.from' back) (I.to' back) u) z').1))
        (RepulsiveChaos.markLaw E.f (I.from' back)) :=
      MeasureTheory.Integrable.smul (charge N) hIO
    unfold trpYf
    rw [integral_sub hI2 (integrable_const _), integral_smul, integral_const]
    simp
  have hxm := xt_mean_field hχ hE.cut hE.data hσ hε hεd hd N hN2
    ((I.path E back (ro_cl (I.from' back) (I.to' back) u) z).1)
  have hB : 0 ≤ Step.dFlat N + (N : ℝ)⁻¹ := add_nonneg hd.le hA
  rw [hYint, hpush, show charge N = (N : ℝ)⁻¹ from rfl, abs_of_nonneg hA]
  calc _ ≤ (3 * RepulsiveChaos.ballVol * RepulsiveChaos.rhoBound Cf cf + 2 * Cf) * (N : ℝ)⁻¹
          * (Step.dFlat N + (N : ℝ)⁻¹) := hxm
    _ ≤ |3 * RepulsiveChaos.ballVol * RepulsiveChaos.rhoBound Cf cf + 2 * Cf| * (N : ℝ)⁻¹
          * (Step.dFlat N + (N : ℝ)⁻¹) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hA) hB

/-- The mean over the second mark of the single-source impulse, bounded by `K q (d♭ + q) h`. -/
theorem trpc_pk_mean_le {N : ℕ} {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) (I : Step N)
    (ht : I.InTime E.T) (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (back : Bool) (hN2 : 2 ≤ N)
    (hεd : E.ε N ≤ Step.dFlat N / 16) (t : ℝ) (z : Phase) :
    ‖∫ z', trpPK I E χ back t z z' ∂(RepulsiveChaos.markLaw E.f (I.from' back))‖
      ≤ |3 * RepulsiveChaos.ballVol * RepulsiveChaos.rhoBound Cf cf + 2 * Cf| * |charge N|
        * (Step.dFlat N + |charge N|) * I.h := by
  haveI : IsProbabilityMeasure (RepulsiveChaos.markLaw E.f (I.from' back)) :=
    (RepulsiveChaos.markLaw_facts hE.data.toRepulsive _ (trp_from_padded hE I ht back)).1
  obtain ⟨ha, hb, -, hlen⟩ := price_step_ends ht back
  have hφ := ro_joint hE.flow hE.data.pad_pos ha hb
  have hε : 0 < E.ε N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
  have hd := trp_dFlat_pos hN2
  have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hτ : ro_cl (I.from' back) (I.to' back) t ∈ uIcc (I.from' back) (I.to' back) := ro_mem_uIcc _ _ t
  set τ := ro_cl (I.from' back) (I.to' back) t with hτdef
  set M := |3 * RepulsiveChaos.ballVol * RepulsiveChaos.rhoBound Cf cf + 2 * Cf| * |charge N|
    * (Step.dFlat N + |charge N|) with hMdef
  have hM0 : 0 ≤ M := by positivity
  have hw : ∀ u, ‖(τ - ro_cl (I.from' back) (I.to' back) u) / I.h‖ ≤ 1 := fun u =>
    trp_weight_le hτ (ro_mem_uIcc _ _ u) hlen
  have hcongr : ∀ z', ∫ u in I.from' back..τ, ((τ - u) / I.h) • trpYf χ E I back u z z'
      = ∫ u in I.from' back..τ, ((τ - ro_cl (I.from' back) (I.to' back) u) / I.h) • trpYf χ E I back u z z' := by
    intro z'
    refine intervalIntegral.integral_congr (fun u hu => ?_)
    have hu' : u ∈ uIcc (I.from' back) (I.to' back) := Set.uIcc_subset_uIcc left_mem_uIcc hτ hu
    rw [ro_id hu']
  -- measurability of the weighted integrand in the two variables
  have hro : Continuous (fun u : ℝ => ro_cl (I.from' back) (I.to' back) u) := ro_cont _ _
  have hwm : Measurable (fun p : Phase × ℝ => (τ - ro_cl (I.from' back) (I.to' back) p.2) / I.h) :=
    (measurable_const.sub (hro.measurable.comp measurable_snd)).div_const _
  have hPu : Continuous (fun p : Phase × ℝ => (I.path E back (ro_cl (I.from' back) (I.to' back) p.2) p.1).1) :=
    continuous_fst.comp (hφ.comp (continuous_snd.prodMk continuous_fst))
  have hPz : Continuous (fun p : Phase × ℝ => (I.path E back (ro_cl (I.from' back) (I.to' back) p.2) z).1) :=
    continuous_fst.comp (hφ.comp (continuous_snd.prodMk continuous_const))
  have hOm : Measurable (fun p : Phase × ℝ => outForce χ E.ζ (E.ε N) (Step.dFlat N)
      ((I.path E back (ro_cl (I.from' back) (I.to' back) p.2) z).1
        - (I.path E back (ro_cl (I.from' back) (I.to' back) p.2) p.1).1)) :=
    Measurable.comp (g := fun v : Pos => outForce χ E.ζ (E.ε N) (Step.dFlat N) v)
      (f := fun p : Phase × ℝ => (I.path E back (ro_cl (I.from' back) (I.to' back) p.2) z).1
        - (I.path E back (ro_cl (I.from' back) (I.to' back) p.2) p.1).1)
      (xt_out_meas hχ hE.cut hε _) (hPz.measurable.sub hPu.measurable)
  have hcm : Measurable (fun p : Phase × ℝ => ((N : ℝ) - 1)⁻¹ •
      RepulsiveChaos.E E.f (ro_cl (I.from' back) (I.to' back) p.2) (I.path E back (ro_cl (I.from' back) (I.to' back) p.2) z).1) :=
    Measurable.comp (g := fun u : ℝ => ((N : ℝ) - 1)⁻¹ •
        RepulsiveChaos.E E.f (ro_cl (I.from' back) (I.to' back) u) (I.path E back (ro_cl (I.from' back) (I.to' back) u) z).1)
      (f := fun p : Phase × ℝ => p.2)
      (Continuous.measurable (by
        have := (ro_E_cont hE.data hE.flow ha hb z).const_smul (((N : ℝ) - 1)⁻¹)
        exact this)) measurable_snd
  have hYm : Measurable (fun p : Phase × ℝ => trpYf χ E I back p.2 z p.1) := by
    have e : (fun p : Phase × ℝ => trpYf χ E I back p.2 z p.1) = fun p : Phase × ℝ =>
        charge N • outForce χ E.ζ (E.ε N) (Step.dFlat N)
          ((I.path E back (ro_cl (I.from' back) (I.to' back) p.2) z).1
            - (I.path E back (ro_cl (I.from' back) (I.to' back) p.2) p.1).1)
        - ((N : ℝ) - 1)⁻¹ • RepulsiveChaos.E E.f (ro_cl (I.from' back) (I.to' back) p.2)
          (I.path E back (ro_cl (I.from' back) (I.to' back) p.2) z).1 := rfl
    rw [e]
    exact (hOm.const_smul (charge N)).sub hcm
  have hF : Measurable (fun p : Phase × ℝ => ((τ - ro_cl (I.from' back) (I.to' back) p.2) / I.h) •
      trpYf χ E I back p.2 z p.1) := hwm.smul hYm
  have hC : ∀ z' u, ‖((τ - ro_cl (I.from' back) (I.to' back) u) / I.h) • trpYf χ E I back u z z'‖
      ≤ |charge N| * (16 / Step.dFlat N ^ 2) + ((N : ℝ) - 1)⁻¹ * Cf := by
    intro z' u
    rw [norm_smul]
    exact (mul_le_mul (hw u) ((trpc_Yf_norm hE I ht χ back hN2 u z z').trans
      (trpg_bd hE I ht χ hχ back hN2 z z' u).2) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hsw := trpc_swap_interval (μ := RepulsiveChaos.markLaw E.f (I.from' back)) (I.from' back) τ hF _ hC
  have hbound : ∀ x ∈ uIoc (I.from' back) τ, ‖∫ z', ((τ - ro_cl (I.from' back) (I.to' back) x) / I.h) •
      trpYf χ E I back x z z' ∂(RepulsiveChaos.markLaw E.f (I.from' back))‖ ≤ M := by
    intro x _
    rw [integral_smul, norm_smul]
    exact (mul_le_mul (hw x) (trpc_Yf_mean hE I ht χ hχ back hN2 hεd x z) (norm_nonneg _) zero_le_one).trans_eq
      (one_mul _)
  have habs : |τ - I.from' back| ≤ I.h := (trp_abs_uIcc hτ left_mem_uIcc).trans hlen
  have key : ‖∫ z', (∫ u in I.from' back..τ, ((τ - u) / I.h) • trpYf χ E I back u z z')
      ∂(RepulsiveChaos.markLaw E.f (I.from' back))‖ ≤ M * I.h := by
    calc _ = ‖∫ z', (∫ u in I.from' back..τ, ((τ - ro_cl (I.from' back) (I.to' back) u) / I.h) •
          trpYf χ E I back u z z') ∂(RepulsiveChaos.markLaw E.f (I.from' back))‖ := by
          simp only [hcongr]
      _ = ‖∫ u in I.from' back..τ, (∫ z', ((τ - ro_cl (I.from' back) (I.to' back) u) / I.h) •
          trpYf χ E I back u z z' ∂(RepulsiveChaos.markLaw E.f (I.from' back)))‖ := congrArg norm hsw
      _ ≤ M * |τ - I.from' back| := intervalIntegral.norm_integral_le_of_norm_le_const hbound
      _ ≤ M * I.h := mul_le_mul_of_nonneg_left habs hM0
  exact key

end ChaosF.Proofs
