module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section4.Proofs.TrpMeanKerA
public import ChaosF.Section4.Proofs.TrpBounds
public import ChaosF.Section4.Proofs.TrpAsm

/-! # `trp_mean_stmt`, helpers for the mean bounds of the two-mark kernel (prefix `trpg_`)

The single-source impulse `trpPK` is dominated, at every time, by the integral over the step of the
nonnegative bounded integrand `trpG`; the `z'`-integral of `trpG` is controlled by `trp_out_flow_mean`. -/

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical

/-- The single-source position impulse as a function of the two marks at time `t`. -/
noncomputable def trpPK {N : ℕ} (I : Step N) (E : Env) (χ : ℝ → ℝ) (back : Bool) (t : ℝ) (z z' : Phase) : Pos :=
  (impulseVec I.h (I.from' back) (ro_cl (I.from' back) (I.to' back) t)
    (fun u => charge N • outForce χ E.ζ (E.ε N) (Step.dFlat N)
        ((I.path E back (ro_cl (I.from' back) (I.to' back) u) z).1
          - (I.path E back (ro_cl (I.from' back) (I.to' back) u) z').1)
      - ((N : ℝ) - 1)⁻¹ • RepulsiveChaos.E E.f (ro_cl (I.from' back) (I.to' back) u)
          (I.path E back (ro_cl (I.from' back) (I.to' back) u) z).1)).1

/-- The outward force is odd. -/
theorem trpg_outForce_neg (χ ζ : ℝ → ℝ) (ε d : ℝ) (x : Pos) :
    outForce χ ζ ε d (-x) = -outForce χ ζ ε d x := by
  unfold outForce RepulsiveChaos.radialForce
  simp only [coreForce_neg, norm_neg, smul_neg]
  abel

theorem trpg_outForce_norm_sub (χ ζ : ℝ → ℝ) (ε d : ℝ) (x y : Pos) :
    ‖outForce χ ζ ε d (y - x)‖ = ‖outForce χ ζ ε d (x - y)‖ := by
  rw [← neg_sub x y, trpg_outForce_neg, norm_neg]

/-- The integrand dominating the single-source position impulse at the clamped time. -/
noncomputable def trpG {N : ℕ} (χ : ℝ → ℝ) (E : Env) (Cf : ℝ) (I : Step N) (back : Bool) (z z' : Phase)
    (u : ℝ) : ℝ :=
  |charge N| * ‖outForce χ E.ζ (E.ε N) (Step.dFlat N)
      ((I.path E back (ro_cl (I.from' back) (I.to' back) u) z).1
        - (I.path E back (ro_cl (I.from' back) (I.to' back) u) z').1)‖
    + ((N : ℝ) - 1)⁻¹ * Cf

theorem trpg_symm {N : ℕ} (χ : ℝ → ℝ) (E : Env) (Cf : ℝ) (I : Step N) (back : Bool) (z z' : Phase)
    (u : ℝ) : trpG χ E Cf I back z' z u = trpG χ E Cf I back z z' u := by
  unfold trpG
  rw [trpg_outForce_norm_sub]

theorem trpg_bd {N : ℕ} {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) (I : Step N) (ht : I.InTime E.T)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (back : Bool) (hN2 : 2 ≤ N) (z z' : Phase) (u : ℝ) :
    0 ≤ trpG χ E Cf I back z z' u ∧
      trpG χ E Cf I back z z' u ≤ |charge N| * (16 / Step.dFlat N ^ 2) + ((N : ℝ) - 1)⁻¹ * Cf := by
  have hCf : 0 ≤ Cf := (norm_nonneg _).trans (ro_E_bound hE.data (trp_ro_padded hE I ht back 0) 0)
  have hε : 0 < E.ε N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
  have hd := trp_dFlat_pos hN2
  have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hc0 : 0 ≤ ((N : ℝ) - 1)⁻¹ * Cf := mul_nonneg (inv_nonneg.mpr (by linarith)) hCf
  have hq : 0 ≤ |charge N| := abs_nonneg _
  have hO := (xt_out_le hχ hE.cut hε hd ((I.path E back (ro_cl (I.from' back) (I.to' back) u) z).1
    - (I.path E back (ro_cl (I.from' back) (I.to' back) u) z').1)).2
  unfold trpG
  refine ⟨add_nonneg (mul_nonneg hq (norm_nonneg _)) hc0, ?_⟩
  linarith [mul_le_mul_of_nonneg_left hO hq]

theorem trpg_meas {N : ℕ} {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) (I : Step N) (ht : I.InTime E.T)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (back : Bool) (hN2 : 2 ≤ N) :
    Measurable (fun x : (Phase × Phase) × ℝ => trpG χ E Cf I back x.1.1 x.1.2 x.2) := by
  obtain ⟨ha, hb, -, -⟩ := price_step_ends ht back
  have hφ := ro_joint hE.flow hE.data.pad_pos ha hb
  have hε : 0 < E.ε N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
  have hc1 : Continuous (fun x : (Phase × Phase) × ℝ =>
      (I.path E back (ro_cl (I.from' back) (I.to' back) x.2) x.1.1).1) :=
    (continuous_fst.comp hφ).comp (continuous_snd.prodMk (continuous_fst.comp continuous_fst))
  have hc2 : Continuous (fun x : (Phase × Phase) × ℝ =>
      (I.path E back (ro_cl (I.from' back) (I.to' back) x.2) x.1.2).1) :=
    (continuous_fst.comp hφ).comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))
  have hO : Measurable (fun v : Pos => outForce χ E.ζ (E.ε N) (Step.dFlat N) v) :=
    xt_out_meas hχ hE.cut hε _
  have hm := (hO.comp (hc1.measurable.sub hc2.measurable)).norm
  unfold trpG
  exact (hm.const_mul _).add_const _

theorem trpg_int {N : ℕ} {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) (I : Step N) (ht : I.InTime E.T)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (back : Bool) (hN2 : 2 ≤ N) (z z' : Phase) :
    Integrable (fun u => trpG χ E Cf I back z z' u) (trpNu I) := by
  refine MeasureTheory.Integrable.of_bound ?_ (|charge N| * (16 / Step.dFlat N ^ 2) + ((N : ℝ) - 1)⁻¹ * Cf) ?_
  · have hg : Measurable (fun u : ℝ => ((z, z'), u)) := measurable_const.prodMk measurable_id
    have hm : Measurable (fun u => trpG χ E Cf I back z z' u) :=
      Measurable.comp (g := fun x : (Phase × Phase) × ℝ => trpG χ E Cf I back x.1.1 x.1.2 x.2)
        (f := fun u : ℝ => ((z, z'), u)) (trpg_meas hE I ht χ hχ back hN2) hg
    exact hm.aestronglyMeasurable
  · refine ae_of_all _ fun u => ?_
    rw [Real.norm_of_nonneg (trpg_bd hE I ht χ hχ back hN2 z z' u).1]
    exact (trpg_bd hE I ht χ hχ back hN2 z z' u).2

/-- Joint integrability of the integrand in the second mark and the time. -/
theorem trpg_prod_int {N : ℕ} {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) (I : Step N) (ht : I.InTime E.T)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (back : Bool) (hN2 : 2 ≤ N) (z : Phase) :
    Integrable (fun p : Phase × ℝ => trpG χ E Cf I back z p.1 p.2)
      ((RepulsiveChaos.markLaw E.f (I.from' back)).prod (trpNu I)) := by
  haveI : IsProbabilityMeasure (RepulsiveChaos.markLaw E.f (I.from' back)) :=
    (dns_markLaw_facts hE.data.toDensData _ (trp_from_padded hE I ht back)).1
  have hg : Measurable (fun p : Phase × ℝ => ((z, p.1), p.2)) :=
    (measurable_const.prodMk measurable_fst).prodMk measurable_snd
  have hm : Measurable (fun p : Phase × ℝ => trpG χ E Cf I back z p.1 p.2) :=
    Measurable.comp (g := fun x : (Phase × Phase) × ℝ => trpG χ E Cf I back x.1.1 x.1.2 x.2)
      (f := fun p : Phase × ℝ => ((z, p.1), p.2)) (trpg_meas hE I ht χ hχ back hN2) hg
  refine MeasureTheory.Integrable.of_bound hm.aestronglyMeasurable (|charge N| * (16 / Step.dFlat N ^ 2) + ((N : ℝ) - 1)⁻¹ * Cf) ?_
  refine ae_of_all _ fun p => ?_
  rw [Real.norm_of_nonneg (trpg_bd hE I ht χ hχ back hN2 z p.1 p.2).1]
  exact (trpg_bd hE I ht χ hχ back hN2 z p.1 p.2).2

/-- Pointwise bound of the nonnegative weight of the single-source impulse. -/
theorem trpg_Y_norm_le {N : ℕ} {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) (I : Step N)
    (ht : I.InTime E.T) (χ : ℝ → ℝ) (back : Bool) (hN2 : 2 ≤ N) (u : ℝ) (z z' : Phase) :
    ‖charge N • outForce χ E.ζ (E.ε N) (Step.dFlat N)
        ((I.path E back (ro_cl (I.from' back) (I.to' back) u) z).1
          - (I.path E back (ro_cl (I.from' back) (I.to' back) u) z').1)
      - ((N : ℝ) - 1)⁻¹ • RepulsiveChaos.E E.f (ro_cl (I.from' back) (I.to' back) u)
          (I.path E back (ro_cl (I.from' back) (I.to' back) u) z).1‖
      ≤ trpG χ E Cf I back z z' u := by
  have hE1 := ro_E_bound hE.data (trp_ro_padded hE I ht back u)
    (I.path E back (ro_cl (I.from' back) (I.to' back) u) z).1
  have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hNi : 0 ≤ ((N : ℝ) - 1)⁻¹ := inv_nonneg.mpr (by linarith)
  unfold trpG
  refine (norm_sub_le _ _).trans ?_
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hNi]
  have := mul_le_mul_of_nonneg_left hE1 hNi
  linarith

/-- The step is contained in the step interval, for a clamped time. -/
theorem trpg_uIoc_sub {N : ℕ} {I : Step N} {T : ℝ} (ht : I.InTime T) (back : Bool) {τ : ℝ}
    (hτ : τ ∈ uIcc (I.from' back) (I.to' back)) : uIoc (I.from' back) τ ⊆ Ioc I.a I.b := by
  obtain ⟨-, -, he, -⟩ := price_step_ends ht back
  have hab : I.a ≤ I.b := ht.order
  have h1 : uIcc (I.from' back) τ ⊆ uIcc I.a I.b := by
    rw [Set.uIcc_of_le hab, ← he]
    exact Set.uIcc_subset_uIcc left_mem_uIcc hτ
  rw [← Set.uIoc_of_le hab]
  exact uIoc_subset_uIoc_of_uIcc_subset_uIcc h1

/-- The single-source impulse is dominated pointwise in time by the integral of `trpG` over the step. -/
theorem trpg_pk_le {N : ℕ} {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) (I : Step N) (ht : I.InTime E.T)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (back : Bool) (hN2 : 2 ≤ N) (t : ℝ) (z z' : Phase) :
    ‖trpPK I E χ back t z z'‖ ≤ ∫ u, trpG χ E Cf I back z z' u ∂(trpNu I) := by
  have hτ : ro_cl (I.from' back) (I.to' back) t ∈ uIcc (I.from' back) (I.to' back) :=
    ro_mem_uIcc _ _ t
  have hsub := trpg_uIoc_sub ht back hτ
  have hG := trpg_int hE I ht χ hχ back hN2 z z'
  have hGo : IntegrableOn (fun u => trpG χ E Cf I back z z' u) (Ioc I.a I.b) := hG
  have hlen : |I.to' back - I.from' back| ≤ I.h := (price_step_ends ht back).2.2.2
  have hxI : ∀ x ∈ uIoc (I.from' back) (ro_cl (I.from' back) (I.to' back) t),
      x ∈ uIcc (I.from' back) (I.to' back) := fun x hx =>
    Set.uIcc_subset_uIcc left_mem_uIcc hτ (Set.uIoc_subset_uIcc hx)
  have hmain : ‖∫ u in I.from' back..ro_cl (I.from' back) (I.to' back) t,
      ((ro_cl (I.from' back) (I.to' back) t - u) / I.h) •
        (charge N • outForce χ E.ζ (E.ε N) (Step.dFlat N)
          ((I.path E back (ro_cl (I.from' back) (I.to' back) u) z).1
            - (I.path E back (ro_cl (I.from' back) (I.to' back) u) z').1)
          - ((N : ℝ) - 1)⁻¹ • RepulsiveChaos.E E.f (ro_cl (I.from' back) (I.to' back) u)
            (I.path E back (ro_cl (I.from' back) (I.to' back) u) z).1)‖
      ≤ ∫ u, trpG χ E Cf I back z z' u ∂(trpNu I) := by
    rw [intervalIntegral.norm_integral_eq_norm_integral_uIoc]
    refine (norm_integral_le_of_norm_le (hGo.mono_set hsub) ?_).trans ?_
    · refine (ae_restrict_iff' measurableSet_uIoc).2 (ae_of_all _ fun x hx => ?_)
      rw [norm_smul]
      have hw := trp_weight_le hτ (hxI x hx) hlen
      exact le_trans (mul_le_mul hw (trpg_Y_norm_le hE I ht χ back hN2 x z z') (norm_nonneg _) zero_le_one)
        (le_of_eq (one_mul _))
    · exact setIntegral_mono_set hGo ((ae_of_all _ fun u => (trpg_bd hE I ht χ hχ back hN2 z z' u).1))
        (ae_of_all _ fun x hx => hsub hx)
  unfold trpPK impulseVec
  dsimp only
  exact hmain

/-- The total length of the time measure of a step is at most `h`. -/
theorem trpNu_real_le {N : ℕ} {T : ℝ} {I : Step N} (ht : I.InTime T) : (trpNu I).real univ ≤ I.h := by
  unfold trpNu
  rw [Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc,
    ENNReal.toReal_ofReal (by linarith [ht.order])]
  linarith [ht.length]

end ChaosF.Proofs
