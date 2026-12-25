module

public import ChaosF.Section7.Proofs.HatTestsBranchPath
public import ChaosF.Section7.Proofs.HatTestsBranchOccupation
public import ChaosF.Section7.Proofs.HatTestsGeometry

/-! # Actual conditional hit bounds for disjoint tested rows -/

@[expose] public section
namespace ChaosF.Proofs
open Set Metric MeasureTheory S6 S7
open scoped ENNReal

set_option maxHeartbeats 700000 in
theorem hat_tests_fixed_branch_hits (Cf : ℝ) (hCf : 0 ≤ Cf) :
    ∃ K : ℝ, 0 < K ∧ ∀ {F : Pred} {N n : ℕ} (L : Restart N) (χ : ℝ → ℝ)
      (P : Prof) (Bs : ℕ → ℝ) (T pad cf : ℝ) (h : F.Setup L.I.a P Bs T pad Cf cf N)
      {Λ : ℝ} (hL : L.Ok F Λ) (hOut : L.Outer)
      (hτ : 0 < scTau N) (hτs : scTau N ≤ min 1 (pad/2))
      (hR : 0 < scRf N) (hRτ : scRf N ≤ scTau N)
      (hsmall : 2*K*scTau N*T0 L ≤ scRf N)
      (hexp : Real.exp (max 1 Cf*scTau N) ≤ 2)
      (hgeom : 4*scTau N+2*((8748*max 0 (Bs 1)+364)/gz 1 N+6*Cf*scTau N^2) ≤ 1/4)
      (Zh : Config N) (M : Fin n → Fin N × Fin N) (hM : IsMatching M) (ξ : Fin N → Pos)
      (p : Fin n → Prop) [DecidablePred p]
      (r : {e // p e} → ℝ) (hr : ∀ e, 0 < r e) (hrR : ∀ e, 2*r e ≤ scRf N/2)
      (hd : 2*Cf*scTau N ≤ scBf N/8)
      (hs : 2*Cf*scTau N+2*(scRf N/scTau N) ≤ scBf N/2) (hRbf : 16*scRf N ≤ scBf N)
      (hfast : ∀ e : {e // p e}, scBf N/4 ≤ spd F L false Zh (M e).1 (M e).2)
      (b : {e // p e} → Bool)
      (hrow : ∀ e : {e // p e}, b e = true → let i := (M e).1; let j := (M e).2
        (4320*max 0 (Bs 1)) *
          (∑ k ∈ (Finset.univ.erase i).erase j,
            (F.Bw L.I.a Zh (Icc L.I.b L.T') i k+F.Bw L.I.a Zh (Icc L.I.b L.T') j k)) ≤ 1/4)
      (hQ : ∀ e : {e // p e}, b e = true → ∀ η : Fin N → Pos, (∀ i, ‖η i‖ ≤ 1) →
        ∀ t ∈ Icc L.I.b L.T', ‖Qhat F L χ Zh (shift Zh η) (M e).1 (M e).2 t‖ ≤ scRf N/2 ∧
          ‖deriv (Qhat F L χ Zh (shift Zh η) (M e).1 (M e).2) t‖ ≤
            spd F L false Zh (M e).1 (M e).2)
      (g : Fin n → Pos → ℝ≥0∞) (hg : ∀ i, Measurable (g i))
      (hp : ∀ i, IsProbabilityMeasure (volume.withDensity (g i)))
      (ν : Fin n → Measure Pos) [∀ i, IsProbabilityMeasure (ν i)]
      (B : ℝ) (hB : 0 ≤ B) (hgB : ∀ i x, g i x ≤ ENNReal.ofReal B) (hu : ∀ i x, 1 < ‖x‖ → g i x = 0),
      let Z := fun ω => shift Zh (glue M ξ ω)
      (Measure.pi fun i => (volume.withDensity (g i)).prod (ν i))
        {ω | ∀ e : {e // p e},
          scBf N/2 ≤ spd F L false (Z ω) (M e).1 (M e).2 ∧
          ∃ t ∈ Icc L.I.b L.T', ‖ypos F L false (Z ω) (M e).1 (M e).2 t +
            (if b e then Qhat F L χ Zh (Z ω) (M e).1 (M e).2 t else 0)‖ ≤ r e} ≤
        ∏ e : {e // p e}, ENNReal.ofReal
          ((512*B*(volume (ball (0:Pos) 1)).toReal*1001) * (r e / scRf N)^2) := by
  classical
  obtain ⟨K,hK,hfixed⟩ := hat_tests_fixed_time Cf hCf
  refine ⟨K,hK,?_⟩
  intro F N n L χ P Bs T pad cf h Λ hL hOut hτ hτs hR hRτ hsmall hexp hgeom
    Zh M hM ξ p _ r hr hrR hd hs hRbf hfast b hrow hQ g hg hp ν _ B hB hgB hu
  let Z := fun ω => shift Zh (glue M ξ ω)
  let W (e : {e // p e}) := spd F L false Zh (M e).1 (M e).2
  let Y (e : {e // p e}) (ω : Fin n → Pos × Pos) (t : ℝ) :=
    ypos F L false (Z ω) (M e).1 (M e).2 t +
      (if b e then Qhat F L χ Zh (Z ω) (M e).1 (M e).2 t else 0)
  let E := {ω | ∀ e : {e // p e},
    scBf N/2 ≤ spd F L false (Z ω) (M e).1 (M e).2 ∧
    ∃ t ∈ Icc L.I.b L.T', ‖Y e ω t‖ ≤ r e}
  let J := fun e : {e // p e} =>
    Icc L.I.b L.T' ∩ probeTimeSet (F := F) L.I.a Zh (M e).1 (M e).2
  have hJ (e : {e // p e}) : MeasurableSet (J e) :=
    measurableSet_Icc.inter (probe_time_meas L.I.a Zh P Bs T pad Cf cf h _ _)
  have hJsub (e : {e // p e}) : J e ⊆ Icc L.I.b L.T' := inter_subset_left
  have hw (e : {e // p e}) : 0 < W e := by
    have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N from lt_of_lt_of_le (by decide) h.two)
    have hf : 0 < scBf N := Real.rpow_pos_of_pos hn _
    exact (div_pos hf (by norm_num)).trans_le (hfast e)
  let C := 512*B*(volume (ball (0:Pos) 1)).toReal
  have hC : 0 ≤ C := by unfold C; positivity
  choose D hD hDe using
    fun e : {e // p e} => hat_tests_branch_path L χ Zh P Bs T pad Cf cf h hL (M e).1 (M e).2 (b e)
  let Y' (e : {e // p e}) (q : (Fin n → Pos × Pos) × ℝ) := D e (Z q.1,q.2)
  have hYm (e : {e // p e}) : Measurable (Y' e) :=
    (hD e).comp (((probe_glue_shift_meas Zh M ξ).comp measurable_fst).prodMk measurable_snd)
  have heq (e : {e // p e}) (ω : Fin n → Pos × Pos) (t : ℝ) (ht : t ∈ Icc L.I.b L.T') :
      Y' e (ω,t) = Y e ω t := hDe e (Z ω) t ht
  letI (i : Fin n) : IsProbabilityMeasure (volume.withDensity (g i)) := hp i
  let μ := (Measure.pi fun i => (volume.withDensity (g i)).prod (ν i))
  have h1001 : (1000 : ℝ) + 1 = 1001 := by norm_num
  rw [← h1001]
  change μ E ≤ ∏ e : {e // p e}, ENNReal.ofReal ((C * (1000 + 1)) * (r e / scRf N)^2)
  refine hat_tests_branch_occupation μ Y' hYm L.I.b L.T' J hJ hJsub E r
    (fun e => 5*W e) (scRf N) C 1000 hR hC (by norm_num) hr
    (fun e => by linarith [hrR e]) (fun e => mul_pos (by norm_num) (hw e)) ?_ ?_ ?_ ?_ ?_
  · intro e
    refine (measure_mono (inter_subset_right : J e ⊆ probeTimeSet (F := F) L.I.a Zh (M e).1 (M e).2)).trans ?_
    have H := hat_tests_time_volume L.I.a Zh P Bs T pad Cf cf h (M e).1 (M e).2 hd (hfast e)
    convert H using 1
    congr 1
    change _ = 200*scRf N/W e
    field_simp [(hw e).ne'] <;> ring
  · intro ω hω e
    obtain ⟨t,ht,hy⟩ := (hω e).2
    exact ⟨t,ht,(heq e ω t ht).symm ▸ hy⟩
  · intro ω hω e s hs' t ht' hst
    rw [heq _ _ _ ht', heq _ _ _ hs']
    exact hat_tests_motion L χ Zh P Bs T pad Cf cf h hL hexp hs hRbf (glue M ξ ω)
      (probe_glue_unit M ξ ω) (M e).1 (M e).2 (hω e).1 (b e)
      (fun hb u hu' => (hQ e hb _ (probe_glue_unit M ξ ω) u hu').2) s hs' t ht' hst
  · intro ω _ e t ht hh
    rw [heq _ _ _ ht] at hh
    refine ⟨ht, hat_tests_time_support L.I.a Zh P Bs T pad Cf cf h hexp
      (glue M ξ ω) (probe_glue_unit M ξ ω) (M e).1 (M e).2 t
      ⟨hL.order.trans ht.1, ht.2.trans hL.stop⟩
      (if b e then Qhat F L χ Zh (Z ω) (M e).1 (M e).2 t else 0) ?_ (r e) (hrR e) hh⟩
    by_cases hb : b e = true
    · simpa [hb] using (hQ e hb _ (probe_glue_unit M ξ ω) t ht).1
    · rw [if_neg hb, norm_zero]
      exact div_nonneg hR.le (by norm_num)
  · intro t ht
    have hset : {ω | ∀ e, ‖Y' e (ω,t e)‖ ≤ 2*r e} =
        {ω | ∀ e, Y e ω (t e) ∈ closedBall 0 (2*r e)} := by
      ext ω
      simp only [mem_setOf_eq, mem_closedBall, dist_zero_right]
      exact forall_congr' (fun e => by rw [heq e ω (t e) (ht e)])
    rw [hset]
    refine (hfixed L χ P Bs T pad cf h hL hOut hτ hτs hR hRτ hsmall hexp hgeom
      Zh M hM ξ p t (fun e => 2*r e) ht b hrow g hg hp ν (ENNReal.ofReal B) hgB hu).trans_eq ?_
    apply Finset.prod_congr rfl
    intro e _
    rw [hat_tests_cube_factor B (scRf N) (2*r e) hB hR (mul_nonneg (by norm_num) (hr e).le)]
    unfold C
    congr 1
    ring

end ChaosF.Proofs
