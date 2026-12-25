module

public import ChaosF.Section7.Proofs.HatTestsFixedHits

/-! # Simultaneous conditional hits on a short suffix -/

@[expose] public section
namespace ChaosF.Proofs
open Set Metric MeasureTheory S6 S7
open scoped ENNReal

set_option maxHeartbeats 700000 in
theorem arr_hat_partner_short_branch_hits (Cf : ℝ) (hCf : 0 ≤ Cf) :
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
      (r : {e // p e} → ℝ) (b' ρ u D : ℝ)
      (hbb' : L.I.b ≤ b') (hb'T : b' ≤ L.T')
      (hρ : 0 < ρ) (hu0 : 0 < u) (hD : 0 ≤ D)
      (hrρ : ∀ e, r e ≤ ρ) (hspan : (b' - L.I.b) * u ≤ D * ρ)
      (hsp : ∀ e : {e // p e}, spd F L false Zh (M e).1 (M e).2 ≤ u) (hr : ∀ e, 0 < r e) (hrR : ∀ e, 2*r e ≤ scRf N/2)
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
          ∃ t ∈ Icc L.I.b b', ‖ypos F L false (Z ω) (M e).1 (M e).2 t +
            (if b e then Qhat F L χ Zh (Z ω) (M e).1 (M e).2 t else 0)‖ ≤ r e} ≤
        ∏ e : {e // p e}, ENNReal.ofReal
          ((512 * B * (volume (ball (0:Pos) 1)).toReal) * (5*D+1) * (ρ/scRf N) * (r e / scRf N)^2) := by
  classical
  obtain ⟨K,hK,hfixed⟩ := hat_tests_fixed_time Cf hCf
  refine ⟨K,hK,?_⟩
  intro F N n L χ P Bs T pad cf h Λ hL hOut hτ hτs hR hRτ hsmall hexp hgeom
    Zh M hM ξ p _ r b' ρ u D hbb' hb'T hρ hu0 hD hrρ hspan hsp hr hrR hd hs hRbf hfast b hrow hQ g hg hp ν _ B hB hgB hu
  let Z := fun ω => shift Zh (glue M ξ ω)
  let W (e : {e // p e}) := spd F L false Zh (M e).1 (M e).2
  let Y (e : {e // p e}) (ω : Fin n → Pos × Pos) (t : ℝ) :=
    ypos F L false (Z ω) (M e).1 (M e).2 t +
      (if b e then Qhat F L χ Zh (Z ω) (M e).1 (M e).2 t else 0)
  let E := {ω | ∀ e : {e // p e},
    scBf N/2 ≤ spd F L false (Z ω) (M e).1 (M e).2 ∧
    ∃ t ∈ Icc L.I.b b', ‖Y e ω t‖ ≤ r e}
  let J := fun _ : {e // p e} => Icc L.I.b b'
  have hJ (e : {e // p e}) : MeasurableSet (J e) := measurableSet_Icc
  have hJsub (e : {e // p e}) : J e ⊆ Icc L.I.b b' := Subset.rfl
  have hI : Icc L.I.b b' ⊆ Icc L.I.b L.T' := Icc_subset_Icc le_rfl hb'T
  let C := 512*B*(volume (ball (0:Pos) 1)).toReal
  have hC : 0 ≤ C := by unfold C; positivity
  choose V hV hVe using
    fun e : {e // p e} => hat_tests_branch_path L χ Zh P Bs T pad Cf cf h hL (M e).1 (M e).2 (b e)
  let Y' (e : {e // p e}) (q : (Fin n → Pos × Pos) × ℝ) := V e (Z q.1,q.2)
  have hYm (e : {e // p e}) : Measurable (Y' e) :=
    (hV e).comp (((probe_glue_shift_meas Zh M ξ).comp measurable_fst).prodMk measurable_snd)
  have heq (e : {e // p e}) (ω : Fin n → Pos × Pos) (t : ℝ) (ht : t ∈ Icc L.I.b L.T') :
      Y' e (ω,t) = Y e ω t := hVe e (Z ω) t ht
  letI (i : Fin n) : IsProbabilityMeasure (volume.withDensity (g i)) := hp i
  let μ := (Measure.pi fun i => (volume.withDensity (g i)).prod (ν i))
  have hcρ : 0 ≤ C * (ρ/scRf N)^3 := by positivity
  have H := hat_tests_branch_occupation μ Y' hYm L.I.b b' J hJ hJsub E r
    (fun _ => 5*u) ρ (C * (ρ/scRf N)^3) (5*D) hρ hcρ (by positivity) hr hrρ
    (fun _ => mul_pos (by norm_num) hu0)
  have H' : μ E ≤ ∏ e : {e // p e}, ENNReal.ofReal
      (C * (ρ / scRf N) ^ 3 * (5 * D + 1) * (r e / ρ) ^ 2) := by
    refine H ?_ ?_ ?_ ?_ ?_
    · intro e
      rw [show J e = Icc L.I.b b' by rfl, Real.volume_Icc]
      apply ENNReal.ofReal_le_ofReal
      exact (le_div_iff₀ (by positivity : 0 < 5*u)).2 (by linarith)
    · intro ω hω e
      obtain ⟨t,ht,hy⟩ := (hω e).2
      exact ⟨t,ht,(heq e ω t (hI ht)).symm ▸ hy⟩
    · intro ω hω e s hs' t ht' hst
      rw [heq _ _ _ (hI ht'), heq _ _ _ (hI hs')]
      refine (hat_tests_motion L χ Zh P Bs T pad Cf cf h hL hexp hs hRbf (glue M ξ ω)
        (probe_glue_unit M ξ ω) (M e).1 (M e).2 (hω e).1 (b e)
        (fun hb v hv => (hQ e hb _ (probe_glue_unit M ξ ω) v hv).2)
        s (hI hs') t (hI ht') hst).trans ?_
      exact mul_le_mul_of_nonneg_right (by linarith [hsp e]) (sub_nonneg.mpr hst)
    · exact fun _ _ _ _ ht _ => ht
    · intro t ht
      have hset : {ω | ∀ e, ‖Y' e (ω,t e)‖ ≤ 2*r e} =
          {ω | ∀ e, Y e ω (t e) ∈ closedBall 0 (2*r e)} := by
        ext ω
        simp only [mem_setOf_eq, mem_closedBall, dist_zero_right]
        exact forall_congr' (fun e => by rw [heq e ω (t e) (hI (ht e))])
      rw [hset]
      refine (hfixed L χ P Bs T pad cf h hL hOut hτ hτs hR hRτ hsmall hexp hgeom
        Zh M hM ξ p t (fun e => 2*r e) (fun e => hI (ht e)) b hrow g hg hp ν
        (ENNReal.ofReal B) hgB hu).trans_eq ?_
      apply Finset.prod_congr rfl
      intro e _
      rw [hat_tests_cube_factor B (scRf N) (2*r e) hB hR
        (mul_nonneg (by norm_num) (hr e).le)]
      unfold C
      congr 1
      field_simp
      ring
  refine H'.trans_eq ?_
  apply Finset.prod_congr rfl
  intro e _
  unfold C
  congr 1
  field_simp

end ChaosF.Proofs
