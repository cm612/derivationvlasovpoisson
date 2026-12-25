module

public import ChaosF.Section7.Proofs.ArrProbeSets
public import ChaosF.Section7.Proofs.ArrProbeWindow
public import ChaosF.Section7.Proofs.PthWorkScales
public import ChaosF.Section7.Proofs.SignedTubeMass

/-! # The coarse two-label mean at a prescribed speed scale -/

@[expose] public section

namespace ChaosF.Proofs

open S6 Set MeasureTheory
open scoped ENNReal

private theorem arr_visit_fin_two {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p : Ω → Ω → Prop) (D : ℝ≥0∞)
    (V : Set Ω) (hV : MeasurableSet V)
    (hm : MeasurableSet {w : Fin 2 → Ω | p (w 0) (w 1)})
    (h : ∀ x, μ {y | p x y} ≤ D) :
    (Measure.pi fun _ : Fin 2 => μ) {w | w 0 ∈ V ∧ p (w 0) (w 1)} ≤ D * μ V := by
  let e := MeasurableEquiv.piFinTwo (fun _ : Fin 2 => Ω)
  have he := measurePreserving_piFinTwo (fun _ : Fin 2 => μ)
  let A : Set (Ω × Ω) := {z | z.1 ∈ V ∧ p z.1 z.2}
  have hA' : e ⁻¹' A = {w | w 0 ∈ V ∧ p (w 0) (w 1)} := rfl
  have hA : MeasurableSet A := by
    have hc : e.symm ⁻¹' (e ⁻¹' A) = A := by ext; simp
    rw [← hc,hA']
    exact e.symm.measurable ((measurable_pi_apply 0 hV).inter hm)
  rw [← hA', he.measure_preimage hA.nullMeasurableSet, Measure.prod_apply hA]
  calc
    _ ≤ ∫⁻ x, V.indicator (fun _ => D) x ∂μ := by
      apply lintegral_mono
      intro x
      by_cases hx : x ∈ V
      · simpa only [A,preimage_setOf_eq,mem_setOf_eq,hx,true_and,indicator_of_mem] using h x
      · simp [A,hx]
    _ = D * μ V := by rw [lintegral_indicator hV,lintegral_const,Measure.restrict_apply_univ]

private theorem arr_visit_velocity {F : Pred} {N : ℕ} (s : ℝ) (P : Prof)
    (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N)
    (w₀ w₁ : Phase) (t : ℝ) (ht : t ∈ Icc F.α F.θ) :
    ‖(F.E.φ t s w₀ - F.E.φ t s w₁).2 -
      (F.E.φ F.α s w₀ - F.E.φ F.α s w₁).2‖ ≤ 2*Cf*scTau N := by
  let i : Fin N := ⟨0,by have := h.two; omega⟩
  let j : Fin N := ⟨1,by have := h.two; omega⟩
  let Z : Config N := fun k => if k = i then w₀ else w₁
  have hji : j ≠ i := fun he => Nat.one_ne_zero (congrArg Fin.val he)
  simpa only [Pred.rel,Pred.path,Z,ite_eq_left rfl,ite_eq_right hji] using
    cap_rel_vel_bound s Z P Bs T pad Cf cf h i j t ht

theorem arr_visit_mean_restrict (P : Prof) (_hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s b T' : ℝ),
      N₀ ≤ N → F.Setup s P Bs T pad Cf cf N → ∀ U : ℝ, scBf N / 4 ≤ U →
      ∀ V : Set Phase, MeasurableSet V →
      (Measure.pi fun _ : Fin 2 => RepulsiveChaos.markLaw F.E.f s)
        (arr_probe_coarse N F s b T' (fun w =>
          w 0 ∈ V ∧ ‖(F.E.φ F.α s (w 0) - F.E.φ F.α s (w 1)).2‖ ≤ 4*U)) ≤
        ENNReal.ofReal (C*scTau N*scRf N^2*U^4) * RepulsiveChaos.markLaw F.E.f s V := by
  obtain ⟨N₁,hpad⟩ := arr_probe_window P Bs T pad Cf cf
  obtain ⟨N₂,hscales⟩ := pth_work_scales Cf
  let D := coarseMassK Cf cf + Cf*RepulsiveChaos.spatialBallConstant^2
  let C := 1+216*max 0 D*20^2*5^4
  have hC : 0 < C := by
    have : 0 ≤ max 0 D := le_max_left _ _
    dsimp [C]
    positivity
  refine ⟨C,hC,N₁+N₂,?_⟩
  intro F N s b T' hN h U hU V hV
  have hτpad := (hpad F N s (by omega) h).1
  have hsmall := (hscales N (by omega) h.two).1
  have hCf := h.env.data.C_pos
  have hpn : 0 < pad := h.env.data.pad_pos
  have hn₁ : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by have := h.two; omega)
  have hn : 0 < (N:ℝ) := zero_lt_one.trans_le hn₁
  have hτ : 0 < scTau N := Real.rpow_pos_of_pos hn _
  have hτ₁ : scTau N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn₁ (by norm_num [eta])
  have hR : 0 < scRf N := Real.rpow_pos_of_pos hn _
  have hB : 0 < scBf N := Real.rpow_pos_of_pos hn _
  have hB₁ : scBf N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn₁ (by norm_num [eta])
  have hU₀ : 0 < U := (by positivity : 0 < scBf N / 4).trans_le hU
  have hratio : 0 ≤ scRf N / scTau N := div_nonneg hR.le hτ.le
  have hdrop : 2*Cf*scTau N ≤ U := by linarith
  have hball : 20*scRf N ≤ ((F.α+scTau N)-F.α)*(5*U) := by
    have hv : 20*(scRf N/scTau N) ≤ 5*U := by nlinarith [mul_nonneg hCf.le hτ.le]
    have hh := (div_le_iff₀ hτ).mp (show (20*scRf N)/scTau N ≤ 5*U by rwa [mul_div_assoc])
    linarith only [hh, show (F.α+scTau N-F.α)*(5*U) = 5*U*scTau N by ring]
  have hw (j : ℝ) (hj : j ∈ Icc F.α (F.α+scTau N)) :
      j ∈ paddedWindow F.E.T pad :=
    ⟨by linarith [h.ok.start,hj.1],by linarith [h.ok.order,h.ok.stop,hj.2]⟩
  have hwin : Icc F.α F.θ ⊆ Icc F.α (F.α+scTau N) :=
    fun _ ht => ⟨ht.1,by linarith [ht.2,h.ok.length]⟩
  have hwSmall : Cf*((F.α+scTau N)-F.α)^2 ≤ 1/4 := by
    rw [add_sub_cancel_left]
    have hnon : 0 ≤ Cf*scTau N := by positivity
    have hprod := mul_le_mul_of_nonneg_left hτ₁ hnon
    nlinarith
  let μ := RepulsiveChaos.markLaw F.E.f s
  have hs := hw s (hwin h.mem)
  have : IsProbabilityMeasure μ := (RepulsiveChaos.markLaw_facts h.env.data.toRepulsive s hs).1
  let p := fun w₀ w₁ : Phase =>
    ‖(F.E.φ F.α s w₀ - F.E.φ F.α s w₁).2‖ ≤ 4*U ∧
      scBf N / 4 ≤ ‖(F.E.φ F.α s w₀ - F.E.φ F.α s w₁).2‖ ∧
      ∃ t ∈ Icc F.α F.θ, b-scRf N/scBf N ≤ t ∧ t ≤ T'+scRf N/scBf N ∧
        ‖(F.E.φ t s w₀ - F.E.φ t s w₁).1‖ ≤ 20*scRf N
  have hQ : MeasurableSet {w : Fin 2 → Phase |
      ‖(F.E.φ F.α s (w 0) - F.E.φ F.α s (w 1)).2‖ ≤ 4*U} := by
    have hc := (coarse_reference_transport h.env.data h.env.flow hs
      (hw F.α (hwin ⟨le_rfl,h.ok.order⟩))).1
    exact measurableSet_le (((hc.comp (continuous_apply 0)).sub
      (hc.comp (continuous_apply 1))).snd.norm.measurable) measurable_const
  have heq : arr_probe_coarse N F s b T' (fun w : Fin 2 → Phase =>
      w 0 ∈ V ∧ ‖(F.E.φ F.α s (w 0)-F.E.φ F.α s (w 1)).2‖ ≤ 4*U) =
      {w | w 0 ∈ V ∧ p (w 0) (w 1)} := by
    ext w
    simp only [arr_probe_coarse, mem_setOf_eq, p, and_assoc]
  rw [heq]
  refine arr_visit_fin_two μ p _ V hV (arr_probe_coarse_meas s P Bs T pad Cf cf h hτpad b T' _ hQ) ?_
  intro w₀
  have hsub : {w₁ | p w₀ w₁} ⊆ {w₁ : Phase | ∃ t ∈ Icc F.α (F.α+scTau N),
      ‖(F.E.φ t s w₀).1-(F.E.φ t s w₁).1‖ ≤ 20*scRf N ∧
      ‖(F.E.φ t s w₀).2-(F.E.φ t s w₁).2‖ ≤ 5*U} := by
    rintro w₁ ⟨hu,_,t,ht,_,_,hr⟩
    have hvel := arr_visit_velocity s P Bs T pad Cf cf h w₀ w₁ t ht
    refine ⟨t,hwin ht,hr,?_⟩
    have htri := norm_sub_le ((F.E.φ t s w₀ - F.E.φ t s w₁).2 -
      (F.E.φ F.α s w₀ - F.E.φ F.α s w₁).2)
      (- (F.E.φ F.α s w₀ - F.E.φ F.α s w₁).2)
    rw [sub_neg_eq_add,sub_add_cancel,norm_neg] at htri
    exact htri.trans (by linarith)
  have hμ : μ ≤ ENNReal.ofReal 1 • RepulsiveChaos.markLaw F.E.f s := by change μ ≤ _; simp [μ]
  refine ((measure_mono hsub).trans
    (S7.signed_tube_mass h.env.data h.env.flow hs (fun _ ht => hw _ ht)
      hwSmall (by positivity) (by positivity) hball μ 1 zero_le_one hμ w₀)).trans ?_
  apply ENNReal.ofReal_le_ofReal
  have hD : 0 ≤ D := add_nonneg (coarseMassK_nonneg Cf cf hCf.le) (by positivity)
  rw [add_sub_cancel_left, mul_one]
  change 216*D*(scTau N*(20*scRf N)^2*(5*U)*min 1 ((5*U)^3)) ≤ _
  calc
    _ ≤ 216*(max 0 D)*(scTau N*(20*scRf N)^2*(5*U)*((5*U)^3)) := by
      have hm : 0 ≤ min 1 ((5*U)^3) := le_min zero_le_one (by positivity)
      gcongr
      · exact le_max_right (0:ℝ) D
      · exact min_le_right (1:ℝ) ((5*U)^3)
    _ = (216*max 0 D*20^2*5^4)*scTau N*scRf N^2*U^4 := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ hτ.le
      dsimp [C]
      linarith

theorem arr_visit_mean (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s b T' : ℝ),
      N₀ ≤ N → F.Setup s P Bs T pad Cf cf N → ∀ U : ℝ, scBf N / 4 ≤ U →
      (Measure.pi fun _ : Fin 2 => RepulsiveChaos.markLaw F.E.f s)
        (arr_probe_coarse N F s b T' (fun w =>
          ‖(F.E.φ F.α s (w 0) - F.E.φ F.α s (w 1)).2‖ ≤ 4*U)) ≤
        ENNReal.ofReal (C*scTau N*scRf N^2*U^4) := by
  obtain ⟨C,hC,N₀,hh⟩ := arr_visit_mean_restrict P hP Bs T pad Cf cf
  refine ⟨C,hC,N₀,?_⟩
  intro F N s b T' hN h U hU
  have hs : s ∈ paddedWindow F.E.T pad := by
    have hp := h.env.data.pad_pos
    exact ⟨by linarith [h.ok.start,h.mem.1],by linarith [h.ok.stop,h.mem.2]⟩
  haveI := (RepulsiveChaos.markLaw_facts h.env.data.toRepulsive s hs).1
  simpa only [mem_univ,true_and,measure_univ,mul_one] using
    hh F N s b T' hN h U hU univ MeasurableSet.univ

end ChaosF.Proofs
