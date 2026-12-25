module

public import ChaosF.Section7.Proofs.ArrHatCompare
public import ChaosF.Section7.Proofs.ArrExtIndep

/-! # A translated fine test conditioned on untouched exterior colours -/

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7 Classical Metric
open scoped ENNReal

/-- The resampling changes only the target index of each pair, none of
which belongs to the exterior colours. After that conditional step the
reconstructed array has its exact product law. The local cylindric cost
is allowed to depend on the exterior colours throughout. -/
theorem w2_hat_ext_compare {N n k : ℕ} {F : Pred} {L : Restart N} {P : Prof} {χ : ℝ → ℝ}
    {Bs : ℕ → ℝ} {T pad Cf cf R : ℝ} (hP : P.Ok) (hχ : RadialCutoff χ)
    (h : F.Setup L.I.a P Bs T pad Cf cf N) (hL : L.Ok F R)
    (hexp : Real.exp (max 1 Cf * scTau N) ≤ 2) (hR : 32 * scRf N ≤ scBf N)
    (hpad : scTau N ≤ pad/2) (r : ℝ) (hrR : 2*r ≤ scRf N/2)
    (hhat : IsProbabilityMeasure (F.hatLaw N L.I.a))
    (hprob : ∀ z, IsProbabilityMeasure (F.offLaw N L.I.a z))
    (hu : ∀ z, F.offLaw N L.I.a z {ξ | 1 < ‖ξ‖} = 0)
    (hden : ∀ z, 0 < F.hatDens N L.I.a z)
    (hν₀ : IsProbabilityMeasure (RepulsiveChaos.markLaw F.E.f L.I.a))
    (J : Finset (Fin N)) (Q Q' : Config N → (Fin (n+2) → Phase) → Prop)
    (hq : MeasurableSet {p : Config N × (Fin (n+2) → Phase) | Q' p.1 p.2})
    (hJ : ∀ X Y : Config N, (∀ i ∈ J, X i = Y i) → Q' X = Q' Y)
    (hq' : ∀ Z w (ξ : Pos), ‖ξ‖ ≤ 3 → Q Z w → Q' Z
      (Function.update w 1 ((w 1).1 + scRf N • ξ, (w 1).2)))
    (M : Fin k → Fin (n+2) → Fin N) (hM : Function.Injective (Function.uncurry M))
    (hdis : ∀ e i, M e i ∉ J)
    (a : ℝ≥0∞)
    (H : ∀ p : arr_hat_Space N,
        (∀ e, arr_hat_event F L Bs χ r (Q (shift p.1 p.2)) (M e) p) →
        MeasurableSet {p | ∀ e, arr_hat_visit F L χ r (M e 1) (M e 0) p} →
        arr_hat_cond F L.I.a (Finset.univ.image fun e => M e 1)
          {p | ∀ e, arr_hat_visit F L χ r (M e 1) (M e 0) p} p ≤ a^k) :
    curJointLaw F N L.I.a (⋂ e, {p | arr_hat_event F L Bs χ r (Q (shift p.1 p.2)) (M e) p}) ≤
      (a * ⨆ Z : Config N, (Measure.pi fun _ : Fin (n+2) => RepulsiveChaos.markLaw F.E.f L.I.a)
        (arr_probe_coarse N F L.I.a L.I.b L.T' (Q' Z)))^k := by
  let s := L.I.a
  letI : IsProbabilityMeasure (RepulsiveChaos.markLaw F.E.f s) := hν₀
  have hmap := (cur_joint_array_maps s P hP Bs T pad Cf cf h hhat hprob hden).2
  let Y := fun p : arr_hat_Space N => shift p.1 p.2
  have hY : Measurable Y := by unfold Y shift; fun_prop
  let ν := RepulsiveChaos.markLaw F.E.f s
  let E (Z : Config N) := arr_probe_coarse N F s L.I.b L.T' (Q' Z)
  let S := Finset.univ.image fun e => M e 1
  let A := {p | ∀ e, arr_hat_visit F L χ r (M e 1) (M e 0) p}
  let V := {Z : Config N | ∀ e, (fun a => Z (M e a)) ∈ E Z}
  have hA : MeasurableSet A := by
    unfold A
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun e => arr_hat_visit_meas hP hχ h hL (M e 1) (M e 0) r
  have hE : MeasurableSet {p : Config N × (Fin (n+2) → Phase) | p.2 ∈ E p.1} := by
    have htr : MeasurableSet (arr_probe_coarse N F s L.I.b L.T' (n:=n) (fun _ => True)) :=
      arr_probe_coarse_meas s P Bs T pad Cf cf h hpad _ _ _ (by simp)
    convert hq.inter (htr.preimage measurable_snd) using 1
    ext p
    simp [E,arr_probe_coarse]
  have hV : MeasurableSet V := by
    unfold V
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun e => hE.preimage (measurable_id.prodMk
      (measurable_pi_iff.mpr fun i => measurable_pi_apply (M e i)))
  have hν : curJointLaw F N s (Y ⁻¹' V) ≤
      (⨆ Z : Config N, (Measure.pi fun _ : Fin (n+2) => ν) (E Z))^k := by
    rw [← Measure.map_apply hY hV,hmap]
    exact arr_ext_indep ν J E hE (fun X Y he => by unfold E; rw [hJ X Y he]) M hM hdis
  rw [mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hν bot_le)
  refine arr_hat_conditional s P hP Bs T pad Cf cf h hhat hprob S _ A _ hA
    (hV.preimage hY) (fun p hp e =>
      (show arr_hat_event F L Bs χ r (Q (shift p.1 p.2)) (M e) p from mem_iInter.mp hp e).2.2.1) _ ?_
  intro p hp
  have hw (e) : arr_hat_event F L Bs χ r (Q (shift p.1 p.2)) (M e) p := mem_iInter.mp hp e
  letI : ∀ i, IsProbabilityMeasure (F.offLaw N s (p.1 i)) := fun i => hprob _
  have hbc : arr_hat_cond F s S (Y ⁻¹' V) p = 1 := by
    unfold arr_hat_cond
    rw [← measure_univ (μ := Measure.pi fun i => F.offLaw N s (p.1 i))]
    apply measure_congr
    filter_upwards [op_unit_ae (ν := fun i => F.offLaw N s (p.1 i)) (fun i => hu _)] with η hη
    refine ⟨fun _ => mem_univ _,fun _ e => ?_⟩
    obtain ⟨hξ,hg,hv,He⟩ := hw e
    have ha (i) : ‖arr_hat_mix S p.2 η i‖ ≤ 1 := by
      unfold arr_hat_mix
      split <;> [exact hη i;exact hξ i]
    have hsame : ∀ i ∈ J, shift p.1 (arr_hat_mix S p.2 η) i = shift p.1 p.2 i := by
      intro i hi
      have hnot : i ∉ S := by
        rintro hs
        obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp hs
        exact hdis e 1 hi
      simp [shift,arr_hat_mix,hnot]
    refine ⟨?_,arr_hat_coarse_pair h hL hexp hR hrR p.1 p.2 _ hξ ha _ _ hg hv⟩
    change Q' (shift p.1 (arr_hat_mix S p.2 η)) (fun i => shift p.1 (arr_hat_mix S p.2 η) (M e i))
    rw [hJ _ _ hsame]
    unfold S
    rw [arr_hat_update M hM]
    exact hq' _ _ _ ((norm_sub_le _ _).trans (by linarith [hξ (M e 1),hη (M e 1)])) He
  rw [hbc,mul_one]
  exact H p hw hA

end ChaosF.Proofs
