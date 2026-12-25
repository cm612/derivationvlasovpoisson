module

public import ChaosF.Section7.Proofs.ArrHatVisit
public import ChaosF.Section7.Proofs.OutOHatMassFixed
public import ChaosF.Section7.Proofs.ArrExtIndep
public import ChaosF.Section7.Proofs.SignedIncrOffsetDensity
public import ChaosF.Section7.Proofs.SignedIncrSuffixScales
public import ChaosF.Section7.Proofs.CurShiftLaunchScales

/-! # Joint disjoint-tuple bound for translated suffix visits -/

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7 Classical Metric
open scoped ENNReal

set_option maxHeartbeats 740000 in
theorem out_o_hat_fixed_compare {N k : ℕ} {F : Pred} {L : Restart N} {P : Prof} {χ : ℝ → ℝ}
    {Bs : ℕ → ℝ} {T pad Cf cf R : ℝ} (hP : P.Ok) (hχ : RadialCutoff χ)
    (h : F.Setup L.I.a P Bs T pad Cf cf N) (hL : L.Ok F R)
    (hexp : Real.exp (max 1 Cf * scTau N) ≤ 2) (hR : 32 * scRf N ≤ scBf N)
    (hpad : scTau N ≤ pad/2) (r : ℝ) (hrR : 2*r ≤ scRf N/2)
    (hhat : IsProbabilityMeasure (F.hatLaw N L.I.a))
    (hprob : ∀ z, IsProbabilityMeasure (F.offLaw N L.I.a z))
    (hu : ∀ z, F.offLaw N L.I.a z {ξ | 1 < ‖ξ‖} = 0)
    (hden : ∀ z, 0 < F.hatDens N L.I.a z)
    (hν₀ : IsProbabilityMeasure (RepulsiveChaos.markLaw F.E.f L.I.a))
    (J : Finset (Fin N)) (Q Q' : Config N → (Fin 2 → Phase) → Prop)
    (hq : MeasurableSet {p : Config N × (Fin 2 → Phase) | Q' p.1 p.2})
    (hJ : ∀ X Y : Config N, (∀ i ∈ J, X i = Y i) → Q' X = Q' Y)
    (hq' : ∀ X w (ξ : Pos), ‖ξ‖ ≤ 3 → Q X w → Q' X (Function.update w 1 ((w 1).1 + scRf N • ξ, (w 1).2)))
    (M : Fin k → Fin 2 → Fin N) (hM : Function.Injective (Function.uncurry M))
    (hdisj : ∀ e i, M e i ∉ J) (a : ℝ≥0∞)
    (H : ∀ p : arr_hat_Space N, (∀ e, out_o_hat_event F L Bs χ r J Q (M e) p) →
        MeasurableSet {p | ∀ e, arr_hat_visit F L χ r (M e 1) (M e 0) p} →
        arr_hat_cond F L.I.a (Finset.univ.image fun e => M e 1)
          {p | ∀ e, arr_hat_visit F L χ r (M e 1) (M e 0) p} p ≤ a^k) :
    curJointLaw F N L.I.a (⋂ e, {p | out_o_hat_event F L Bs χ r J Q (M e) p}) ≤
      (a * ⨆ X, (Measure.pi fun _ : Fin 2 => RepulsiveChaos.markLaw F.E.f L.I.a)
        (arr_probe_coarse (n := 0) N F L.I.a L.I.b L.T' (Q' X)))^k := by
  let s := L.I.a
  letI : IsProbabilityMeasure (RepulsiveChaos.markLaw F.E.f s) := hν₀
  have hmap := (cur_joint_array_maps s P hP Bs T pad Cf cf h hhat hprob hden).2
  let Y := fun p : arr_hat_Space N => shift p.1 p.2
  have hY : Measurable Y := by unfold Y shift; fun_prop
  let ν := RepulsiveChaos.markLaw F.E.f s
  let E := fun X => arr_probe_coarse (n := 0) N F s L.I.b L.T' (Q' X)
  have hE : MeasurableSet {p : Config N × (Fin 2 → Phase) | p.2 ∈ E p.1} := by
    have hb : MeasurableSet (arr_probe_coarse (n := 0) N F s L.I.b L.T' (fun _ => True)) :=
      arr_probe_coarse_meas s P Bs T pad Cf cf h hpad _ _ _ (by simp)
    convert hq.inter (hb.preimage measurable_snd) using 1
    ext p
    simp [E, arr_probe_coarse]
  have hEJ : ∀ X Y : Config N, (∀ i ∈ J, X i = Y i) → E X = E Y := by
    intro X Y hXY
    dsimp [E]
    rw [hJ X Y hXY]
  let S := Finset.univ.image fun e => M e 1
  let A := {p | ∀ e, arr_hat_visit F L χ r (M e 1) (M e 0) p}
  let V := {Z : Config N | ∀ e, (fun a => Z (M e a)) ∈ E Z}
  have hA : MeasurableSet A := by
    unfold A
    rw [ofPred_forall]
    apply MeasurableSet.iInter
    intro e
    exact arr_hat_visit_meas hP hχ h hL (M e 1) (M e 0) r
  have hV : MeasurableSet V := by
    unfold V
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun e => hE.preimage
      (measurable_id.prodMk (measurable_pi_iff.mpr fun i => measurable_pi_apply (M e i)))
  have hν : curJointLaw F N s (Y ⁻¹' V) ≤ (⨆ X, (Measure.pi fun _ : Fin 2 => ν) (E X))^k := by
    rw [← Measure.map_apply hY hV,hmap]
    exact arr_ext_indep (n := 0) ν J E hE hEJ M hM hdisj
  rw [mul_pow]
  refine le_trans ?_ (mul_le_mul_right hν _)
  refine arr_hat_conditional s P hP Bs T pad Cf cf h hhat hprob S _ A _ hA
    (hV.preimage hY) (fun p hp e => (show out_o_hat_event F L Bs χ r J Q (M e) p from mem_iInter.mp hp e).2.2.1) _ ?_
  intro p hp
  have hw (e) : out_o_hat_event F L Bs χ r J Q (M e) p := mem_iInter.mp hp e
  have hbc : arr_hat_cond F s S (Y ⁻¹' V) p = 1 :=
    out_o_hat_bcond h hL hexp hR hrR hprob hu M hM J Q Q' hJ hq' p hw
  rw [hbc,mul_one]
  exact H p hw hA

end ChaosF.Proofs
