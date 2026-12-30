module

public import ChaosF.Section7.Proofs.ArrHatMassProof

public import ChaosF.Section7.Proofs.ArrHatCompare
public import ChaosF.Section7.Proofs.SignedIncrOffsetDensity
public import ChaosF.Section7.Proofs.SignedIncrSuffixScales
public import ChaosF.Section7.Proofs.CurShiftLaunchScales

/-! # Joint disjoint-tuple bound for translated suffix visits -/

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7 Classical Metric
open scoped ENNReal

set_option maxHeartbeats 740000 in
theorem w2_hat_strong_fixed_mass (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ : ℝ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (hκ : 1 ≤ κ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N), N₀ ≤ N →
    F.Setup L.I.a P Bs T pad Cf cf N → (∃ R, OutRestart P F L R) →
    IsProbabilityMeasure (curJointLaw F N L.I.a) ∧
    ∀ {n : ℕ} (Q Q' : (Fin (n+2) → Phase) → Prop), MeasurableSet {w | Q' w} →
      (∀ w (ξ : Pos), ‖ξ‖ ≤ 3 → Q w → Q' (Function.update w 1 ((w 1).1 + scRf N • ξ, (w 1).2))) →
      ∀ z ∈ Icc (F.E.ε N) (scRho N), ∀ {k : ℕ} (M : Fin k → Fin (n+2) → Fin N),
        Function.Injective (Function.uncurry M) →
        curJointLaw F N L.I.a (⋂ e, {p | arr_hat_event F L Bs χ (κ*z) Q (M e) p}) ≤
          (ENNReal.ofReal (C*(z/scRf N)^2) *
            (Measure.pi fun _ : Fin (n+2) => RepulsiveChaos.markLaw F.E.f L.I.a)
              (arr_probe_coarse N F L.I.a L.I.b L.T' Q'))^k := by
  by_cases hp : 0 < pad ∧ 0 ≤ Cf
  swap
  · exact ⟨1,one_pos,0,fun _ _ _ _ h _ => False.elim (hp ⟨h.env.data.pad_pos,h.env.data.C_pos.le⟩)⟩
  obtain ⟨K,hK,hhit⟩ := arr_hat_hits Cf hp.2
  obtain ⟨_,B,_,hB,n₁,hg⟩ := signed_incr_offset_density P hP Bs T pad Cf cf
  obtain ⟨_,_,n₂,hp'⟩ := offset_density_proof P hP Bs T pad Cf cf
  obtain ⟨n₃,hs⟩ := cur_shift_launch_scales Cf pad hp.1 Bs
  obtain ⟨n₄,hh⟩ := signed_incr_suffix_scales (2*K) 0
  obtain ⟨n₅,hρ⟩ := tasm_pow_le (4*κ) (-565751) (-501919) (by norm_num)
  obtain ⟨n₆,hb⟩ := tasm_pow_le 32 (-501919) (-90000) (by norm_num)
  obtain ⟨_,_,hμ⟩ := arr_probe_density P Bs T pad Cf cf
  let D := 512*B*(volume (ball (0:Pos) 1)).toReal*1001
  have hd : 0 ≤ D := by unfold D; positivity
  let C := 1+2*D*κ^2
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,n₁+n₂+n₃+n₄+n₅+n₆,?_⟩
  intro F N L hn h ho
  obtain ⟨R,hL,hO,_⟩ := ho
  let s := L.I.a
  have hn₀ : (0:ℝ) < N := by exact_mod_cast (show 0 < N by have := h.two; omega)
  have hR : 0 < scRf N := Real.rpow_pos_of_pos hn₀ _
  have hτ : 0 < scTau N := Real.rpow_pos_of_pos hn₀ _
  obtain ⟨hhat,hprob,hu,hden⟩ := hp' F N s (by omega) h
  have hmap := (cur_joint_array_maps s P hP Bs T pad Cf cf h hhat hprob (fun z => (hden z).1)).2
  let Y := fun p : arr_hat_Space N => shift p.1 p.2
  have hY : Measurable Y := by unfold Y shift; fun_prop
  let ν := RepulsiveChaos.markLaw F.E.f s
  letI : IsProbabilityMeasure ν := (hμ F N s h).2.2.2
  letI : IsProbabilityMeasure (curJointLaw F N s) := by
    constructor
    rw [← Set.preimage_univ (f := Y),← Measure.map_apply hY MeasurableSet.univ,hmap]
    exact measure_univ (μ := Measure.pi fun _ : Fin N => ν)
  refine ⟨inferInstance,?_⟩
  intro n Q Q' hq hq' z hz k M hM
  obtain ⟨_,hε,_,hexp,hgeom,hd₁,hs₁,_,h16,hshort,hpad,_,hRτ,_⟩ :=
    hs N (by omega) F.E.β h.env.beta
  have hth : scTau N ≤ min 1 (pad/2) := le_min (by linarith only [hshort]) hpad
  have hs₂ : 2*Cf*scTau N+2*(scRf N/scTau N) ≤ scBf N/2 := by
    have : 0 ≤ scBf N := Real.rpow_nonneg hn₀.le _
    linarith only [hs₁,this]
  have hsm : 2*K*scTau N*T0 L ≤ scRf N := by
    have hx := (hh N (by omega) L hO).1
    rw [pow_zero,mul_one] at hx
    linarith only [hx,hR]
  have hr : 0 < κ*z := mul_pos (zero_lt_one.trans_le hκ) (hε.trans_le hz.1)
  have hrR : 2*(κ*z) ≤ scRf N/2 := by
    have hx : 4*κ*scRho N ≤ scRf N := hρ N (by omega)
    linarith only [hx,mul_le_mul_of_nonneg_left hz.2 (zero_le_one.trans hκ)]
  let U := fun e => (M e 1,M e 0)
  have hU : IsMatching U := arr_probe_matching M hM
  let A := {p | ∀ e, arr_hat_visit F L χ (κ*z) (M e 1) (M e 0) p}
  refine arr_hat_fixed_compare hP hχ h hL hexp (hb N (by omega)) hpad (κ*z) hrR hhat hprob hu
    (fun z => (hden z).1) (hμ F N s h).2.2.2 Q Q' hq hq' M hM _ ?_
  intro p hw hA
  let μ i := F.offLaw N s (p.1 i)
  letI : ∀ i, IsProbabilityMeasure (μ i) := fun i => hprob _
  by_cases hk : k = 0
  · rw [show ENNReal.ofReal (C*(z/scRf N)^2) ^ k = 1 by rw [hk,pow_zero]]
    exact (measure_mono (subset_univ _)).trans_eq (measure_univ (μ := Measure.pi μ))
  have hξ := (hw ⟨0,Nat.pos_of_ne_zero hk⟩).1
  have hu' (i) : ∀ᵐ x ∂μ i, ‖x‖ ≤ 1 := ae_iff.mpr (by simpa only [not_le] using hu (p.1 i))
  refine (arr_hat_mix_bound U hU μ hu' p.2 hξ {η | (p.1,η) ∈ A}
    ((measurable_const.prodMk measurable_id) hA)).trans ?_
  let g e x := ENNReal.ofReal (F.offDens N s (p.1 (U e).1) x)
  have he (e) := hg (by omega : n₁ ≤ N) h (p.1 (U e).1)
  have hguard (e) := (hw e).2.1
  have H := hhit L χ P Bs T pad cf h hL hO hτ hth hR hRτ hsm hexp hgeom
    p.1 U hU p.2 (κ*z) hr hrR hd₁ hs₂ h16 (fun e => (hguard e).fast)
    (fun e => (hguard e).row) (fun e => (hguard e).jets)
    g (fun e => (he e).2.1.ennreal_ofReal) (fun e => (he e).1)
    (fun e => Measure.dirac (p.2 (U e).2)) B hB
    (fun e x => ENNReal.ofReal_le_ofReal ((he e).2.2.1 x).2)
    (fun e x hx => by simp [g,s,(he e).2.2.2.1 x hx])
  refine H.trans (pow_le_pow_left₀ (by positivity) ?_ _)
  change 2*ENNReal.ofReal (D*(κ*z/scRf N)^2) ≤ ENNReal.ofReal (C*(z/scRf N)^2)
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,← ENNReal.ofReal_mul (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  unfold C
  rw [mul_div_assoc,mul_pow]
  nlinarith only [sq_nonneg (z/scRf N)]

end ChaosF.Proofs
