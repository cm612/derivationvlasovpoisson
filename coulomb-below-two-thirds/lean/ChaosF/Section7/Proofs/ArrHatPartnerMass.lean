module

public import ChaosF.Section7.Proofs.ArrHatCompare
public import ChaosF.Section7.Proofs.ArrHatPartnerHitSum
public import ChaosF.Section7.Proofs.SignedIncrOffsetDensity
public import ChaosF.Section7.Proofs.SignedIncrSuffixScales
public import ChaosF.Section7.Proofs.CurShiftLaunchScales

/-! # Joint disjoint-tuple bound for translated visits on a short suffix -/

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7 Classical Metric
open scoped ENNReal

set_option maxHeartbeats 740000 in
theorem arr_hat_partner_short_mass (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ : ℝ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (hκ : 1 ≤ κ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N), N₀ ≤ N →
      F.Setup L.I.a P Bs T pad Cf cf N → (∃ R, OutRestart P F L R) →
      IsProbabilityMeasure (curJointLaw F N L.I.a) ∧
      ∀ (b' ρ u A : ℝ), L.I.b ≤ b' → b' ≤ L.T' → 0 < ρ → 0 < u → 0 ≤ A →
        (b' - L.I.b) * u ≤ A * ρ →
      ∀ Q Q' : (Fin 2 → Phase) → Prop, MeasurableSet {w | Q' w} →
      (∀ w (ξ : Pos), ‖ξ‖ ≤ 3 → Q w → Q' (Function.update w 1 ((w 1).1 + scRf N • ξ, (w 1).2))) →
      ∀ m : ℝ, 0 ≤ m → (N : ℝ≥0∞) ^ 2 *
        (Measure.pi fun _ : Fin 2 => RepulsiveChaos.markLaw F.E.f L.I.a) {w | Q' w} ≤ ENNReal.ofReal m →
      ∀ z ∈ Icc (F.E.ε N) (scRho N), κ*z ≤ ρ → ∀ k : ℕ,
        let L' : Restart N := {L with T' := b'}
        curJointLaw F N L.I.a
          (arr_hat_bad (fun τ p => arr_hat_event F L' Bs χ (κ*z) Q τ p ∧ spd F L' false p.1 (τ 1) (τ 0) ≤ u) k) ≤
          ENNReal.ofReal ((C * (5*A+1) * (ρ/scRf N) * (z/scRf N)^2 * m)^k / k.factorial) := by
  by_cases hp : 0 < pad ∧ 0 ≤ Cf
  swap
  · exact ⟨1,one_pos,0,fun _ _ _ _ h _ => False.elim (hp ⟨h.env.data.pad_pos,h.env.data.C_pos.le⟩)⟩
  obtain ⟨K,hK,hhit⟩ := arr_hat_partner_short_hits Cf hp.2
  obtain ⟨_,B,_,hB,n₁,hg⟩ := signed_incr_offset_density P hP Bs T pad Cf cf
  obtain ⟨_,_,n₂,hp'⟩ := offset_density_proof P hP Bs T pad Cf cf
  obtain ⟨n₃,hs⟩ := cur_shift_launch_scales Cf pad hp.1 Bs
  obtain ⟨n₄,hh⟩ := signed_incr_suffix_scales (2*K) 0
  obtain ⟨n₅,hρsc⟩ := tasm_pow_le (4*κ) (-565751) (-501919) (by norm_num)
  obtain ⟨n₆,hb⟩ := tasm_pow_le 32 (-501919) (-90000) (by norm_num)
  obtain ⟨_,_,hμ⟩ := arr_probe_density P Bs T pad Cf cf
  let D := 512*B*(volume (ball (0:Pos) 1)).toReal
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
  intro b' ρ u A hbb' hb'T hρ hu0 hA hspan Q Q' hq hq' m hm hmean z hz hrρ k L'
  have hL' : L'.Ok F R :=
    ⟨hL.level, hL.start, hL.order, hL.len, hbb', hb'T.trans hL.stop, by linarith [hL.suffix_len],
      hL.allow, hL.em_mem, hL.em_one, hL.em_zero, hL.em_meas⟩
  have hOut' : L'.Outer := hO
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
    have hx : 4*κ*scRho N ≤ scRf N := hρsc N (by omega)
    linarith only [hx,mul_le_mul_of_nonneg_left hz.2 (zero_le_one.trans hκ)]
  let E := arr_probe_coarse N F s L.I.b b' Q'
  have hE : MeasurableSet E := arr_probe_coarse_meas s P Bs T pad Cf cf h hpad _ _ _ hq
  let W := fun τ => {p | arr_hat_event F L' Bs χ (κ*z) Q τ p ∧ spd F L' false p.1 (τ 1) (τ 0) ≤ u}
  have hmean' : (N : ℝ≥0∞)^2 * (Measure.pi fun _ : Fin 2 => ν) E ≤ ENNReal.ofReal m :=
    (mul_le_mul_right (measure_mono (show E ⊆ {w | Q' w} from fun _ hw => hw.1)) _).trans hmean
  let c := C * (5*A+1) * (ρ/scRf N) * (z/scRf N)^2
  have hc : 0 ≤ c := by unfold c; positivity
  refine arr_probe_count_of_mean (k := k) (curJointLaw F N s) W
    ((Measure.pi fun _ : Fin 2 => ν) E) c m hc hm hmean' ?_
  intro M hM
  let U := fun e => (M e 1,M e 0)
  have hU : IsMatching U := arr_probe_matching M hM
  let V := {p | ∀ e, arr_hat_visit F L' χ (κ*z) (M e 1) (M e 0) p}
  let E₀ := fun e => {p | arr_hat_event F L' Bs χ (κ*z) Q (M e) p}
  have hsub : (⋂ e, W (M e)) ⊆ ⋂ e, E₀ e := fun p hp => mem_iInter.mpr fun e => (mem_iInter.mp hp e).1
  let S := Finset.univ.image fun e => M e 1
  let U₀ : Set (arr_hat_Space N) := {p | ∀ e, spd F L' false p.1 (M e 1) (M e 0) ≤ u}
  let Z₀ := {Z : Config N | ∀ e, (fun a => Z (M e a)) ∈ E}
  have hU₀ : MeasurableSet U₀ := by
    unfold U₀
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun e =>
      measurableSet_le (((xv_speed_meas L.I.a _ _ P Bs T pad Cf cf h).norm).comp measurable_fst) measurable_const
  have hV : MeasurableSet V := by
    unfold V
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun e => arr_hat_visit_meas (L := L') hP hχ h hL' (M e 1) (M e 0) (κ*z)
  have hZ₀ : MeasurableSet Z₀ := by
    unfold Z₀
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun e => hE.preimage
      (measurable_pi_iff.mpr fun a => measurable_pi_apply (M e a))
  have hν : curJointLaw F N s (Y ⁻¹' Z₀) = ((Measure.pi fun _ : Fin 2 => ν) E)^k := by
    rw [← Measure.map_apply hY hZ₀,hmap]
    exact arr_coarse_family ν E hE M hM
  rw [mul_pow, ← hν]
  have hwp {p : arr_hat_Space N} (hp : p ∈ ⋂ e, W (M e)) (e : Fin k) :
      arr_hat_event F L' Bs χ (κ*z) Q (M e) p ∧ spd F L' false p.1 (M e 1) (M e 0) ≤ u :=
    mem_iInter.mp hp e
  refine arr_hat_conditional s P hP Bs T pad Cf cf h hhat hprob S (⋂ e, W (M e)) (V ∩ U₀) _
    (hV.inter hU₀) (hZ₀.preimage hY) (fun p hp => ⟨fun e => (hwp hp e).1.2.2.1,
      fun e => (hwp hp e).2⟩) _ ?_
  intro p hp
  have hw (e) := (hwp hp e).1
  have hsp (e) := (hwp hp e).2
  have hbc : arr_hat_cond F s S (Y ⁻¹' Z₀) p = 1 :=
    arr_hat_bcond (L := L') h hL' hexp (hb N (by omega)) hrR hprob hu M hM Q Q' hq' p hw
  rw [hbc, mul_one]
  refine (measure_mono (show {η | (p.1, arr_hat_mix S p.2 η) ∈ V ∩ U₀} ⊆
    {η | (p.1, arr_hat_mix S p.2 η) ∈ V} from fun _ hη => hη.1)).trans ?_
  let μ i := F.offLaw N s (p.1 i)
  letI : ∀ i, IsProbabilityMeasure (μ i) := fun i => hprob _
  by_cases hk : k = 0
  · rw [show ENNReal.ofReal c ^ k = 1 by rw [hk,pow_zero]]
    exact (measure_mono (subset_univ _)).trans_eq (measure_univ (μ := Measure.pi μ))
  have hξ := (hw ⟨0,Nat.pos_of_ne_zero hk⟩).1
  have hu' (i) : ∀ᵐ x ∂μ i, ‖x‖ ≤ 1 := ae_iff.mpr (by simpa only [not_le] using hu (p.1 i))
  refine (arr_hat_mix_bound U hU μ hu' p.2 hξ {η | (p.1,η) ∈ V}
    ((measurable_const.prodMk measurable_id) hV)).trans ?_
  let g e x := ENNReal.ofReal (F.offDens N s (p.1 (U e).1) x)
  have he (e) := hg (by omega : n₁ ≤ N) h (p.1 (U e).1)
  have hguard (e) := (hw e).2.1
  have H := hhit L' χ P Bs T pad cf h hL' hOut' hτ hth hR hRτ hsm hexp hgeom
    p.1 U hU p.2 (κ*z) b' ρ u A hbb' le_rfl hρ hu0 hA hrρ hspan hsp hr hrR hd₁ hs₂ h16 (fun e => (hguard e).fast)
    (fun e => (hguard e).row) (fun e => (hguard e).jets)
    g (fun e => (he e).2.1.ennreal_ofReal) (fun e => (he e).1)
    (fun e => Measure.dirac (p.2 (U e).2)) B hB
    (fun e x => ENNReal.ofReal_le_ofReal ((he e).2.2.1 x).2)
    (fun e x hx => by simp [g,s,(he e).2.2.2.1 x hx])
  refine H.trans (pow_le_pow_left₀ (by positivity) ?_ _)
  change 2 * ENNReal.ofReal
      ((512*B*(volume (ball (0:Pos) 1)).toReal) * (5*A+1) * (ρ/scRf N) * ((κ*z)/scRf N)^2)
      ≤ ENNReal.ofReal c
  have htwo (x : ℝ) : 2 * ENNReal.ofReal x = ENNReal.ofReal (2*x) := by
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  rw [htwo]
  apply ENNReal.ofReal_le_ofReal
  have h0 : 0 ≤ (5*A+1) * (ρ/scRf N) * (z/scRf N)^2 := by positivity
  unfold c C D
  rw [mul_div_assoc,mul_pow]
  linarith only [h0, show
    2 * (512 * B * (volume (ball (0:Pos) 1)).toReal * (5*A+1) * (ρ/scRf N) * (κ^2 * (z/scRf N)^2)) =
    (2*(512*B*(volume (ball (0:Pos) 1)).toReal)*κ^2) * (5*A+1) * (ρ/scRf N) * (z/scRf N)^2 by ring]

end ChaosF.Proofs
