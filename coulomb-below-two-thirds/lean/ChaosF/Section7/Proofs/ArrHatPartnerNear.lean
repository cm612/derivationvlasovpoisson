module

public import ChaosF.Section7.Proofs.ArrHatPartnerNearEvent
public import ChaosF.Section7.Proofs.ArrHatPartnerMass
public import ChaosF.Section7.Proofs.ArrHatFinal
public import ChaosF.Section7.Proofs.CurShiftJointLaw

/-! # Counting translated fine partners at past distances below `R` -/

@[expose] public section
namespace ChaosF.Proofs
open S6 S7 Set MeasureTheory Classical
open scoped ENNReal

private theorem arr_hat_partner_ref_meas {N k : ℕ} {Q : (Fin 2 → Phase) → Prop}
    (hQ : MeasurableSet {w | Q w}) : MeasurableSet (tcl_ref_bad (N := N) (n := 0) Q k) := by
  let I := {M : Fin k → Fin 2 → Fin N // Function.Injective (Function.uncurry M)}
  have he : tcl_ref_bad (N := N) (n := 0) Q k =
      ⋃ M : I, ⋂ e, {Z : Config N | Q (fun i => Z (M.val e i))} := by
    ext Z
    simp only [tcl_ref_bad, mem_ofPred_eq, mem_iUnion, mem_iInter]
    exact ⟨fun ⟨M, hM, h⟩ => ⟨⟨M,hM⟩,h⟩, fun ⟨M, h⟩ => ⟨M.val,M.property,h⟩⟩
  rw [he]
  exact MeasurableSet.iUnion fun M => MeasurableSet.iInter fun e =>
    hQ.preimage (measurable_pi_iff.mpr fun i => measurable_pi_apply (M.val e i))

private theorem arr_hat_partner_catalogue {F : Pred} {N : ℕ} (hN : 3 ≤ N)
    (hβ : BetaRange F.E.β) (ι : Type) [Fintype ι]
    (hι : (Fintype.card ι : ℝ) ≤ (N:ℝ)^8) (hι' : (Fintype.card ι : ℝ) ≤ 196*(Real.log N)^2) :
    let J := ι × {z // z ∈ shells F.E N}
    (Fintype.card J : ℝ) ≤ (N:ℝ)^11 ∧ (Fintype.card J : ℝ) ≤ 784*(Real.log N)^3 := by
  have h₃ : (3:ℝ) ≤ N := by exact_mod_cast hN
  have hn : (0:ℝ) ≤ N := Nat.cast_nonneg _
  have hsh := tcl_shells_card F.E N hN hβ
  have hN_sq : 4 ≤ (N:ℝ)^2 :=
    (by norm_num : (4:ℝ) ≤ 3^2).trans (pow_le_pow_left₀ (by norm_num) h₃ 2)
  have hshN : ((shells F.E N).card:ℝ) ≤ (N:ℝ)^3 := calc
    _ ≤ 4 * Real.log N := hsh
    _ ≤ 4 * N := mul_le_mul_of_nonneg_left (Real.log_le_self hn) (by norm_num)
    _ ≤ (N:ℝ)^2 * N := mul_le_mul_of_nonneg_right hN_sq hn
    _ = _ := by ring
  dsimp only
  rw [Fintype.card_prod, Fintype.card_coe, Nat.cast_mul]
  exact ⟨(mul_le_mul hι hshN (Nat.cast_nonneg _) (pow_nonneg hn _)).trans_eq (by ring),
    (mul_le_mul hι' hsh (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring)⟩

set_option maxHeartbeats 740000 in
theorem arr_hat_partner_near (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (hκ : 1 ≤ κ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ,
      ∀ (F : Pred) (N : ℕ) (L : Restart N), N₀ ≤ N →
      F.Setup L.I.a P Bs T pad Cf cf N → (∃ R, OutRestart P F L R) →
      ∀ (ι : Type) [Fintype ι], (Fintype.card ι : ℝ) ≤ (N : ℝ)^8 →
        (Fintype.card ι : ℝ) ≤ 196 * (Real.log N)^2 →
      ∀ (u r : ι → ℝ), (∀ e, scBf N/4 ≤ u e) → (∀ e, scRdir N ≤ r e) →
        (∀ e, r e ≤ scRf N) →
      F.OffGood N L.I.a a fun Zh ξ =>
        let Z := shift Zh ξ
        ∃ O : Finset (Fin N), (O.card : ℝ) ≤ C * logScale N ^ m * likelihoodScale N ∧
        ∀ e, ∀ z ∈ shells F.E N, z ≤ scRho N → ∀ A : Finset (Fin 2 → Fin N),
          (∀ τ ∈ A, ∀ i, τ i ∉ O) →
          (∀ τ ∈ A, Function.Injective τ ∧ u e ≤ spd F L false Z (τ 0) (τ 1) ∧
            spd F L false Z (τ 0) (τ 1) ≤ 2 * u e ∧
            L.I.pr F.E false (Z (τ 0)) (Z (τ 1)) ≤ r e ∧
            Fine F L false Z (arr_hat_y F L χ Zh Z) κ z (Icc L.I.b L.T') (τ 0) (τ 1)) →
          ∀ D : ℕ, (∀ v, (A.filter fun τ => ∃ i, τ i = v).card ≤ D) →
            (A.card : ℝ) ≤ C * (N : ℝ)^2 * r e * z^2 * (u e)^3 * D := by
  have hκ0 : 0 < κ := by linarith
  obtain ⟨Cg, hCg, mg, Ng, hguard⟩ :=
    arr_hat_guarded P hP Bs T pad Cf cf κ χ hχ hκ (a+1+1) (by linarith)
  obtain ⟨Cq, hCq, mq, Nq, hqguard⟩ :=
    arr_hat_partner_grow_guard P hP Bs T pad Cf cf κ χ hχ hκ (a+1+1) (by linarith)
  obtain ⟨Cz, hCz, Nz, hmass⟩ := arr_hat_partner_short_mass P hP Bs T pad Cf cf κ χ hχ hκ
  obtain ⟨Ct, hCt, mt, Nt, htrim⟩ := arr_hat_class_joint 0 (2*(a+1)) (by linarith) 11 784 3
  obtain ⟨Cf₁, hCf₁, Nf₁, hf₁⟩ := stg_fix_mass_K P hP Bs T pad Cf cf (50+12*κ) (by positivity)
  obtain ⟨Cf₂, hCf₂, Nf₂, hf₂⟩ := stg_bdy_mass_fibre P hP Bs T pad Cf cf
  obtain ⟨Nℓ, hℓ⟩ := stg_len_le_tau κ hκ0
  obtain ⟨Ns, hsf⟩ := stg_scale_facts Cf
  obtain ⟨Np, hsc⟩ := arr_probe_scales Cf κ hκ0 Bs
  obtain ⟨Nw, hw⟩ := arr_probe_window P Bs T pad Cf cf
  obtain ⟨_,_,Nd,hden⟩ := offset_density_proof P hP Bs T pad Cf cf
  let B := Cz*(5*(3*(16+4*κ))+1)*κ*Cf₁ + Cf₂*(22+6*κ)
  let C := Ct*(B+1)+Cg+Cq
  let m := mt+mg+mq
  have hB : 0 < B := by unfold B; positivity
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,m,Ng+Nq+Nz+Nt+Nf₁+Nf₂+Nℓ+Ns+Np+Nw+Nd+3,?_⟩
  intro F N L hn hS ho ι _ hi hi' u r hu hr hrR
  obtain ⟨Γ,hL,hout⟩ := ho
  have h3 : 3 ≤ N := by omega
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hR : 0 < scRf N := Real.rpow_pos_of_pos hN0 _
  have hbf : 0 < scBf N := Real.rpow_pos_of_pos hN0 _
  have hur (e : ι) : 0 < u e := (div_pos hbf (by norm_num)).trans_le (hu e)
  have hrr (e : ι) : 0 < r e := (stg_rdir_pos N (by omega)).trans_le (hr e)
  have hb : L.I.b ∈ Icc F.α F.θ := ⟨hL.start.trans hL.order, hL.suffix.trans hL.stop⟩
  obtain ⟨hc1,hc2,hc3⟩ := hsf N L.I.h (by omega) (stg_h_le L Γ hL (by omega))
  obtain ⟨hexp,_,_,_,hs,h16⟩ := hsc N (by omega) hS.two
  have hpad := (hw F N L.I.a (by omega) hS).1
  obtain ⟨hνJ, hm⟩ := hmass F N L (by omega) hS ⟨Γ,hL,hout⟩
  letI := hνJ
  obtain ⟨hhat,hprob,_,hpositive⟩ := hden F N L.I.a (by omega) hS
  let ν := RepulsiveChaos.markLaw F.E.f L.I.a
  letI : IsProbabilityMeasure ν := (arr_probe_density P Bs T pad Cf cf).choose_spec.2 F N L.I.a hS |>.2.2.2
  let Y := fun p : arr_hat_Space N => shift p.1 p.2
  have hY : Measurable Y := by unfold Y shift; fun_prop
  have hmap := (cur_joint_array_maps L.I.a P hP Bs T pad Cf cf hS hhat hprob (fun w => (hpositive w).1)).2
  let J := ι × {z // z ∈ shells F.E N}
  obtain ⟨hJ,hJ'⟩ := arr_hat_partner_catalogue h3 hS.env.beta ι hi hi'
  let b' (e : ι) := arr_hat_partner_end L κ (r e) (u e)
  let L' (e : ι) : Restart N := {L with T' := b' e}
  let Q (e : ι) := arr_hat_partner_precursor F L ((50+12*κ)*scRf N) (u e)
  let σ (e : ι) := (50+12*κ)*scRf N/(4*u e)
  let Q' (e : ι) (w : Fin 2 → Phase) :=
    w ∈ stg_fix_coarse N F L.I.a L.I.b (σ e) (u e) (n := 0) (fun _ => True)
  let W (j : J) (τ : Fin 2 → Fin N) (p : arr_hat_Space N) :=
    if j.2.1 ≤ r j.1 then
      arr_hat_event F (L' j.1) Bs χ (κ*j.2.1) (Q j.1) τ p ∧
        spd F (L' j.1) false p.1 (τ 1) (τ 0) ≤ 3*u j.1
    else (fun i => Y p (τ i)) ∈ k2Set (F := F) κ L false (r j.1) (u j.1) j.2.1
  let M (j : J) := B * (N : ℝ)^2 * r j.1 * j.2.1^2 * (u j.1)^3
  have hW (j : J) : 0 ≤ M j ∧ ∀ k,
      curJointLaw F N L.I.a (arr_hat_bad (W j) k) ≤ ENNReal.ofReal (M j^k / (k.factorial:ℝ)) := by
    obtain ⟨e,z,hz⟩ := j
    have hzI := pth_work_shell_range F hS.two hS.env.beta z hz
    have hz0 := (stg_eps_pos F N (by omega)).trans_le hzI.1
    have he0 := hrr e
    have hu0 := hur e
    have hM0 : 0 ≤ M (e,⟨z,hz⟩) := by unfold M; dsimp only; positivity
    refine ⟨hM0,fun k => ?_⟩
    by_cases hzr : z ≤ r e
    · have hσ (e : ι) : 4 * σ e * u e = (50+12*κ)*scRf N := by
        unfold σ
        field_simp [(hur e).ne']
      have hb₁ : L.I.b ≤ b' e := le_min hL.suffix
        (le_add_of_nonneg_right (by positivity))
      have hb₂ : b' e ≤ L.T' := min_le_left _ _
      have hspan : (b' e - L.I.b) * (3*u e) ≤ (3*(16+4*κ)) * (κ*r e) := by
        have hh : b' e ≤ L.I.b+(16+4*κ)*r e/u e := min_le_right _ _
        have hm : (b' e-L.I.b)*u e ≤ (16+4*κ)*r e := (le_div_iff₀ hu0).1 (by linarith)
        have hkr : r e ≤ κ*r e := le_mul_of_one_le_left he0.le hκ
        nlinarith [mul_le_mul_of_nonneg_left hkr (show 0 ≤ 3*(16+4*κ) by positivity)]
      have hQm : MeasurableSet {w | Q' e w} :=
        stg_fix_coarse_meas L.I.a P Bs T pad Cf cf hS hpad L.I.b (σ e) (u e) hb _ MeasurableSet.univ
      have hQs w ξ hξ hq : Q' e (Function.update w 1 ((w 1).1 + scRf N • ξ, (w 1).2)) :=
        arr_hat_partner_precursor_shift L P Bs T pad Cf cf Γ hS hL hpad hexp hc1
          ((50+12*κ)*scRf N) (u e) (σ e) (hu e) (by linarith only [hσ e, hR]) w ξ hξ hq
      have hσ0 : 0 ≤ σ e := by unfold σ; positivity
      have hmf := hf₁ F N L.I.a L.I.b (σ e) (u e) (by omega) hS hb.1 hb.2 hσ0 (hu e) (hσ e).le
      have H := hm (b' e) (κ*r e) (3*u e) (3*(16+4*κ)) hb₁ hb₂ (by positivity) (by positivity)
        (by positivity) hspan (Q e) (Q' e) hQm hQs _ (by positivity) hmf z hzI
        (mul_le_mul_of_nonneg_left hzr hκ0.le) k
      simp only [W, ite_eq_left hzr]
      refine H.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)))
      refine pow_le_pow_left₀ (by positivity) ?_ _
      have hcalc : Cz * (5*(3*(16+4*κ))+1) * (κ*r e/scRf N) *(z/scRf N)^2 *
          (Cf₁*(N:ℝ)^2*scRf N^3*(u e)^3) =
        (Cz*(5*(3*(16+4*κ))+1)*κ*Cf₁) * ((N:ℝ)^2*r e*z^2*(u e)^3) := by
        field_simp
      rw [hcalc]
      unfold M
      dsimp only
      rw [show B * (N:ℝ)^2 * r e * z^2 * (u e)^3 = B * ((N:ℝ)^2*r e*z^2*(u e)^3) by ring]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
    · have hrz : r e < z := lt_of_not_ge hzr
      let K := k2Set (F := F) κ L false (r e) (u e) z
      obtain ⟨hKm, hKb⟩ :=
        stg_k2_class_fix P Bs T pad Cf cf κ hκ0 L false Cf₂ hCf₂.le hS (by omega)
          hpad hb.1 hb.2 (r e) (u e) z he0 hu0 hz0 (by linarith)
          (hℓ N (by omega) z (u e) hz0 hzI.2 (hu e) hu0)
          (fun t₁ t₂ y U w => hf₂ F N L.I.a t₁ t₂ y U w (by omega) hS)
      have hmean : (N:ℝ≥0∞)^2 * (Measure.pi fun _ : Fin 2 => ν) K ≤ ENNReal.ofReal (M (e,⟨z,hz⟩)) := by
        refine hKb.trans (ENNReal.ofReal_le_ofReal ?_)
        have hv : z * (r e)^2 ≤ r e * z^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hrz.le) (mul_nonneg he0.le hz0.le)]
        have hv' := mul_le_mul_of_nonneg_left hv (show 0 ≤ (N:ℝ)^2*(Cf₂*(22+6*κ))*(u e)^3 by positivity)
        have hBc : Cf₂*(22+6*κ) ≤ B := le_add_of_nonneg_left (by positivity)
        have hc := mul_le_mul_of_nonneg_right hBc (show 0 ≤ (N:ℝ)^2*r e*z^2*(u e)^3 by positivity)
        unfold M
        dsimp only
        linarith only [hv', hc]
      have he : arr_hat_bad (W (e,⟨z,hz⟩)) k = Y ⁻¹' tcl_ref_bad (n := 0) (fun w => w ∈ K) k := by
        ext p
        simp [arr_hat_bad, W, hzr, tcl_ref_bad, K]
      have hmK : MeasurableSet (tcl_ref_bad (N := N) (n := 0) (fun w => w ∈ K) k) :=
        arr_hat_partner_ref_meas hKm
      rw [he, ← Measure.map_apply hY hmK, hmap]
      simpa only [one_mul, productLaw, CoulombCutoff.productLaw, RepulsiveChaos.markLaw, CoulombCutoff.initialMeasure, tcl_ref_bad, ν] using tcl_ref_bad_le ν K hKm _ hM0 hmean k
  obtain ⟨G,hG,hcount⟩ := htrim N (curJointLaw F N L.I.a) (by omega) J hJ hJ' W M hW
  have ht := cur_offgood_of_joint L.I.a (a+1) P hP Bs T pad Cf cf hS hhat hprob Gᶜ hG.1.compl
    (fun Zh ξ => (Zh,ξ) ∈ G) (fun Zh ξ h => not_not.mp h) (by
      have eq : -(2*(a+1))*likelihoodScale N = -2*(a+1)*likelihoodScale N := by ring
      rw [← eq]
      exact hG.2)
  have hg := hguard F N L (by omega) hS ⟨Γ,hL,hout⟩
  have hqg := hqguard F N L (by omega) hS ⟨Γ,hL,hout⟩
  have hp := (tut_log_le_p N (by omega)).2
  refine arr_hat_mono (arr_hat_inter hp ht (arr_hat_inter (a := a+1) hp hg hqg)) ?_
  intro Zh ξ he
  let Z := shift Zh ξ
  obtain ⟨Ot,hOt,hcount',_⟩ := hcount (Zh,ξ) he.1
  obtain ⟨⟨Og,hOg,hξ,hkeep⟩,Oq,hOq,hgrow⟩ := he.2
  let O := (Ot ∪ Og) ∪ Oq
  have hlog := (tasm_logScale N h3).1
  have hreal : 0 ≤ Real.log N := zero_le_one.trans (tcl_log_ge_one N h3)
  have hp0 := zero_le_one.trans hp
  refine ⟨O, ?_, ?_⟩
  · have ho₁ : (O.card : ℝ) ≤ (Ot.card : ℝ) + Og.card + Oq.card := by
      exact_mod_cast (Finset.card_union_le (Ot ∪ Og) Oq).trans
        (Nat.add_le_add_right (Finset.card_union_le Ot Og) _)
    have htm : mt ≤ m := by unfold m; omega
    have hgm : mg ≤ m := by unfold m; omega
    have hqm : mq ≤ m := by unfold m; omega
    have hOt' := hOt.trans (mul_le_mul_of_nonneg_right (mul_le_mul
      (show Ct ≤ Ct*(B+1) from le_mul_of_one_le_right hCt.le (by linarith))
      ((pow_le_pow_left₀ hreal (tasm_logScale N h3).2.1 mt).trans (pow_le_pow_right₀ hlog htm))
      (pow_nonneg hreal _) (by positivity)) hp0)
    have hOg' := hOg.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hlog hgm) hCg.le) hp0)
    have hOq' := hOq.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hlog hqm) hCq.le) hp0)
    unfold C
    rw [add_mul, add_mul, add_mul, add_mul]
    linarith only [ho₁,hOt',hOg',hOq']
  · intro e z hz hzρ A hlab hmem D hD
    have hz0 := (stg_eps_pos F N (by omega)).trans_le (stg_shell_ge F.E N z hz)
    let j : J := (e,⟨z,hz⟩)
    have hmemW : ∀ τ ∈ A, Function.Injective τ ∧ W j τ (Zh,ξ) := by
      intro τ ht
      obtain ⟨hinj,h₁,h₂,hpr,hf⟩ := hmem τ ht
      have hoG (i : Fin 2) : τ i ∉ Og := fun hm => hlab τ ht i
        (Finset.mem_union_left _ (Finset.mem_union_right _ hm))
      have hoQ (i : Fin 2) : τ i ∉ Oq := fun hm => hlab τ ht i (Finset.mem_union_right _ hm)
      obtain ⟨t₁,ht₁,t₂,ht₂,hlag,hx,hy⟩ := arr_hat_partner_localize L P Bs T pad Cf cf Γ κ (r e) z (u e)
        hS hL hκ0.le hz0.le (hrr e) (hr e) (hu e) hc1 hc2 hc3 χ Zh ξ (τ 0) (τ 1) h₁ h₂ hpr
        (hgrow z hzρ _ (hoQ 0) _ (hoQ 1) hf) hf
      refine ⟨hinj,?_⟩
      by_cases hz' : z ≤ r e
      · simp only [W, j, ite_eq_left hz']
        exact arr_hat_partner_short_mem L P Bs T pad Cf cf Γ κ (r e) z (u e) hS hL hκ0.le
          hR (hur e) (hrR e) hz' hc1 h16 (hu e) hexp χ Zh ξ hξ τ
          (hkeep z hzρ _ (hoG 0) _ (hoG 1) hf).1 h₂ hf t₁ ht₁ t₂ ht₂ hlag hx hy
      · simp only [W, j, ite_eq_right hz']
        exact arr_hat_partner_reference_mem L P Bs T pad Cf cf Γ κ (r e) z (u e)
          hS hL hκ0.le (lt_of_not_ge hz') (hur e) (hu e) hc1 Z τ h₂ t₁ ht₁ t₂ ht₂.1 hlag hx
    have hc := hcount' j A (fun τ ht i hi => hlab τ ht i
      (Finset.mem_union_left _ (Finset.mem_union_left _ hi))) hmemW D hD
    refine hc.trans ?_
    have hCB : Ct*B ≤ C := by unfold C; linarith
    have hpos : 0 ≤ (N:ℝ)^2*r e*z^2*(u e)^3*D := by
      have := hrr e
      have := hur e
      positivity
    unfold M
    dsimp only [j]
    convert mul_le_mul_of_nonneg_right hCB hpos using 1 <;> ring

end ChaosF.Proofs
