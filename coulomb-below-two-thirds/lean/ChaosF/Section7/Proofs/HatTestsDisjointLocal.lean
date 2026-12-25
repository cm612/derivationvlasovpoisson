module

public import ChaosF.Section7.Proofs.HatTestsDisjointFine
public import ChaosF.Section7.Proofs.HatTestsLocalCylinder

/-! # Joint translated visits with a measurable receiver locality constraint -/

@[expose] public section
namespace ChaosF.Proofs
open Set Metric MeasureTheory S6 S7 Classical
open scoped ENNReal

set_option maxHeartbeats 800000 in
theorem hat_tests_disjoint_local (Cf : ℝ) (hCf : 0 ≤ Cf) :
    ∃ K : ℝ, 0 < K ∧ ∀ {F : Pred} {N n : ℕ} (L : Restart N) (χ : ℝ → ℝ)
      (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad cf : ℝ) (hχ : RadialCutoff χ) (h : F.Setup L.I.a P Bs T pad Cf cf N)
      {Λ : ℝ} (hL : L.Ok F Λ) (hOut : L.Outer)
      (hτ : 0 < scTau N) (hτs : scTau N ≤ min 1 (pad/2))
      (hR : 0 < scRf N) (hRτ : scRf N ≤ scTau N)
      (hsmall : 2*K*scTau N*T0 L ≤ scRf N)
      (hexp : Real.exp (max 1 Cf*scTau N) ≤ 2)
      (hgeom : 4*scTau N+2*((8748*max 0 (Bs 1)+364)/gz 1 N+6*Cf*scTau N^2) ≤ 1/4)
      (M : Fin n → Fin 2 → Fin N) (hM : Function.Injective (Function.uncurry M))
      (r : ℝ) (hr : 0 < r) (hrR : 2*r ≤ scRf N/2)
      (hd : 2*Cf*scTau N ≤ scBf N/8)
      (hs : 2*Cf*scTau N+2*(scRf N/scTau N) ≤ scBf N/2) (hRbf : 16*scRf N ≤ scBf N)
      (K₀ : ℝ) (hK₀ : K₀ ≤ 1) (hsmallRow : (4320*max 0 (Bs 1))*K₀ ≤ 1/4)
      (hΓ : 250/gz 2 N ≤ 1)
      (hshift : 2*(1+Real.exp (max 1 Cf))*scTau N*T0 L ≤ scRf N)
      (hshiftR : (216*max 0 (Bs 1)*(1+Real.exp (max 1 Cf)))*2*(scTau N*T0 L) ≤ scRf N/2)
      (hshiftV : (216*max 0 (Bs 1)*(1+Real.exp (max 1 Cf)))*2*T0 L ≤ scBf N/4)
      (hτpad : scTau N ≤ pad/2) (hτsmall : Cf*scTau N^2 ≤ 1/4)
      (U : ℝ) (hU : scBf N/4 ≤ U) (hsize : 20*scRf N ≤ scTau N*(5*U))
      (D A : ℝ) (hD : 0 ≤ D) (hA : 0 ≤ A)
      (hhat : IsProbabilityMeasure (F.hatLaw N L.I.a))
      (hμ : F.hatLaw N L.I.a ≤ ENNReal.ofReal A • RepulsiveChaos.markLaw F.E.f L.I.a)
      (hprob : ∀ w, IsProbabilityMeasure (F.offLaw N L.I.a w))
      (hgB : ∀ w ξ, ENNReal.ofReal (F.offDens N L.I.a w ξ) ≤ ENNReal.ofReal D)
      (hu : ∀ w ξ, 1 < ‖ξ‖ → ENNReal.ofReal (F.offDens N L.I.a w ξ) = 0)
      (hunit : ∀ w, F.offLaw N L.I.a w {ξ | 1 < ‖ξ‖} = 0)
      (V : Set Phase) (hV : MeasurableSet V) (v : ℝ) (hv : 0 ≤ v)
      (hVmass : F.hatLaw N L.I.a V ≤ ENNReal.ofReal v)
      (inRegion : Phase → Prop)
      (hReg : ∀ Zh ξ (i : Fin N), ‖ξ i‖ ≤ 1 → inRegion (shift Zh ξ i) → Zh i ∈ V),
      let M' : Fin n → Fin N × Fin N := fun e => (M e 0,M e 1)
      let Z := fun q : Config N × (Fin N → Pos) => shift q.1 q.2
      let C := 1024*D*(volume (ball (0:Pos) 1)).toReal*1001
      let C' := 216*A*(coarseMassK Cf cf+Cf*RepulsiveChaos.spatialBallConstant^2)*20^2*5^4
      curJointLaw F N L.I.a {q | ∀ e, inRegion (Z q (M' e).1) ∧ hatRowOK F L K₀ q.1 (M' e).1 (M' e).2 ∧
        spd F L false (Z q) (M' e).1 (M' e).2 ≤ 2*U ∧
        Fine F L false (Z q) (fun i j t => ypos F L false (Z q) i j t +
          if F.mult L.I.a (Z q) i j = 0 then 0 else Qhat F L χ q.1 (Z q) i j t)
          1 r (Icc L.I.b L.T') (M' e).1 (M' e).2} ≤
      ENNReal.ofReal (C*C'*(scTau N*r^2*U^4)*v)^n := by
  classical
  obtain ⟨K,hK,H⟩ := hat_tests_tuple_joint Cf hCf
  refine ⟨K,hK,?_⟩
  intro F N n L χ P hP Bs T pad cf hχ h Λ hL hOut hτ hτs hR hRτ hsmall hexp hgeom
    M hM r hr hrR hd hs hRbf K₀ hK₀ hsmallRow hΓ hshift hshiftR hshiftV hτpad hτsmall U hU hsize
    D A hD hA hhat hμ hprob hgB hu hunit V hV v hv hVmass inRegion hReg M' Z C C'
  let s := L.I.a
  let Λ₀ := fun Zh : Config N => ∀ e, hatRowOK F L K₀ Zh (M' e).1 (M' e).2
  let G₁ := {Zh : Config N | Λ₀ Zh}
  let G₂ := {Zh : Config N | ∀ e, scBf N/4 ≤ spd F L false Zh (M' e).1 (M' e).2}
  let G₃ := {Zh : Config N | ∀ e, Zh (M' e).1 ∈ V ∧ hatCoarsePair F N s U (Zh (M' e).1) (Zh (M' e).2)}
  let G := G₁ ∩ G₂ ∩ G₃
  have h₁ : MeasurableSet G₁ := by
    have he : G₁ = ⋂ e : Fin n, {Zh | hatRowOK F L K₀ Zh (M' e).1 (M' e).2} := by ext; simp [G₁,Λ₀]
    rw [he]
    exact MeasurableSet.iInter (fun e => hat_tests_row_mask_meas L P hP Bs T pad Cf cf h hL (M' e).1 (M' e).2 K₀)
  have h₂ : MeasurableSet G₂ := by
    have he : G₂ = ⋂ e : Fin n, {Zh | scBf N/4 ≤ spd F L false Zh (M' e).1 (M' e).2} := by ext; simp [G₂]
    rw [he]
    exact MeasurableSet.iInter (fun e => measurableSet_le measurable_const
      (xv_speed_meas L.I.a (M' e).1 (M' e).2 P Bs T pad Cf cf h).norm)
  have h₃ : MeasurableSet G₃ := by
    have he : G₃ = ⋂ e : Fin n, {Zh | Zh (M' e).1 ∈ V ∧ hatCoarsePair F N s U (Zh (M' e).1) (Zh (M' e).2)} := by
      ext
      simp [G₃]
    rw [he]
    apply MeasurableSet.iInter
    intro e
    have hp : MeasurableSet ((fun Zh : Config N => (Zh (M' e).1,Zh (M' e).2)) ⁻¹'
        {p : Phase × Phase | hatCoarsePair F N s U p.1 p.2}) :=
      ((measurable_pi_apply (M' e).1).prodMk (measurable_pi_apply (M' e).2))
        (hat_tests_coarse_cylinder_meas s P Bs T pad Cf cf h U)
    exact (measurable_pi_apply (M' e).1 hV).inter hp
  have hG : MeasurableSet G := (h₁.inter h₂).inter h₃
  have jets (Zh : Config N) (e : Fin n) (hm : hatRowOK F L K₀ Zh (M' e).1 (M' e).2)
      (hf : scBf N/4 ≤ spd F L false Zh (M' e).1 (M' e).2)
      (he : ∃ η : Fin N → Pos, (∀ k, ‖η k‖ ≤ 1) ∧ F.mult s (shift Zh η) (M' e).1 (M' e).2 ≠ 0) :=
    hat_tests_row_jets L χ P hP Bs T pad Cf cf h hL hOut hτ hexp hΓ hshift Zh M' e
      ((hm he).trans hK₀) hshiftR hshiftV hf he
  let J := Icc L.I.b L.T'
  let y (q : Config N × (Fin N → Pos)) i j t := ypos F L false (Z q) i j t +
    if F.mult s (Z q) i j = 0 then 0 else Qhat F L χ q.1 (Z q) i j t
  let B := {q : Config N × (Fin N → Pos) | q.1 ∈ G ∧ ∀ e,
    Fine F L false (Z q) (y q) 1 r J (M' e).1 (M' e).2}
  let E := {q : Config N × (Fin N → Pos) | ∀ e, inRegion (Z q (M' e).1) ∧ hatRowOK F L K₀ q.1 (M' e).1 (M' e).2 ∧
    spd F L false (Z q) (M' e).1 (M' e).2 ≤ 2*U ∧ Fine F L false (Z q) (y q) 1 r J (M' e).1 (M' e).2}
  have hsub_on_unit : {q ∈ E | ∀ k, ‖q.2 k‖ ≤ 1} ⊆ B := by
    rintro q ⟨hq,hunit'⟩
    have hfast (e : Fin n) : scBf N/4 ≤ spd F L false q.1 (M' e).1 (M' e).2 :=
      (arr_probe_motion s q.1 P Bs T pad Cf cf h hexp hs hRbf q.2 hunit' _ _ (hq e).2.2.2.2.1).1
    refine ⟨⟨⟨fun e => (hq e).2.1,hfast⟩,?_⟩,fun e => (hq e).2.2.2⟩
    intro e
    let i := (M' e).1
    let j := (M' e).2
    obtain ⟨hreg,hrow,hsp,_,_,t,ht,hy⟩ := hq e
    have hΔ : ‖(F.rel s (Z q) i j F.α).2 - (F.rel s q.1 i j F.α).2‖ ≤ 4*scRf N :=
      (norm_snd_le _).trans (nc_shift_bound s P Bs T pad Cf cf h hexp q.1 q.2 hunit' i j F.α
        ⟨le_rfl,h.mem.1.trans h.mem.2⟩)
    have hsp' : ‖(F.rel s q.1 i j F.α).2‖ ≤ 4*U := by
      have H' := norm_sub_le (F.rel s (Z q) i j F.α).2
        ((F.rel s (Z q) i j F.α).2 - (F.rel s q.1 i j F.α).2)
      rw [sub_sub_cancel] at H'
      change ‖(F.rel s (Z q) i j F.α).2‖ ≤ _ at hsp
      linarith
    let Q := if F.mult s (Z q) i j = 0 then 0 else Qhat F L χ q.1 (Z q) i j t
    have hq' : ‖Q‖ ≤ scRf N/2 := by
      unfold Q
      split_ifs with hm
      · rw [norm_zero]; positivity
      · exact (jets q.1 e hrow (hfast e) ⟨q.2,hunit',hm⟩ q.2 hunit' t ht).1
    have ht' : t ∈ Icc s F.θ := ⟨hL.order.trans ht.1,ht.2.trans hL.stop⟩
    have hy' : ‖(F.dz s (Z q) i j t).1+Q‖ ≤ 2*r := by
      rw [one_mul] at hy
      exact hy.trans (by linarith)
    have hclose := (hat_tests_time_support s q.1 P Bs T pad Cf cf h hexp q.2 hunit' i j t ht' Q hq' r hrR hy').2
    exact ⟨hReg q.1 q.2 i (hunit' i) hreg, hsp',t,⟨h.mem.1.trans ht'.1,ht'.2⟩,hclose.trans (by linarith)⟩
  have hM' : IsMatching M' := by
    intro a b hab
    cases a with
    | inl a =>
      cases b with
      | inl b => exact congrArg Sum.inl (congrArg Prod.fst (@hM (a,0) (b,0) hab))
      | inr b => exact False.elim ((by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.snd (@hM (a,0) (b,1) hab)))
    | inr a =>
      cases b with
      | inl b => exact False.elim ((by decide : (1 : Fin 2) ≠ 0) (congrArg Prod.snd (@hM (a,1) (b,0) hab)))
      | inr b => exact congrArg Sum.inr (congrArg Prod.fst (@hM (a,1) (b,1) hab))
  have hB := H L χ P hP Bs T pad cf hχ h hL hOut hτ hτs hR hRτ hsmall hexp hgeom M' hM' r hr hrR
    hd hs hRbf G hG (fun _ hG => hG.1.2)
    (fun Zh hG e he => (mul_le_mul_of_nonneg_left (hG.1.1 e he) (by positivity)).trans hsmallRow)
    (fun Zh hG e he => jets Zh e (hG.1.1 e) (hG.1.2 e) he) D hD hhat hprob hgB hu hunit
  letI := hhat
  have hU' : 0 < U := by
    have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N from lt_of_lt_of_le (by decide) h.two)
    exact (div_pos (Real.rpow_pos_of_pos hn _) (by norm_num)).trans_le hU
  have hGvol := (measure_mono (inter_subset_right : G ⊆ G₃)).trans
    (hat_tests_local_coarse_product s P Bs T pad Cf cf h hτpad hτsmall
      (F.hatLaw N s) A hA hμ U hU'
      (hd.trans ((show scBf N/8 ≤ scBf N/4 by linarith).trans hU)) hsize M hM V hV)
  -- Integrate only unit offsets, which have full probability under the joint law.
  have hu' : ∀ᵐ q ∂curJointLaw F N s, ∀ k, ‖q.2 k‖ ≤ 1 := by
    rw [ae_iff]
    exact cur_joint_unit s P hP Bs T pad Cf cf h hhat hprob hunit
  have heq : E =ᵐ[curJointLaw F N s] {q ∈ E | ∀ k, ‖q.2 k‖ ≤ 1} := by
    filter_upwards [hu'] with q hq
    exact ⟨fun he => ⟨he,hq⟩,fun he => he.1⟩
  change curJointLaw F N s E ≤ _
  rw [measure_congr heq]
  refine ((measure_mono hsub_on_unit).trans hB).trans ?_
  have H'' := hGvol.trans (pow_le_pow_left (mul_le_mul' le_rfl hVmass) n)
  refine (mul_le_mul' le_rfl H'').trans_eq ?_
  have hC : 0 ≤ C := by unfold C; positivity
  have hC' : 0 ≤ C' := by unfold C'; positivity [coarseMassK_nonneg Cf cf hCf,hCf]
  rw [← mul_pow]
  change (ENNReal.ofReal (C*(r/scRf N)^2) *
    (ENNReal.ofReal (C'*(scTau N*scRf N^2*U^4))*ENNReal.ofReal v))^n = _
  rw [← ENNReal.ofReal_mul (show 0 ≤ C'*(scTau N*scRf N^2*U^4) by positivity),
    ← ENNReal.ofReal_mul (show 0 ≤ C*(r/scRf N)^2 by positivity)]
  congr 2
  field_simp [hR.ne']
  <;> ring

end ChaosF.Proofs
