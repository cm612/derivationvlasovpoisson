module

public import ChaosF.Section7.Proofs.HatTestsDisjointLocal

/-! # Disjoint translated pairs with a third local coarse label per row -/

@[expose] public section
namespace ChaosF.Proofs
open Set Metric MeasureTheory S6 S7 Classical
open scoped ENNReal

set_option maxHeartbeats 800000 in
theorem hat_tests_disjoint_triples (Cf : ℝ) (hCf : 0 ≤ Cf) :
    ∃ K : ℝ, 0 < K ∧ ∀ {F : Pred} {N n : ℕ} (L : Restart N) (χ : ℝ → ℝ)
      (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad cf : ℝ) (hχ : RadialCutoff χ) (h : F.Setup L.I.a P Bs T pad Cf cf N)
      {Λ : ℝ} (hL : L.Ok F Λ) (hOut : L.Outer)
      (hτ : 0 < scTau N) (hτs : scTau N ≤ min 1 (pad/2))
      (hR : 0 < scRf N) (hRτ : scRf N ≤ scTau N)
      (hsmall : 2*K*scTau N*T0 L ≤ scRf N)
      (hexp : Real.exp (max 1 Cf*scTau N) ≤ 2)
      (hgeom : 4*scTau N+2*((8748*max 0 (Bs 1)+364)/gz 1 N+6*Cf*scTau N^2) ≤ 1/4)
      (M : Fin n → Fin 3 → Fin N) (hM : Function.Injective (Function.uncurry M))
      (r : ℝ) (hr : 0 < r) (hrR : 2*r ≤ scRf N/2)
      (hd : 2*Cf*scTau N ≤ scBf N/8)
      (hs : 2*Cf*scTau N+2*(scRf N/scTau N) ≤ scBf N/2) (hRbf : 16*scRf N ≤ scBf N)
      (K₀ : ℝ) (hK₀ : K₀ ≤ 1) (hsmallRow : (4320*max 0 (Bs 1))*K₀ ≤ 1/4)
      (hΓ : 250/gz 2 N ≤ 1)
      (hshift : 2*(1+Real.exp (max 1 Cf))*scTau N*T0 L ≤ scRf N)
      (hshiftR : (216*max 0 (Bs 1)*(1+Real.exp (max 1 Cf)))*2*(scTau N*T0 L) ≤ scRf N/2)
      (hshiftV : (216*max 0 (Bs 1)*(1+Real.exp (max 1 Cf)))*2*T0 L ≤ scBf N/4)
      (D : ℝ) (hD : 0 ≤ D)
      (hhat : IsProbabilityMeasure (F.hatLaw N L.I.a))
      (hprob : ∀ w, IsProbabilityMeasure (F.offLaw N L.I.a w))
      (hgB : ∀ w ξ, ENNReal.ofReal (F.offDens N L.I.a w ξ) ≤ ENNReal.ofReal D)
      (hu : ∀ w ξ, 1 < ‖ξ‖ → ENNReal.ofReal (F.offDens N L.I.a w ξ) = 0)
      (hunit : ∀ w, F.offLaw N L.I.a w {ξ | 1 < ‖ξ‖} = 0)
      (V : Set (Fin 3 → Phase)) (hV : MeasurableSet V) (v : ℝ) (hv : 0 ≤ v)
      (hVmass : (Measure.pi fun _ : Fin 3 => F.hatLaw N L.I.a) V ≤ ENNReal.ofReal v)
      (aux : (Config N × (Fin N → Pos)) → (Fin 3 → Fin N) → Prop)
      (hReg : ∀ q e, (∀ i, ‖q.2 i‖ ≤ 1) → aux q (M e) →
        hatRowOK F L K₀ q.1 (M e 0) (M e 1) →
        Fine F L false (shift q.1 q.2) (fun i j t => ypos F L false (shift q.1 q.2) i j t +
          if F.mult L.I.a (shift q.1 q.2) i j = 0 then 0 else Qhat F L χ q.1 (shift q.1 q.2) i j t)
          1 r (Icc L.I.b L.T') (M e 0) (M e 1) →
        (fun j => q.1 (M e j)) ∈ V),
      let M' : Fin n → Fin N × Fin N := fun e => (M e 0,M e 1)
      let Z := fun q : Config N × (Fin N → Pos) => shift q.1 q.2
      let C := 1024*D*(volume (ball (0:Pos) 1)).toReal*1001
      curJointLaw F N L.I.a {q | ∀ e, aux q (M e) ∧ hatRowOK F L K₀ q.1 (M' e).1 (M' e).2 ∧
        Fine F L false (Z q) (fun i j t => ypos F L false (Z q) i j t +
          if F.mult L.I.a (Z q) i j = 0 then 0 else Qhat F L χ q.1 (Z q) i j t)
          1 r (Icc L.I.b L.T') (M' e).1 (M' e).2} ≤
      ENNReal.ofReal (C*(r/scRf N)^2*v)^n := by
  classical
  obtain ⟨K,hK,H⟩ := hat_tests_tuple_joint Cf hCf
  refine ⟨K,hK,?_⟩
  intro F N n L χ P hP Bs T pad cf hχ h Λ hL hOut hτ hτs hR hRτ hsmall hexp hgeom
    M hM r hr hrR hd hs hRbf K₀ hK₀ hsmallRow hΓ hshift hshiftR hshiftV
    D hD hhat hprob hgB hu hunit V hV v hv hVmass aux hReg M' Z C
  let s := L.I.a
  let Λ₀ := fun Zh : Config N => ∀ e, hatRowOK F L K₀ Zh (M' e).1 (M' e).2
  let G₁ := {Zh : Config N | Λ₀ Zh}
  let G₂ := {Zh : Config N | ∀ e, scBf N/4 ≤ spd F L false Zh (M' e).1 (M' e).2}
  let G₃ := {Zh : Config N | ∀ e, (fun j => Zh (M e j)) ∈ V}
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
    have he : G₃ = ⋂ e : Fin n, (fun Zh : Config N => fun j => Zh (M e j)) ⁻¹' V := by
      ext
      simp [G₃]
    rw [he]
    exact MeasurableSet.iInter (fun e => (measurable_pi_iff.mpr (fun j => measurable_pi_apply (M e j))) hV)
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
  let E := {q : Config N × (Fin N → Pos) | ∀ e, aux q (M e) ∧ hatRowOK F L K₀ q.1 (M' e).1 (M' e).2 ∧
    Fine F L false (Z q) (y q) 1 r J (M' e).1 (M' e).2}
  have hsub_on_unit : {q ∈ E | ∀ k, ‖q.2 k‖ ≤ 1} ⊆ B := by
    rintro q ⟨hq,hunit'⟩
    have hfast (e : Fin n) : scBf N/4 ≤ spd F L false q.1 (M' e).1 (M' e).2 :=
      (arr_probe_motion s q.1 P Bs T pad Cf cf h hexp hs hRbf q.2 hunit' _ _ (hq e).2.2.2.1).1
    exact ⟨⟨⟨fun e => (hq e).2.1,hfast⟩,fun e => hReg q e hunit' (hq e).1 (hq e).2.1 (hq e).2.2⟩,fun e => (hq e).2.2⟩
  have hM' : IsMatching M' := by
    intro a b hab
    cases a with
    | inl a =>
      cases b with
      | inl b => exact congrArg Sum.inl (congrArg Prod.fst (@hM (a,0) (b,0) hab))
      | inr b => exact False.elim ((by decide : (0 : Fin 3) ≠ 1) (congrArg Prod.snd (@hM (a,0) (b,1) hab)))
    | inr a =>
      cases b with
      | inl b => exact False.elim ((by decide : (1 : Fin 3) ≠ 0) (congrArg Prod.snd (@hM (a,1) (b,0) hab)))
      | inr b => exact congrArg Sum.inr (congrArg Prod.fst (@hM (a,1) (b,1) hab))
  have hB := H L χ P hP Bs T pad cf hχ h hL hOut hτ hτs hR hRτ hsmall hexp hgeom M' hM' r hr hrR
    hd hs hRbf G hG (fun _ hG => hG.1.2)
    (fun Zh hG e he => (mul_le_mul_of_nonneg_left (hG.1.1 e he) (by positivity)).trans hsmallRow)
    (fun Zh hG e he => jets Zh e (hG.1.1 e) (hG.1.2 e) he) D hD hhat hprob hgB hu hunit
  letI := hhat
  have hGvol := (measure_mono (inter_subset_right : G ⊆ G₃)).trans
    ((arr_coarse_family (n:=1) (F.hatLaw N s) V hV M hM).le.trans (pow_le_pow_left hVmass n))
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
  refine (mul_le_mul' le_rfl hGvol).trans_eq ?_
  rw [← mul_pow,← ENNReal.ofReal_mul (by positivity)]

end ChaosF.Proofs
