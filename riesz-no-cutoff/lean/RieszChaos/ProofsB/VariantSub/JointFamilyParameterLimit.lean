module

public import RieszChaos.ProofsB.VariantSub.JointPicardFamily
public import RieszChaos.ProofsB.VariantSub.PicardHigherRank
public import RieszChaos.ProofsB.InfoData.PerturbRescaledJetExtract
public import RieszChaos.ProofsB.InfoData.PerturbActualPicardLimit
public import RieszChaos.ProofsB.InfoData.PerturbLogFromInverse

/-! # The genuine subcritical family supplies the closed-box log jets -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter CoulombCutoff
open scoped Topology

set_option maxHeartbeats 1100000 in
theorem variant_joint_family_parameter_limit {T R : ℝ} (hT : 0 ≤ T) (hR : 0 ≤ R)
    (M : ℕ) (C : ℕ → ℝ) (L : ℝ) :
    ∃ K : ℝ,1 ≤ K ∧
      ∀ {α ρ : ℝ} {χ : ℝ → ℝ},VariantTailCutoff χ → 1<α → α ≤ 2 → 0 ≤ ρ →
      ∀ (m ell : ℕ) (a : ℝ) (B : Phase → ℝ) (h : Fin ell → Phase → ℝ),
      W1PerturbInput M m ell a C B h →
      let c := (m:ℝ)^9
      let scale : ParameterSpace ell →L[ℝ] ParameterSpace ell :=
        c⁻¹ • ContinuousLinearMap.id ℝ (ParameterSpace ell)
      let s := scale ⁻¹' w1ReserveBox a ell 0
      let g (η : ParameterSpace ell) := w1PerturbDatum L B h (scale η)
      ∀ (F : VariantPicardFamily ell T R α ρ χ s g) (t : ℝ),
        W1ParameterLogJets
          (fun η z=>w1PerturbDatum L B h η (F.inverse (c • η) t z)) a (K*c) := by
  obtain ⟨A,hA,hInit⟩ := w1_perturb_joint_initial_jets M C L
  obtain ⟨D,hD,hRank⟩ := VariantJointPicard.uniform_rank (J:=4) hT hR hR hA 4 (by omega) le_rfl
  obtain ⟨K,hK,hLog⟩ := w1_param_log_from_inverse_jets M C L D hD
  refine ⟨K,hK,?_⟩
  intro α ρ χ hχ hα hα₂ hρ m ell a B h H c scale s g F t
  have hm : 1 ≤ m := by linarith [H.m_ge]
  have hc : 0<c := pow_pos (by exact_mod_cast (show 0<m by omega)) _
  have hs : IsOpen s := (w1_reserve_open a ell 0).preimage scale.continuous
  have hcv : Convex ℝ s := (w1_reserve_convex a ell 0).linear_preimage scale.toLinearMap
  let datum (q : ParameterSpace ell×Phase) := g q.1 q.2
  have hDom : (w1_jointParamScale m ell) ⁻¹' w1ReserveBox a ell 0=s×ˢ (univ : Set Phase) := by
    ext q
    change scale q.1 ∈ w1ReserveBox a ell 0 ↔ scale q.1 ∈ w1ReserveBox a ell 0 ∧ q.2 ∈ univ
    simp
  have hDg := hInit m ell a B h H
  change ContDiffOn ℝ 4 datum ((w1_jointParamScale m ell) ⁻¹' w1ReserveBox a ell 0) ∧
    (∀ j ≤ 4,∀ q ∈ ((w1_jointParamScale m ell) ⁻¹' w1ReserveBox a ell 0),
      japaneseBracket q.2^10*‖iteratedFDeriv ℝ j datum q‖ ≤ A) at hDg
  rw [hDom] at hDg
  let P := F.jointData hT hR hA hχ hα hα₂ hρ hs hcv hDg.1 hDg.2
  have hscale (η : ParameterSpace ell) : scale (c • η)=η := by
    change c⁻¹ • (c • η)=η
    rw [smul_smul,inv_mul_cancel₀ hc.ne',one_smul]
  have hPres (η : ParameterSpace ell) (hη : η ∈ w1ReserveBox a ell 0) : c • η ∈ s := by
    change scale (c • η) ∈ w1ReserveBox a ell 0
    rwa [hscale]
  have hPath (n : ℕ) (s₁ : ℝ) :
      ContDiffOn ℝ 4 (P.path n 0 (clampLE T s₁)) ((w1_jointParamScale m ell) ⁻¹' w1ReserveBox a ell 0) ∧
      ∀ j : ℕ,1 ≤ j→j ≤ 4→∀ q ∈ ((w1_jointParamScale m ell) ⁻¹' w1ReserveBox a ell 0),
        ‖iteratedFDeriv ℝ j (P.path n 0 (clampLE T s₁)) q‖ ≤ D^j := by
    rw [hDom]
    refine ⟨(hRank P n).2.1.2.2.1 s₁,?_⟩
    intro j hj hj₄ q hq
    exact (P.path_bound_clamp n j (fun _=>D) ((hRank P n).2.2.2 j hj hj₄) s₁ q hq.1).trans
      (le_self_pow₀ hD (by omega))
  let Φ (η : ParameterSpace ell) (n : ℕ) := F.φ n (c • η)
  let Ψ (η : ParameterSpace ell) (_ : ℝ) (s : ℝ) := F.inverse (c • η) s
  have hUniform : TendstoUniformly (fun n (p : (w1ReserveBox a ell 0)×ℝ×Phase)=>
        Φ p.1 n 0 (clampLE T p.2.1) p.2.2)
        (fun p=>Ψ p.1 0 (clampLE T p.2.1) p.2.2) atTop := by
    have hCl (p : s) (t : ℝ) (z : Phase) : F.inverse p (clampLE T t) z=F.inverse p t z := by
      apply tendsto_nhds_unique (F.uniform_inverse.tendsto_at (p,clampLE T t,z))
      simpa only [clampLE_clampLE] using F.uniform_inverse.tendsto_at (p,t,z)
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformly_iff.mp F.uniform_inverse ε hε] with n hn p
    let q : s := ⟨c • (p.1:ParameterSpace ell),hPres _ p.1.2⟩
    have hq := hn (q,p.2)
    change dist (F.inverse q p.2.1 p.2.2) (F.φ n q 0 (clampLE T p.2.1) p.2.2)<ε at hq
    change dist (F.inverse q (clampLE T p.2.1) p.2.2) (F.φ n q 0 (clampLE T p.2.1) p.2.2)<ε
    rwa [hCl q p.2.1 p.2.2]
  have hKc : 1 ≤ D*(m:ℝ)^9 := one_le_mul_of_one_le_of_one_le hD (one_le_pow₀ (by exact_mod_cast hm))
  have hExtra (n : ℕ) (s₁ : ℝ) := w1_rescaled_jet_extract m ell hm a D hD
    (P.path n 0 (clampLE T s₁)) (hPath n s₁).1 (hPath n s₁).2
  have hLim := w1_actual_picard_limit ell a T (D*(m:ℝ)^9) H.a_pos hKc Φ Ψ hUniform
    (fun n s₁ z=>(hExtra n s₁ z).1)
    (fun j hj hj₄ n s₁ z η hη=>(hExtra n s₁ z).2 j hj hj₄ η hη)
  have hSame (η : ParameterSpace ell) (hη : η ∈ doubledParameterBox a ell) (z : Phase) :
      Ψ η 0 (clampLE T t) z=F.inverse (c • η) t z := by
    let q : s := ⟨c • η,hPres η (w1_reserve_antitone H.a_pos ell (show 0≤3 by omega) (w1_doubled_subset_reserve H.a_pos ell hη))⟩
    apply tendsto_nhds_unique (F.uniform_inverse.tendsto_at (q,clampLE T t,z))
    simpa only [clampLE_clampLE] using F.uniform_inverse.tendsto_at (q,t,z)
  -- Package the same clamped inverse; the closed-box derivatives telescope by congruence.
  have Hr := hLog m ell a B h H (fun η z=>Ψ η 0 (clampLE T t) z)
    (fun z=>(hLim t z).1) (fun z=>(hLim t z).2)
  intro z
  have hEq : EqOn
      (fun η=>Real.log (w1PerturbDatum L B h η (F.inverse (c • η) t z)))
      (fun η=>Real.log (w1PerturbDatum L B h η (Ψ η 0 (clampLE T t) z)))
      (doubledParameterBox a ell) := fun η hη=>
    congrArg (fun y=>Real.log (w1PerturbDatum L B h η y)) (hSame η hη z).symm
  refine ⟨(Hr z).1.congr hEq,?_⟩
  intro j hj hj₃ η hη
  rw [iteratedFDerivWithin_congr hEq hη]
  exact (Hr z).2 j hj hj₃ η hη

end RieszChaos.ProofsB
