module
public import RieszChaos.ProofsB.InfoData.PerturbHigherFlowJet
public import RieszChaos.ProofsB.InfoData.PerturbWeightedTransport

@[expose] public section
namespace RieszChaos.ProofsB
open Set CoulombCutoff
open scoped ContDiff

/-- Transfer arbitrary-order field jets on a compact physical window
to the actual characteristic, without requiring the same regularity
outside that window. -/
theorem w1_window_flow_jet {T : ℝ} (hT : 0 ≤ T)
    {G : ℝ → Pos → Pos} {K : NNReal}
    (hG : ∀ t,LipschitzWith K (G t))
    {φ : ℝ → ℝ → Phase → Phase} (hφ : IsTimeDepFlow (vlasovField G) φ)
    {r : ℕ} (hr : 1 ≤ r)
    (hE : JetH unitW (1/2:ℝ) r Pos (fun t : Icc 0 T=>G t)) :
    JetH unitW (1/2:ℝ) r Phase (fun t : Icc 0 T=>φ 0 t) := by
  let c : ℝ→Icc (0:ℝ) T := fun t=>⟨max 0 (min T t),clamp_mem_Icc hT t⟩
  have hc : Continuous c := Continuous.subtype_mk (by fun_prop) _
  let G' := fun t=>G (c t)
  have hGJ : JetH unitW (1/2:ℝ) r Pos G' := jet_reindex r hE hc
  let F := vlasovField G'
  let L := (ContinuousLinearMap.inl ℝ Pos Pos).comp (ContinuousLinearMap.snd ℝ Pos Pos)
  have hvel : JetH unitW (1/2:ℝ) r Phase (fun (_ : ℝ) y=>L y) :=
    jet_linear (by norm_num) hr L
  have hpos : JetH unitW (1/2:ℝ) r Pos (fun t (y : Phase)=>G' t y.1) := by
    simpa using jet_precomp_affine (by norm_num : (0:ℝ)≤1/2) r (ContinuousLinearMap.fst ℝ Pos Pos) 0 hGJ
  have hForce := jet_postcomp r (ContinuousLinearMap.inr ℝ Pos Pos) hpos
  have hF : JetH unitW (1/2:ℝ) r Phase F := by
    have h := jet_add r hvel hForce
    have he : (fun t (z : Phase)=>L z+ContinuousLinearMap.inr ℝ Pos Pos (G' t z.1))=F := by
      funext t z
      simp [L,F,vlasovField]
    rw [he] at h
    exact h
  have hFc : Continuous (Function.uncurry F) := by
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : r≠0) with ⟨k,rfl⟩
    exact hF.1
  have hGL (t : ℝ) : LipschitzWith K (G' t) := hG _
  have hFL := lipschitzWith_vlasovField hGL
  obtain ⟨ψ,hψ⟩ := exists_flow_of_lipschitz_timedep hFc hFL
  let S : Set (ℝ×ℝ) := Icc 0 T ×ˢ Icc 0 T
  have hSc : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hJ := flow_jet (by norm_num : (0:ℝ)≤1/2) (by norm_num) hr hF hψ S hSc.isBounded
  let q : Icc (0:ℝ) T→S := fun t=>⟨(0,t),⟨le_rfl,hT⟩,t.property⟩
  have hq : Continuous q := Continuous.subtype_mk (continuous_const.prodMk continuous_subtypeVal) _
  have hJ' := jet_reindex r hJ hq
  have he : (fun (t : Icc (0:ℝ) T) z=>ψ (q t).1.1 (q t).1.2 z)=(fun (t : Icc (0:ℝ) T) z=>φ 0 t z) := by
    funext t z
    have hh := timedepFlow_sub_le (lipschitzWith_vlasovField hG) hφ hψ
      (e:=fun _=>0) continuous_const (s:=0) (t:=(t:ℝ))
      (fun s hs y=>by
        have hs' : s ∈ Icc (0:ℝ) T := by
          rw [uIcc_of_le t.property.1] at hs
          exact ⟨hs.1,hs.2.trans t.property.2⟩
        have heq : (c s:ℝ)=s := clamp_eq_self hs'
        simp [F,G',vlasovField,heq]) z
    have hz : φ 0 t z=ψ 0 t z := by
      simpa only [intervalIntegral.integral_zero,abs_zero,mul_zero,norm_le_zero_iff,sub_eq_zero] using hh
    exact hz.symm
  rwa [he] at hJ'

end RieszChaos.ProofsB
