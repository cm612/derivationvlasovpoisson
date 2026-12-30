module
public import ChaosF.Section7.Proofs.HatMatrixMaskConditional
public import ChaosF.Section7.Proofs.CurShiftLocalMean
public import ChaosF.Section7.Proofs.CurShiftJointMarginal
public import ChaosF.Section7.Proofs.HatTestsVisitGeometry
public import ChaosF.Section7.Proofs.HatTestsVisitScales
public import ChaosF.Section7.Proofs.SignedIncrAbsoluteScales
public import ChaosF.Section7.Proofs.CurShiftLaunchScales
public import ChaosF.Section7.Proofs.HatTestsPairWeights
public import ChaosF.Section7.Proofs.ArrHatDefs

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7 Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

noncomputable def out_o_hat_mask_bound (N : ℕ) (B : ℝ) (m : ℕ) :=
  (250000/gz 2 N)*(B*logScale N^m)

structure OutOHatWeightedSetup {N : ℕ} (F : Pred) (L : Restart N)
    (χ : ℝ→ℝ) (κ pad Cf B : ℝ) (m : ℕ) (D Dh : ℝ) : Prop where
  pad_bound : scTau N ≤ pad/2
  hat : IsProbabilityMeasure (F.hatLaw N L.I.a)
  off : ∀ x, IsProbabilityMeasure (F.offLaw N L.I.a x)
  mark : IsProbabilityMeasure (curJointMarkLaw F N L.I.a)
  positive : ∀ x,0<F.hatDens N L.I.a x
  off_unit : ∀ x,F.offLaw N L.I.a x {ξ | 1<‖ξ‖}=0
  coarse_mean : (curJointMarkLaw F N L.I.a).map Prod.fst ≤ ENNReal.ofReal Dh • RepulsiveChaos.markLaw F.E.f L.I.a
  physical_mean : (curJointMarkLaw F N L.I.a).map (hatMatrixPhysical N)=RepulsiveChaos.markLaw F.E.f L.I.a
  coarse_dom : ∀ (d : ℕ) z, z∈Icc (F.E.ε N) (scRho N) →
    ∀ (a : Fin (d+2)→Fin N) p,
    hatMatrixTupleEvent F L χ (κ*z) (fun a=>hatMatrixMask F L (out_o_hat_mask_bound N B m) (a 1) (a 0)) a p →
    matrixCoarseWeight F N L.I.a Cf (p.1 (a 0)) (p.1 (a 1)) = 1
  conditional : ∀ (d n : ℕ),1≤n→∀ z∈Icc (F.E.ε N) (scRho N),
    ∀ M : Fin n→Fin (d+2)→Fin N,Function.Injective (Function.uncurry M)→
    ∀ (Zh : Config N) (u : {i : Fin N // ¬∃ e,i=M e 1}→Pos),
    let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N=>Pos) (fun i=>∃ e,i=M e 1)
    (Measure.pi fun i : {i : Fin N // ∃ e,i=M e 1}=>F.offLaw N L.I.a (Zh i))
    {v | ∀ b,hatMatrixTupleEvent F L χ (κ*z)
      (fun a=>hatMatrixMask F L (out_o_hat_mask_bound N B m) (a 1) (a 0)) (M b) (Zh,e.symm (v,u))} ≤
      ENNReal.ofReal (((1024*D*(volume (Metric.ball (0:Pos) 1)).toReal*1001)*((κ*z)/scRf N)^2)^n)
  mask : ∀ (Zh : Config N) (ξ : Fin N→Pos), (∀ i,‖ξ i‖≤1) → ∀ S : Finset (Fin N),
    F.Coarse L.I.a Zh 20 (B*logScale N^m) S →
    ∀ i∈S,∀ j∈S,∀ z∈Icc (F.E.ε N) (scRho N),
      Fine F L false (shift Zh ξ) (arr_hat_y F L χ Zh (shift Zh ξ)) κ z (Icc L.I.b L.T') i j →
      hatMatrixMask F L (out_o_hat_mask_bound N B m) j i Zh ∧ (F.cgraph L.I.a Zh 20).Adj i j

set_option maxHeartbeats 750000 in
theorem out_o_hat_five_setup (P : Prof) (hP : P.Ok) (Bs : ℕ→ℝ)
    (T pad Cf cf κ B : ℝ) (m : ℕ) (hκ : 0<κ) (χ : ℝ→ℝ) (hχ : RadialCutoff χ) :
    ∃ D Dh : ℝ,0<D ∧ 0<Dh ∧ ∃ N₀ : ℕ,∀ (F : Pred) (N : ℕ) (L : Restart N),N₀≤N→
      F.Setup L.I.a P Bs T pad Cf cf N → (∃ Λ,OutRestart P F L Λ) →
      OutOHatWeightedSetup F L χ κ pad Cf B m D Dh := by
  by_cases hCf : 0≤Cf
  swap
  · exact ⟨1,1,one_pos,one_pos,0,fun _ _ _ _ h=>False.elim (hCf h.env.data.C_pos.le)⟩
  by_cases hp : 0<pad
  swap
  · exact ⟨1,1,one_pos,one_pos,0,fun _ _ _ _ h=>False.elim (hp h.env.data.pad_pos)⟩
  obtain ⟨K,hK,H⟩ := hat_matrix_mask_conditional Cf hCf
  obtain ⟨D,Dh,hD,hDh,N₁,hden⟩ := cur_shift_density_bounds P hP Bs T pad Cf cf
  obtain ⟨N₂,h₂⟩ := hat_tests_outer_budgets Cf κ K B hCf hκ Bs m
  obtain ⟨N₃,h₃⟩ := cur_shift_launch_scales Cf pad hp Bs
  obtain ⟨N₄,h₄⟩ := signed_incr_absolute_scales
  refine ⟨D,Dh,hD,hDh,N₁+N₂+N₃+N₄,?_⟩
  intro F N L hn h ⟨Λ,hOut⟩
  obtain ⟨hhat,hprob,hpos,hdom,hcap,hzero,hunit⟩ := hden F N L.I.a (by omega) h
  obtain ⟨hK₀,hrow,hrR,hsmall,hshift,hshiftR,hshiftV,_⟩ := h₂ N (by omega) h.two L hOut.2.1
  obtain ⟨_,_,_,hexp,hgeom,hd,hs,_,hRbf,hτ₀,hτpad,_,hRτ,_,hf,hy,hu,_,_⟩ :=
    h₃ N (by omega) F.E.β h.env.beta
  have hΓ := (h₄ N (by omega) h.two).2.1
  have hn₀ : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by have := h.two; omega)
  have hτ : 0 < scTau N := Real.rpow_pos_of_pos hn₀ _
  have hR : 0 < scRf N := Real.rpow_pos_of_pos hn₀ _
  have hε : 0 < F.E.ε N := Real.rpow_pos_of_pos hn₀ _
  have hτs : scTau N ≤ min 1 (pad/2) := le_min (by linarith) hτpad
  have hrad (z : ℝ) (hz : z∈Icc (F.E.ε N) (scRho N)) : 2*(κ*z)≤scRf N/2 := by
    nlinarith [hz.2]
  have hh := cur_joint_mark_hat L.I.a P hP Bs T pad Cf cf h hhat hprob
  have hm := cur_joint_mark_shift L.I.a P hP Bs T pad Cf cf h hpos hhat
  refine ⟨hτpad,hhat,hprob,cur_joint_mark_prob L.I.a P hP Bs T pad Cf cf h hhat hprob,
    hpos,hunit,hh.symm ▸ hdom,hm,?_,?_,?_⟩
  · intro d z hz a p hp
    let i := a 1
    let j := a 0
    have hjets (t : ℝ) (ht : t∈Icc L.I.b L.T')
        (hc : F.mult L.I.a (shift p.1 p.2) i j≠0) :
        ‖Qhat F L χ p.1 (shift p.1 p.2) i j t‖≤scRf N/2 := by
      have he : ∃ η : Fin N→Pos, (∀ k,‖η k‖≤1) ∧ F.mult L.I.a (shift p.1 η) i j≠0 :=
        ⟨p.2,hp.2.2.1,hc⟩
      exact (hat_tests_row_jets L χ P hP Bs T pad Cf cf h hOut.1 hOut.2.1 hτ hexp hΓ hshift
        p.1 (fun _ : Fin 1=>(i,j)) 0 ((hp.2.1.1 he).trans hK₀) hshiftR hshiftV
        hp.2.1.2.1 he p.2 hp.2.2.1 t ht).1
    unfold matrixCoarseWeight
    rw [coarseEncounter_symm F N L.I.a _ _ Cf (p.1 j) (p.1 i)]
    change matrixCoarseWeight F N L.I.a Cf (p.1 i) (p.1 j)=1
    exact hat_matrix_coarse_dom L χ P Bs T pad Cf cf h hOut.1 hτpad hexp
      (hs.trans (by linarith [show 0≤scBf N from Real.rpow_nonneg hn₀.le _])) hRbf
      p.1 p.2 hp.2.2.1 (κ*z) (mul_pos hκ (hε.trans_le hz.1)) (hrad z hz) i j
      hp.2.1.2.2.1 hp.2.1.2.2.2 hjets hp.2.2.2
  · intro d n hn z hz M hM Zh u
    have hB : 0 ≤ (1024*D*(volume (Metric.ball (0:Pos) 1)).toReal*1001)*((κ*z)/scRf N)^2 := by positivity
    rw [ENNReal.ofReal_pow hB]
    exact H L χ P hP Bs T pad cf hχ h hOut.1 hOut.2.1 hτ hτs hR hRτ hsmall hexp hgeom
      (κ*z) (mul_pos hκ (hε.trans_le hz.1)) (hrad z hz) hd
      (hs.trans (by linarith [show 0≤scBf N from Real.rpow_nonneg hn₀.le _])) hRbf _
      hK₀ hrow hΓ hshift hshiftR hshiftV D hD.le hprob hcap hzero M hM hn Zh u
  · intro Zh ξ hξ S hS i hi j hj z hz hv
    have hv' := (hat_tests_fine_symm L χ Zh (shift Zh ξ) κ z i j _).mp hv
    have hs' : 2*Cf*scTau N+2*(scRf N/scTau N)≤scBf N/2 :=
      hs.trans (by linarith [show 0≤scBf N from Real.rpow_nonneg hn₀.le _])
    refine ⟨hat_matrix_mask_of_coarse L P hP Bs T pad Cf cf 20 _ h hOut.1
      hexp hR hτ hf hy hu hs' hRbf Zh ξ hξ S hS j i hj hi hv'.2.1,?_⟩
    exact hat_tests_fine_coarse_adj L χ P hP Bs T pad Cf cf h hOut.1 hOut.2.1 Zh ξ hξ
      hexp hR hτ hΓ hshift hshiftR hshiftV hs' hRbf _ κ z hK₀ hκ.le (hε.le.trans hz.1)
      (hrad z hz) i j (hat_tests_survivor_row L χ P hP Bs T pad Cf cf _ h hOut.1 Zh S hS
        hexp hR hτ hf hy hu i hi j hj) hv

end ChaosF.Proofs
