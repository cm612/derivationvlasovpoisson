module
public import ChaosF.Section7.Proofs.HatMatrixFourMajor
public import ChaosF.Section7.Proofs.HatTestsVisitScales

@[expose] public section
namespace ChaosF.Proofs
open Set Metric MeasureTheory S6 S7 Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000 in
theorem hat_matrix_coarse_weight_symm {N : ℕ} (F : Pred) (s Cf : ℝ) (z w : Phase) :
    matrixCoarseWeight F N s Cf z w=matrixCoarseWeight F N s Cf w z := by
  unfold matrixCoarseWeight
  rw [coarseEncounter_symm F N s _ _ Cf z w]

set_option maxHeartbeats 800000 in
/-- The uniform weighted confidence test now takes only a local
majorant for the physical weight. The multiplier gate, all time and
radius restrictions, and the hatted density factor are discharged. -/
theorem hat_matrix_confidence (P : Prof) (hP : P.Ok) (Bs : ℕ→ℝ)
    (T pad Cf cf κ Cc Cl : ℝ) (mc ml : ℕ) (hκ : 0<κ)
    (χ : ℝ→ℝ) (hχ : RadialCutoff χ) :
    ∃ C D : ℝ,0<C ∧ 0<D ∧ ∃ N₀ : ℕ,∀ (F : Pred) (N : ℕ) (L : Restart N),
      N₀≤N→F.Setup L.I.a P Bs T pad Cf cf N→OutRestart P F L (Cl*logScale N^ml)→
      ∀ (d : ℕ) (z : ℝ), z∈Icc (F.E.ε N) (scRho N) →
      let μ := curJointMarkLaw F N L.I.a
      let ν := RepulsiveChaos.markLaw F.E.f L.I.a
      IsProbabilityMeasure μ ∧ μ.map Prod.fst≤ENNReal.ofReal D • ν ∧ μ.map (hatMatrixPhysical N)=ν ∧
      ∀ (Q : (Fin (d+2)→Phase×Pos)→ℝ),Measurable Q→(∀ w,0≤Q w)→
      ∀ (Q' : (Fin (d+2)→Phase×Pos)→ℝ≥0∞),Measurable Q'→
      (∀ w (ξ : Pos),Q' (Function.update w 1 ((w 1).1,ξ))=Q' w)→
      (∀ w,‖(w 1).2‖≤1→matrixCoarseWeight F N L.I.a Cf (w 0).1 (w 1).1=1→ENNReal.ofReal (Q w)≤Q' w)→
      ∀ (m : ℝ),0≤m→(∫⁻ w,Q' w ∂(Measure.pi fun _ : Fin (d+2)=>μ))≤ENNReal.ofReal m→
      ∀ n : ℕ,1≤n→
      let U := hatMatrixProbeTuple F L χ (κ*z) (fun a=>hatMatrixMask F L ((250000/gz 2 N)*(Cc*logScale N^mc)) (a 1) (a 0)) Q
      ∃ G : Set (Config N×(Fin N→Pos)),MeasurableSet G ∧
        curJointLaw F N L.I.a Gᶜ≤ENNReal.ofReal (Real.exp (-(n:ℝ))) ∧
        ∀ Z∈G,∀ w : (Fin (d+2)→Fin N)→ℝ,(∀ a,0≤w a ∧ w a≤1)→∀ J : ℝ,0≤J→
        (∀ i,∑ a∈Finset.univ.filter (fun a=>i∈Finset.univ.image a),w a*U a Z≤J)→
        ∑ a,w a*U a Z≤2*Real.exp 1*((N:ℝ)^(d+2)*(C*(z/scRf N)^2*m))+2*(n:ℝ)*(d+2)*J := by
  by_cases hCf : 0≤Cf
  swap
  · exact ⟨1,1,by norm_num,by norm_num,0,fun F N L _ hF=>False.elim (hCf hF.env.data.C_pos.le)⟩
  by_cases hpad : 0<pad
  swap
  · exact ⟨1,1,by norm_num,by norm_num,0,fun F N L _ hF=>False.elim (hpad hF.env.data.pad_pos)⟩
  obtain ⟨D,Dh,hD,hDh,N₁,hden⟩ := cur_shift_density_bounds P hP Bs T pad Cf cf
  obtain ⟨K,hK,H⟩ := hat_matrix_mask_conditional Cf hCf
  obtain ⟨N₂,hscale⟩ := cur_shift_launch_scales Cf pad hpad Bs
  obtain ⟨N₃,habsolute⟩ := signed_incr_absolute_scales
  obtain ⟨N₄,houter⟩ := hat_tests_outer_budgets Cf κ K Cc hCf hκ Bs mc
  let C := 1024*D*(volume (ball (0:Pos) 1)).toReal*1001*κ^2+1
  refine ⟨C,Dh,by unfold C; positivity,hDh,N₁+N₂+N₃+N₄,?_⟩
  intro F N L hN hF hOut d z hz μ ν
  obtain ⟨hhat,hprob,hdenpos,hdenhat,hdens,hunit,_⟩ := hden F N L.I.a (by omega) hF
  obtain ⟨_,_,_,hexp,hgeom,hd,hs,_,hRbf,hτ₀,hτpad,_,hRτ,_,_,_,_,_,_⟩ :=
    hscale N (by omega) F.E.β hF.env.beta
  have hΓ := (habsolute N (by omega) hF.two).2.1
  obtain ⟨hK₀,hsmallRow,hrho,hsmall,hshift,hshiftR,hshiftV,_⟩ := houter N (by omega) hF.two L hOut.2.1
  have hn₀ : 0<(N:ℝ) := by exact_mod_cast (show 0<N from lt_of_lt_of_le (by decide) hF.two)
  have hτ : 0<scTau N := Real.rpow_pos_of_pos hn₀ _
  have hR : 0<scRf N := Real.rpow_pos_of_pos hn₀ _
  have hε : 0<F.E.ε N := Real.rpow_pos_of_pos hn₀ _
  have hz₀ : 0<z := hε.trans_le hz.1
  have hr : 0<κ*z := mul_pos hκ hz₀
  have hrR : 2*(κ*z)≤scRf N/2 := by
    linarith only [mul_le_mul_of_nonneg_left hz.2 (show 0≤2*κ by positivity),hrho,show 2*(κ*z)=2*κ*z by ring]
  have hτs : scTau N≤min 1 (pad/2) := le_min (by linarith) hτpad
  have hs' : 2*Cf*scTau N+2*(scRf N/scTau N)≤scBf N/2 := hs.trans (by linarith [show 0≤scBf N by exact Real.rpow_nonneg hn₀.le _])
  have hμ : IsProbabilityMeasure μ := cur_joint_mark_prob L.I.a P hP Bs T pad Cf cf hF hhat hprob
  have hμh : μ.map Prod.fst≤ENNReal.ofReal Dh • ν := by
    change (curJointMarkLaw F N L.I.a).map Prod.fst≤_
    rw [cur_joint_mark_hat L.I.a P hP Bs T pad Cf cf hF hhat hprob]
    exact hdenhat
  have hμp : μ.map (hatMatrixPhysical N)=ν :=
    cur_joint_mark_shift L.I.a P hP Bs T pad Cf cf hF hdenpos hhat
  refine ⟨hμ,hμh,hμp,?_⟩
  intro Q hQm hQ₀ Q' hQ'm hQ'f hdom m hm hmean n hn U
  let B := (250000/gz 2 N)*(Cc*logScale N^mc)
  let g := fun a : Fin (d+2)→Fin N=>hatMatrixMask F L B (a 1) (a 0)
  let B' := (1024*D*(volume (ball (0:Pos) 1)).toReal*1001)*(κ*z/scRf N)^2
  have hB' : 0≤B' := by unfold B'; positivity
  have hg (a : Fin (d+2)→Fin N) := hat_matrix_mask_meas L P hP Bs T pad Cf cf B hF hOut.1 (a 1) (a 0)
  have hpoint (a : Fin (d+2)→Fin N) (p : Config N×(Fin N→Pos))
      (he : hatMatrixTupleEvent F L χ (κ*z) g a p) :
      ENNReal.ofReal (Q (fun t=>(p.1 (a t),p.2 (a t))))≤Q' (fun t=>(p.1 (a t),p.2 (a t))) := by
    obtain ⟨ha,hg',hu,hFine⟩ := he
    let M : Fin 1→Fin N×Fin N := fun _=>(a 1,a 0)
    have hQ' (t : ℝ) (ht : t∈Icc L.I.b L.T') (hne : F.mult L.I.a (shift p.1 p.2) (a 1) (a 0)≠0) :
        ‖Qhat F L χ p.1 (shift p.1 p.2) (a 1) (a 0) t‖≤scRf N/2 := by
      have hel : ∃ η : Fin N→Pos,(∀ k,‖η k‖≤1) ∧ F.mult L.I.a (shift p.1 η) (a 1) (a 0)≠0 :=
        ⟨p.2,hu,hne⟩
      exact (hat_tests_row_jets L χ P hP Bs T pad Cf cf hF hOut.1 hOut.2.1 hτ hexp hΓ hshift p.1 M 0
        ((hg'.1 hel).trans hK₀) hshiftR hshiftV hg'.2.1 hel p.2 hu t ht).1
    have hAc := hat_matrix_coarse_dom L χ P Bs T pad Cf cf hF hOut.1 hτpad hexp hs' hRbf
      p.1 p.2 hu (κ*z) hr hrR (a 1) (a 0) hg'.2.2.1 hg'.2.2.2 hQ' hFine
    exact hdom _ (hu _) ((hat_matrix_coarse_weight_symm F L.I.a Cf (p.1 (a 0)) (p.1 (a 1))).trans hAc)
  obtain ⟨G,hGm,hGp,hG⟩ := hat_matrix_weighted_test L χ (κ*z) P hP Bs T pad Cf cf hχ hF hOut.1
    hhat hprob g hg Q hQm hQ₀ Q' hQ'm hQ'f hpoint n hn B' m hB' hm hmean
    (fun M hM Zh u=>by
      rw [ENNReal.ofReal_pow hB']
      exact H L χ P hP Bs T pad cf hχ hF hOut.1 hOut.2.1 hτ hτs hR hRτ hsmall hexp hgeom
        (κ*z) hr hrR hd hs' hRbf B hK₀ hsmallRow hΓ hshift hshiftR hshiftV D hD.le hprob hdens hunit M hM hn Zh u)
  refine ⟨G,hGm,hGp,?_⟩
  intro Z hZ w hw J hJ hj
  refine (hG Z hZ w hw J hJ hj).trans (add_le_add ?_ le_rfl)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ hm
  unfold B' C
  have he : (κ*z/scRf N)^2=κ^2*(z/scRf N)^2 := by ring
  rw [he]
  nlinarith [sq_nonneg (z/scRf N)]

end ChaosF.Proofs
