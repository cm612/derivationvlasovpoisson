module
public import ChaosF.Section4.Proofs.FrameStepList
public import ChaosF.Section4.Proofs.FrameStepPower
public import ChaosF.Section4.Proofs.FrameStepTripleGrid
public import ChaosF.Section4.Proofs.PointwiseErr

@[expose] public section
namespace ChaosF.Proofs
open Set Finset Classical ChaosF.S4
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 700000 in
theorem frame_step_det {N : ℕ} (I : Step N) (E : Env) (χ : ℝ→ℝ) (Z : ℝ→Config N)
    {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) (hN : 2≤N) (ht : I.InTime E.T) (hI : I.Inner)
    (hZ : E.Solution Z) (hp : likelihoodScale N≤I.P)
    (Cl Lf Lw Lt Lq Λ : ℝ) (mi mf mw mt : ℕ)
    (hLq : 0≤Lq) (hCl : Cl≤Λ) (hLf : Lf≤Λ)
    (hΛ : Lf+Lw+Lt+2*((min (min mf mw) mt : ℕ):ℝ)*Lq≤Λ)
    (S₀ S Sfd Sw St : Finset (Fin N)) (hInner : InnerLists I E χ Z Cl mi S₀ S)
    (hsubF : Sfd⊆S) (hFdList : I.IsList Z Lf mf Sfd)
    (hFd : ∀ K∈({E.K N,nearK E χ N}:Set (Pos→Pos)),∀ back,
      ∑ i∈Sfd,∑ k∈univ.erase i,I.fdiff E Z K back i k≤Lf*(scH N*CPlus (E.ε N) (scH N) (scd N) N))
    (hWList : I.IsList Z Lw mw Sw) (hTList : I.IsList Z Lt mt St)
    (C' CP : ℝ) (m' mp : ℕ) (hCP : 0≤CP) (hlog : 1≤logScale N)
    (hP : I.P≤CP*logScale N^mp*pPlus (scH N) N)
    (cw ct cq c : ℝ)
    (hW : ∀ back,∀ S'⊆Sw,I.IsList Z (C'*logScale N^m') mw S' →
      |(I.work E (nearK E χ N) S' Z-I.work E (nearK E χ N) S' (I.ref E Z back))-I.signedWork E Z (nearK E χ N) back S'|≤
        (N:ℝ)^(-cw)*(likelihoodScale N*scH N))
    (hTr : ∀ back,∀ S'⊆St,I.IsList Z (C'*logScale N^m') mt S' →
      |I.signedWork E Z (nearK E χ N) back S' - I.tripleSum E χ (nearK E χ N) (E.ε N*powScale (-10350) N) (Step.dFlat N) back
        (fun _ _=>1) (Z (I.from' back)) S'|≤(N:ℝ)^(-ct)*(likelihoodScale N*scH N))
    (hCert : ∀ back,FrameStepTripleCert I E χ back (Z (I.from' back)) Lq (max 0 C'*CP) (m'+mp) cq)
    (hPow : ∀ A : ℝ,0≤A→(N:ℝ)^(-cw)*A+(N:ℝ)^(-ct)*A+(N:ℝ)^(-cq)*A≤(N:ℝ)^(-c)*A) :
    let M := min (min mf mw) mt
    ∃ Sf : Finset (Fin N), I.IsList Z Λ M Sf ∧ ∀ back,
      (∃ s : Fin N→ℝ,(∀ i∈Sf,∀ u∈Icc I.a I.b,‖I.dev E Z back u i‖ ≤ s i) ∧ ∑ i∈Sf,s i^2≤Λ*scH N) ∧
      ∑ i∈Sf,I.err E Z back i≤Λ*(scH N*CPlus (E.ε N) (scH N) (scd N) N) ∧
      ∀ S'⊆Sf,I.IsList Z (C'*logScale N^m') M S' →
        |I.work E (nearK E χ N) S' Z-I.work E (nearK E χ N) S' (I.ref E Z back)|≤
          (N:ℝ)^(-c)*(likelihoodScale N*scH N) := by
  intro M
  have hP₀ : 0≤I.P := (by unfold likelihoodScale; positivity : 0≤likelihoodScale N).trans hp
  obtain ⟨D₁,hD₁,hQ₁⟩ := hCert false
  obtain ⟨D₂,hD₂,hQ₂⟩ := hCert true
  obtain ⟨Sf,hsub₁,hsub₂,hsub₃,hd₁,hd₂,hList⟩ := frame_step_list I Z Sfd Sw St D₁ D₂ Lf Lw Lt Lq mf mw mt hLq hp
    hFdList hWList hTList hD₁ hD₂
  have hList' : I.IsList Z Λ M Sf := frame_list_mono hP₀ hΛ le_rfl hList
  have hsrc : Sf⊆S₀ := hsub₁.trans (hsubF.trans hInner.sub)
  have hh : 0<I.h := by rw [hI.1]; unfold scH powScale; positivity
  have hh' : 0≤scH N := by unfold scH powScale; positivity
  refine ⟨Sf,hList',?_⟩
  intro back
  obtain ⟨s,hs,hsum⟩ := hInner.square back
  refine ⟨⟨s,fun i hi=>hs i (hsrc hi),?_⟩,?_,?_⟩
  · exact (sum_le_sum_of_subset_of_nonneg hsrc (fun i _ _=>sq_nonneg _)).trans
      (hsum.trans (mul_le_mul_of_nonneg_right hCl hh'))
  · have hK := hFd (E.K N) (by simp) back
    have hnon (i k : Fin N) : 0≤I.fdiff E Z (E.K N) back i k := by
      unfold Step.fdiff
      exact intervalIntegral.integral_nonneg ht.order (fun _ _=>mul_nonneg (by unfold charge; positivity) (norm_nonneg _))
    calc
      _ ≤ ∑ i∈Sf,∑ k∈univ.erase i,I.fdiff E Z (E.K N) back i k :=
        sum_le_sum fun i _=>pointwise_err hE hN I ht hh Z hZ back i
      _ ≤ ∑ i∈Sfd,∑ k∈univ.erase i,I.fdiff E Z (E.K N) back i k :=
        sum_le_sum_of_subset_of_nonneg hsub₁ (fun i _ _=>sum_nonneg (fun k _=>hnon i k))
      _ ≤ _ := hK.trans (mul_le_mul_of_nonneg_right hLf (by
        unfold CPlus Omega a0 scH scd scD powScale likelihoodScale charge; positivity))
  · intro S' hsub hAd
    have hMw : M≤mw := (min_le_left _ _).trans (min_le_right _ _)
    have hMt : M≤mt := min_le_right _ _
    have hAdW := frame_list_mono hP₀ (le_refl _) hMw hAd
    have hAdT := frame_list_mono hP₀ (le_refl _) hMt hAd
    have h₁ := hW back S' (hsub.trans hsub₂) hAdW
    have h₂ := hTr back S' (hsub.trans hsub₃) hAdT
    have hO := frame_step_omission_bound I Z S' C' CP m' mp M hP₀ hCP hlog hP hAd
    have h₃ : |I.tripleSum E χ (nearK E χ N) (E.ε N*powScale (-10350) N) (Step.dFlat N) back
        (fun _ _=>1) (Z (I.from' back)) S'|≤(N:ℝ)^(-cq)*(likelihoodScale N*scH N) := by
      cases back
      · exact hQ₁ S' (hsub.trans hd₁) hO
      · exact hQ₂ S' (hsub.trans hd₂) hO
    exact (frame_step_abs_three _ _ _ _ _ _ h₁ h₂ h₃).trans
      (hPow _ (by unfold likelihoodScale scH powScale; positivity))
end ChaosF.Proofs
