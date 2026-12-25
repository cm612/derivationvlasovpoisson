module
public import ChaosF.Section4.Proofs.PartitionLengths
public import ChaosF.Section4.Proofs.FrameFineInputs
public import ChaosF.Section4.Proofs.FrameFinePower
public import ChaosF.Section4.Proofs.TestedAnd

@[expose] public section
namespace ChaosF.Proofs
open Set Finset Classical ChaosF.S6
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 700000 in
theorem frame_fine_work_of_restarts (Bs : ℕ → ℝ) (T pad Cf cf a : ℝ) (ha : 0 < a) (r : RunConst) (hr : r.Pos)
    (hLocal : FrameFineLocalInput) (hCount : FrameContactCountInput) :
    ∃ C : ℝ, 0 < C ∧ ∃ m m₁ mt : ℕ, ∀ (C' : ℝ) (m' : ℕ), ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ Kt : Pos → Pos, IsSmoothed Bs (E.K N) (scRho N) Kt →
        Tested (N := N) E a mt fun Z te => ∀ R : Run N, R.Valid E Z te pad Cf cf r →
          ∃ S : ℕ → Finset (Fin N), (∀ j < nSteps (innerLen T N) te, (R.inner E Z te j).IsList Z (C * logScale N ^ m) m₁ (S j)) ∧
            ∀ S' : ℕ → Finset (Fin N), (∀ j < nSteps (innerLen T N) te, S' j ⊆ S j ∧ (R.inner E Z te j).IsList Z (C' * logScale N ^ m') m₁ (S' j)) →
              ∀ g : ℕ, |∑ j ∈ (Finset.range (nSteps (innerLen T N) te)).filter (fun j => j / (nAvg T N * nInner T N) = g),
                (R.inner E Z te j).work E (fineK E Kt N) (S' j) ((R.inner E Z te j).ref E Z false)| ≤ (N : ℝ) ^ (-c) * (likelihoodScale N * scTau N) := by
  by_cases hT : 0<T
  swap
  · exact ⟨1,one_pos,0,0,0,fun _ _=>⟨1,one_pos,0,fun E hE hET=>(hT (hET ▸ hE.data.T_pos)).elim⟩⟩
  obtain ⟨C,hC,m,m₁,mt,hLcl⟩ := hLocal Bs T pad Cf cf (a+1) (by linarith) r hr
  obtain ⟨Cc,hCc,mc,mtc,n₁,hCount'⟩ := hCount T pad Cf cf (a+1) (by linarith) r hr
  obtain ⟨n₂,hpart⟩ := partition_lengths_proof T hT
  refine ⟨C,hC,m,m₁,max mt mtc+1,?_⟩
  intro C' m'
  obtain ⟨Cl,c₀,hCl,hc₀,ml,n₃,h₃⟩ := hLcl C' m'
  let B := Cl*(6+8*Cc)
  have hB : 0≤B := by unfold B; positivity
  obtain ⟨n₄,hsmall⟩ := frame_fine_omission_small B hB (ml+mc)
  obtain ⟨c,hc,n₅,hpower⟩ := frame_fine_two_power 7 1 c₀ (30*eta) (by norm_num) one_pos.le hc₀ (by norm_num [eta])
  refine ⟨c,hc,n₁+n₂+n₃+n₄+n₅,?_⟩
  intro E hE hET N hN h2 Kt hKt
  have hp : 1≤likelihoodScale N := Real.one_le_rpow (by exact_mod_cast (show 1≤N by omega)) (by norm_num [eta])
  obtain ⟨𝒯,G,hcard,hGood,hAll⟩ := tested_and_proof h2 (a:=a) (a':=a+1) (by linarith)
    (h₃ E hE hET N (by omega) h2 Kt hKt) (hCount' E hE hET N (by omega) h2) hp
  refine ⟨𝒯,G,hcard,hGood,?_⟩
  intro te hte Z hZ hPass R hRun
  obtain ⟨hR,hCcount⟩ := hAll te hte Z hZ hPass
  obtain ⟨S,hS,hRestart⟩ := hR R hRun
  refine ⟨S,hS,?_⟩
  intro S' hsub g
  obtain ⟨cert⟩ := hRestart S' hsub g
  obtain ⟨hno,hni,hna,hBlen,hOlen,hIlen,hAlen,hpart₁,hpart₂⟩ := hpart N (by omega)
  have hcount (l : ℕ) (hl : l<nSteps (blockLen E.T N) te) :
    ∑ j∈(range (nSteps (innerLen E.T N) te)).filter (fun j=>j/(nOuter E.T N*nInner E.T N)=l),
      (((R.inner E Z te j).touched Z).card:ℝ)≤
      Cc*logScale N^mc*(likelihoodScale N*(1+scBigH N/hc' N)) := by
    simpa only [hET] using hCcount R hRun l (by simpa only [hET] using hl)
  have hres := frame_fine_restart_bound R E Kt Z te S' g (Cl*logScale N^ml) c₀ hE h2
    (by have hL := mid_logScale_one_le N h2; positivity) Cc hCc.le mc
    (by simpa only [hET]) (by simpa only [hET]) (by simpa only [hET])
    (by simpa only [hET]) (by simpa only [hET]) (by simpa only [hET]) (by simpa only [hET])
    (by simpa only [hET]) (by simpa only [hET]) hcount cert
  have hsmall' := hsmall E pad Cf cf hE N (by omega) h2
  have h0 : 0≤likelihoodScale N*scTau N := by unfold likelihoodScale scTau powScale; positivity
  have hgain : Cl*logScale N^ml*(6+8*Cc)*logScale N^mc*(likelihoodScale N*scTau N)*
      (sStar2 E N/scH N+sStar2 E N/hc' N)≤powScale (-30) N*(likelihoodScale N*scTau N) := by
    calc
      _ = (B*logScale N^(ml+mc)*(sStar2 E N/scH N+sStar2 E N/hc' N))*(likelihoodScale N*scTau N) := by unfold B; rw [pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsmall' h0
  have hsum : 7*(N:ℝ)^(-c₀)*(likelihoodScale N*scTau N)+powScale (-30) N*(likelihoodScale N*scTau N)≤
      (N:ℝ)^(-c)*(likelihoodScale N*scTau N) := by
    unfold powScale
    have h := hpower N (by omega) h2
    norm_num at h ⊢
    simpa only [one_mul,add_mul] using mul_le_mul_of_nonneg_right h h0
  have hres' : |∑ j ∈ (range (nSteps (innerLen T N) te)).filter (fun j=>j/(nAvg T N*nInner T N)=g),
      (R.inner E Z te j).work E (fineK E Kt N) (S' j) ((R.inner E Z te j).ref E Z false)|≤
        7*(N:ℝ)^(-c₀)*(likelihoodScale N*scTau N)+
        Cl*logScale N^ml*(6+8*Cc)*logScale N^mc*(likelihoodScale N*scTau N)*
        (sStar2 E N/scH N+sStar2 E N/hc' N) := by
    simpa only [frameFineWorkAt,hET] using hres
  exact hres'.trans ((add_le_add le_rfl hgain).trans hsum)
end ChaosF.Proofs
