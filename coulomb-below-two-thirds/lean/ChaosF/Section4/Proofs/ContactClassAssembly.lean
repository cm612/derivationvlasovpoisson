module
public import ChaosF.Section4.Proofs.ContactClassEstimate
public import ChaosF.Section4.Proofs.ContactUniformAssembly
public import ChaosF.Section4.Proofs.ContactSpeedGrid

@[expose] public section
namespace ChaosF.Proofs
open Set Classical MeasureTheory S3 S4
set_option backward.isDefEq.respectTransparency false

theorem class_contacts_proof (T pad Cf cf a : ℝ) (ha : 0<a) (r : RunConst) (hr : r.Pos)
    (hSigned : Work.SignedUnif) (hFixed : Work.FixedUnif) :
    ∃ C : ℝ,0<C ∧ ∃ m mt N₀ : ℕ,∀ E : Env,E.Good pad Cf cf → E.T=T → ∀ N : ℕ,N₀≤N → 2≤N →
      Tested (N:=N) E a mt fun Z te=>∀ R : Run N,R.Valid E Z te pad Cf cf r → ∀ l<nSteps (blockLen T N) te,let D := R.block E Z te l
        ∀ (n : ℕ) (u : Fin n→ℝ) (y : Fin n→Pos) (i : Fin n→Fin N) (B V₀ V₁ M : ℝ),
          (n:ℝ)≤(N:ℝ)^10 → 1≤M →
          (∀ j,u j∈Icc 0 D.tf ∧ i j∈R.U E Z te l ∧ ‖(D.γ (u j) (i j)).1-y j‖≤3*rc' N ∧ SpeedClass N B V₀ V₁ (D.γ (u j) (i j)).2) →
          ContactTubes u y (hc' N/B) (20*rc' N) M V₀ V₁ →
          (n:ℝ)≤C*logScale N^m*(M*(likelihoodScale N*(1+scBigH N/hc' N))) := by
  obtain ⟨C,hC,n₁,hscalar⟩ := contact_uniform_of_signed hSigned Cf (2*r.C) (by linarith [hr.2.2.1])
  obtain ⟨Cf',hCf',mf,n₂,hfixed⟩ := hFixed Cf (1/100000) (2*r.C) (by norm_num [sigmaStar,eta]) (by linarith [hr.2.2.1]) 3
  obtain ⟨Cs,hCs,n₃,hspeed⟩ := contact_speed_grid_tests T pad Cf cf a ha
  obtain ⟨C',hC',n₄,hcount⟩ := contact_class_estimate r.CR C (2*r.C) Cs Cf' mf hr.1 hC (by linarith [hr.2.2.1]) hCs.le hCf'
  obtain ⟨n₅,hdata⟩ := contact_run_data T pad Cf cf r hr
  by_cases hT : 0<T
  swap
  · exact ⟨1,one_pos,0,0,0,fun E hE hET=>(hT (hET ▸ hE.data.T_pos)).elim⟩
  obtain ⟨n₆,hpart⟩ := partition_lengths_proof T hT
  refine ⟨C',hC',mf+12,12,n₁+n₂+n₃+n₄+n₅+n₆,?_⟩
  intro E hE hET N hN hN2
  obtain ⟨𝒯,G,hcard,hGood,hSpeed⟩ := hspeed E hE hET N (by omega) hN2
  refine ⟨𝒯,G,hcard,hGood,?_⟩
  intro te hte Z hZ hPass R hRun l hl D n u y i B V₀ V₁ M hn hM hContact hTubes
  have hl' : l<nSteps (blockLen E.T N) te := by simpa only [hET] using hl
  let P := contactRunPars E R
  let U := R.U E Z te l
  have hD := hdata E hET N (by omega) hN2 Z te R hRun l hl'
  have heW : sc eW N=scW N := by unfold sc eW scW powScale; norm_num
  have heH : sc eH N=scBigH N := by unfold sc eH scBigH powScale; norm_num
  have hD' : Work.Data E.ζ P (1/100000) (2*r.C) 3 U (fun _=>0) D.γ D.tf := by
    change Work.Data E.ζ ⟨scW N,D.ε,D.k,2*scBigH N*scW N/D.ε,0⟩
      (1/100000) (2*r.C) 3 (R.U E Z te l) (fun _=>0) D.γ D.tf
    simpa only [heW,heH] using hD
  have hExt := contact_run_exterior E pad Cf cf r hr N hN2 Z te R hRun l hl'
  have hExt' : (∫ u in (0:ℝ)..D.tf,contactExtSum E.ζ P.ε U D.γ u)≤(2*r.C)*P.k*scBigH N := hExt
  have hScalar' := hscalar N (by omega) hN2 E.ζ hE.cut hE.core P U D.γ D.tf hD'
  have hFixed' := hfixed E.ζ hE.cut hE.core N (by omega) hN2 P U (fun _=>0) D.γ D.tf hD'
  have hReady := (hRun l hl').1
  have hk : P.k≤r.CR*likelihoodScale N := hReady.k_up
  have htf : D.tf≤2*scBigH N := by
    have hh := hD'.horizon.2.1
    change D.tf≤(2*scBigH N*scW N/E.ε N)*(E.ε N/scW N) at hh
    have he : (2*scBigH N*scW N/E.ε N)*(E.ε N/scW N)=2*scBigH N := by
      have hε : 0<E.ε N := hD'.pos.2.1
      have hW : 0<scW N := hD'.pos.1
      field_simp
    rwa [he] at hh
  have hSpeed' := hSpeed te hte Z hZ hPass
  have hFast (u : ℝ) (hu : u∈Icc 0 D.tf) :
      (∑ i∈Finset.univ.filter (fun i=>logScale N^2/2≤‖(D.γ u i).2‖),(1+‖(D.γ u i).2‖))≤Cs*likelihoodScale N := by
    have hstart : 0≤D.t₀ := by
      change 0 ≤ startOf (blockLen E.T N) l
      rw [hET]; unfold startOf blockLen; positivity
    have hend : D.t₀+D.tf≤te := by
      change startOf (blockLen E.T N) l+(endOf (blockLen E.T N) te l-startOf (blockLen E.T N) l)≤te
      rw [add_sub_cancel]
      exact min_le_right _ _
    exact hSpeed' (D.t₀+u) ⟨by linarith [hu.1],by linarith [hu.2]⟩
  exact hcount N (by omega) hN2 E.β hE.beta E.ζ hE.cut P rfl rfl U D.γ D.tf hD' htf hk hScalar' hFixed' hExt' hFast
    n hn u y i B V₀ V₁ M hM hContact hTubes

end ChaosF.Proofs
