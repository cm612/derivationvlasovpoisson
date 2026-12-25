module
public import ChaosF.Section4.Proofs.ContactTimeRestrict
public import ChaosF.Section4.Proofs.RegularBlockSlot
public import ChaosF.Section4.Proofs.ContactExterior

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Classical S3
set_option backward.isDefEq.respectTransparency false

noncomputable def contactRunPars {N : ℕ} (E : Env) (R : Run N) : Work.Pars :=
  ⟨scW N,E.ε N,R.k,2*scBigH N*scW N/E.ε N,0⟩

/-- Restrict the terminal block's fixed set to one of its inner steps.
The set is unchanged and the exterior impulse retains the sharper
block bound. -/
theorem contact_step_data (T pad Cf cf : ℝ) (r : RunConst) (hr : r.Pos) :
    ∃ N₀ : ℕ,∀ E : Env,E.Good pad Cf cf → E.T=T →∀ N≥N₀,2≤N →
      ∀ (Z : ℝ→Config N) (te : ℝ) (R : Run N), R.Valid E Z te pad Cf cf r →
      ∀ j<nSteps (innerLen E.T N) te,
        let I := R.inner E Z te j
        let P := contactRunPars E R
        let γ := fun u=>Z (I.a+u)
        let tf := I.b-I.a
        let U := I.J
        0≤tf ∧ tf≤scH N ∧ likelihoodScale N≤P.k ∧ P.k≤r.CR*likelihoodScale N ∧
        Work.Data E.ζ P (1/100000) (2*r.C) 3 U (fun _=>0) γ tf ∧
        (∫ u in (0:ℝ)..tf,contactExtSum E.ζ P.ε U γ u)≤2*r.C*P.k*scBigH N := by
  by_cases hT : 0<T
  swap
  · exact ⟨1,fun E hE hET=>(hT (hET ▸ hE.data.T_pos)).elim⟩
  obtain ⟨n₁,hdata⟩ := contact_run_data T pad Cf cf r hr
  obtain ⟨n₂,hpart⟩ := partition_lengths_proof T hT
  refine ⟨max n₁ n₂,?_⟩
  intro E hE hET N hN hN2 Z te R hRun j hj I P γ tf U
  have hpart' := hpart N (by omega)
  have hlen := hpart'.2.2.2.2.2.1
  have hblock := hpart'.2.2.2.1
  have hl : 0 < innerLen T N := (by unfold scH powScale; positivity : 0<scH N/2).trans_le hlen.1
  have hB : 0<blockLen T N := (by unfold scBigH powScale; positivity : 0<scBigH N/2).trans_le hblock.1
  have hparts : blockLen T N=(↑(nOuter T N*nInner T N):ℝ)*innerLen T N := by
    calc
      _ = (nOuter T N:ℝ)*outerLen T N := hpart'.2.2.2.2.2.2.2.1
      _ = (nOuter T N:ℝ)*((nInner T N:ℝ)*innerLen T N) := by rw [←hpart'.2.2.2.2.2.2.2.2]
      _ = _ := by push_cast; ring
  let l := ⌊startOf (innerLen E.T N) j/blockLen E.T N⌋₊
  have hslot := regular_block_slot E.T N te j (by simpa [hET] using hl) (by simpa [hET] using hB)
    (by simpa [hET] using hparts) hj
  have hl' : l<nSteps (blockLen E.T N) te := hslot.1
  let D := R.block E Z te l
  obtain ⟨hReady,_,_,_,_⟩ := hRun l hl'
  have hab : I.a≤I.b := by
    change startOf (innerLen E.T N) j≤endOf (innerLen E.T N) te j
    refine le_min ?_ ?_
    · have h₀ : 0 ≤ innerLen E.T N := by rw [hET]; exact hl.le
      unfold startOf
      exact mul_le_mul_of_nonneg_right (by linarith) h₀
    · exact ((lt_div_iff₀ (show 0 < innerLen E.T N by rwa [hET])).mp ((Nat.lt_ceil).mp hj)).le
  have htf : tf≤scH N := by
    change endOf (innerLen E.T N) te j-startOf (innerLen E.T N) j≤_
    unfold endOf startOf
    have h := min_le_left (((j:ℝ)+1)*innerLen E.T N) te
    have h' : innerLen E.T N≤scH N := by rw [hET]; exact hlen.2
    linarith
  have hs : I.a-D.t₀∈Icc 0 D.tf := hslot.2 I.a ⟨le_rfl,hab⟩
  have ht : I.b-D.t₀∈Icc 0 D.tf := hslot.2 I.b ⟨hab,le_rfl⟩
  have hst : I.a-D.t₀≤I.b-D.t₀ := by linarith
  have hD := hdata E hET N (by omega) hN2 Z te R hRun l hl'
  have hExt := contact_run_exterior E pad Cf cf r hr N hN2 Z te R hRun l hl'
  have heW : sc eW N=scW N := by unfold sc eW scW powScale; norm_num
  have heH : sc eH N=scBigH N := by unfold sc eH scBigH powScale; norm_num
  have hD' : Work.Data E.ζ P (1/100000) (2*r.C) 3 U (fun _=>0) D.γ D.tf := by
    change Work.Data E.ζ ⟨scW N,D.ε,D.k,2*scBigH N*scW N/D.ε,0⟩
      (1/100000) (2*r.C) 3 (R.U E Z te l) (fun _=>0) D.γ D.tf
    simpa only [heW,heH] using hD
  have hR := contact_work_restrict E.ζ hE.cut P (1/100000) (2*r.C) 3 U D.γ D.tf (I.a-D.t₀) (I.b-D.t₀)
    hs.1 hst ht.2 hD'
  have htime : (I.b-D.t₀)-(I.a-D.t₀)=tf := by unfold tf; ring
  have heγ : (fun u : ℝ=>D.γ (I.a-D.t₀+u))=γ := by
    funext u
    change Z (D.t₀+(I.a-D.t₀+u)) = Z (I.a+u)
    congr 1; ring
  rw [htime,heγ] at hR
  have hExt' := contact_ext_restrict E.ζ hE.cut P.ε hD'.pos.2.1 D.tf
    (I.a-D.t₀) (I.b-D.t₀) D.γ U hs.1 hst ht.2 hD'.system
  rw [htime,heγ] at hExt'
  exact ⟨sub_nonneg.mpr hab,htf,hReady.k_low,hReady.k_up,hR,hExt'.trans hExt⟩

end ChaosF.Proofs
