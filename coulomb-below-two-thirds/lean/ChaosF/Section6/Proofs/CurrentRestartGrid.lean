module
public import ChaosF.Section7.RestartDefs
public import ChaosF.Section4.Proofs.FrameFinePredGeometry
public import ChaosF.Section4.Proofs.FdiffInnerGrid

@[expose] public section
namespace ChaosF.Proofs
open Set Finset Classical ChaosF.S6 ChaosF.S7

/-- A deterministic restart with the same time and scales as the
physical inner step, but nominal P = p. All current predictor and
reference pair weights are independent of the two auxiliary fields
of Step. This allows the product-law tests to be selected before
the physical run and its contact allowance are known. -/
noncomputable def currentGridRestart (T : ℝ) (N : ℕ) (te : ℝ) (j : ℕ) : Restart N :=
  let I : Step N := ⟨startOf (innerLen T N) j,endOf (innerLen T N) te j,scH N,scd N,∅,likelihoodScale N⟩
  ⟨I,endOf (outerLen T N) te (j/nInner T N),sch1 N,scH N,inMark I.a I.b⟩

theorem current_grid_restart_ok {N : ℕ} (E : Env) (Kt KR : Pos→Pos) (P : Prof) (Bs : ℕ→ℝ)
    (T pad Cf cf te Λ : ℝ) (hE : E.Good pad Cf cf) (hET : E.T=T) (hN : 2≤N)
    (hte : te∈Icc 0 T) (hΛ : 1≤Λ)
    (hKt : IsSmoothed Bs (E.K N) (scRho N) Kt) (hKR : IsTrunc Bs (scRf N) KR)
    (hni : 1≤nInner T N) (hna : 1≤nAvg T N)
    (hI : innerLen T N∈Icc (scH N/2) (scH N))
    (hO : outerLen T N∈Icc (sch1 N/2) (sch1 N))
    (hA : avgLen T N∈Icc (scTau N/2) (scTau N))
    (hpart : outerLen T N=(nInner T N:ℝ)*innerLen T N)
    (j : ℕ) (hj : j<nSteps (innerLen T N) te) :
    let F := frameFinePred E Kt KR P T N te (j/nInner T N/nAvg T N)
    let L := currentGridRestart T N te j
    F.Setup L.I.a P Bs T pad Cf cf N ∧ L.InnerL ∧ L.Ok F Λ := by
  intro F L
  obtain ⟨_,hsa,_,_,_,hb,hlen,hT',hTlen,_⟩ :=
    frame_fine_inner_geom E Kt KR P Bs T pad Cf cf te hE hET hN hte hKt hKR hni hna hI hO hA hpart j hj
  have hinner : L.InnerL := ⟨rfl,rfl,rfl,rfl⟩
  have hH : 0<scH N := by unfold scH powScale; positivity
  have hp : 0≤likelihoodScale N := by unfold likelihoodScale; positivity
  have hmu : 1≤muPlus (scH N) N := by
    unfold muPlus ChaosF.hc scH scD scW powScale
    exact le_add_of_nonneg_right (by positivity)
  have hpp : likelihoodScale N≤pPlus (scH N) N := le_mul_of_one_le_right hp hmu
  have hpp₀ : 0≤pPlus (scH N) N := hp.trans hpp
  have hallow : L.I.P≤Λ*pPlus L.I.h N := by
    change likelihoodScale N≤Λ*pPlus (scH N) N
    exact hpp.trans (le_mul_of_one_le_left hpp₀ hΛ)
  refine ⟨by simpa [F,L,currentGridRestart] using hsa,hinner,?_⟩
  refine ⟨Or.inr hinner,?_,?_,?_,?_,?_,?_,⟨le_rfl,hallow⟩,?_,?_,?_,?_⟩
  · simpa [L,currentGridRestart,F] using hsa.mem.1
  · simpa [L,currentGridRestart] using hb.1
  · simpa [L,currentGridRestart] using hlen
  · simpa [L,currentGridRestart] using hT'.1
  · simpa [L,currentGridRestart,F] using hT'.2
  · simpa [L,currentGridRestart] using hTlen
  · intro t
    change inMark L.I.a L.I.b t ∈ Icc (0:ℝ) 1
    unfold inMark
    split <;> simp
  · intro t ht
    change inMark L.I.a L.I.b t=1
    exact if_pos ht
  · intro t ht
    change inMark L.I.a L.I.b t=0
    apply if_neg
    intro hm
    change t ∈ Icc L.I.a L.I.b at hm
    have hh : 0≤L.h' := hH.le
    rcases ht with ht|ht <;> linarith [hm.1,hm.2]
  · change Measurable (inMark L.I.a L.I.b)
    simpa only [inMark,Set.indicator,Pi.zero_apply] using
      ((measurable_const : Measurable (fun _ : ℝ=>(1:ℝ))).indicator (measurableSet_Icc : MeasurableSet (Icc L.I.a L.I.b)))

end ChaosF.Proofs
