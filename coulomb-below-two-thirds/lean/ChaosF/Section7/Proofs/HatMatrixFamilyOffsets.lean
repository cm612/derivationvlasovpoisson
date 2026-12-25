module
public import ChaosF.Section7.Proofs.HatMatrixActiveOffsets
public import ChaosF.Section7.Proofs.HatTestsPairMeas
public import ChaosF.Section7.Proofs.CurShiftDensityBounds

@[expose] public section
namespace ChaosF.Proofs
open Set Metric MeasureTheory S6 S7 Classical
open scoped ENNReal

/-- Actual translated fine event, with no replacement of the multiplier
gate. This is the shared measurable event for the weighted matrix tests. -/
def hatMatrixFine {N : ℕ} (F : Pred) (L : Restart N) (χ : ℝ→ℝ) (Zh : Config N)
    (ξ : Fin N→Pos) (r : ℝ) (i j : Fin N) : Prop :=
  let Z := shift Zh ξ
  Fine F L false Z (fun i j t=>ypos F L false Z i j t+
    if F.mult L.I.a Z i j=0 then 0 else Qhat F L χ Zh Z i j t) 1 r (Icc L.I.b L.T') i j

theorem hat_matrix_fine_meas {N : ℕ} {F : Pred} (L : Restart N) (χ : ℝ→ℝ)
    (P : Prof) (hP : P.Ok) (Bs : ℕ→ℝ) (T pad Cf cf : ℝ) (hχ : RadialCutoff χ)
    (hF : F.Setup L.I.a P Bs T pad Cf cf N) {Λ : ℝ} (hL : L.Ok F Λ) (r : ℝ) (i j : Fin N) :
    MeasurableSet {p : Config N×(Fin N→Pos)|hatMatrixFine F L χ p.1 p.2 r i j} := by
  have h := hat_tests_pair_meas L χ P hP Bs T pad Cf cf hχ hF hL i j r
  have hm : Measurable (fun p : Config N×(Fin N→Pos)=>(p.1,shift p.1 p.2)) := by unfold shift; fun_prop
  exact hm h

theorem hat_matrix_fine_fixed_meas {N : ℕ} {F : Pred} (L : Restart N) (χ : ℝ→ℝ)
    (P : Prof) (hP : P.Ok) (Bs : ℕ→ℝ) (T pad Cf cf : ℝ) (hχ : RadialCutoff χ)
    (hF : F.Setup L.I.a P Bs T pad Cf cf N) {Λ : ℝ} (hL : L.Ok F Λ) (r : ℝ) (i j : Fin N)
    (Zh : Config N) :
    MeasurableSet {ξ : Fin N→Pos|hatMatrixFine F L χ Zh ξ r i j} := by
  have hm : Measurable (fun ξ : Fin N→Pos=>(Zh,ξ)) := measurable_const.prodMk measurable_id
  exact hm (hat_matrix_fine_meas L χ P hP Bs T pad Cf cf hχ hF hL r i j)

set_option maxHeartbeats 800000 in
/-- Conditional joint hit bound for the actual gated pairs when only
one offset per pair is integrated. All other offsets, including the
partner offsets and auxiliary kernel labels, stay fixed. -/
theorem hat_matrix_family_offsets (Cf : ℝ) (hCf : 0≤Cf) :
    ∃ K : ℝ,0<K ∧ ∀ {F : Pred} {N n : ℕ} (L : Restart N) (χ : ℝ→ℝ)
      (P : Prof) (hP : P.Ok) (Bs : ℕ→ℝ) (T pad cf : ℝ) (hχ : RadialCutoff χ)
      (hF : F.Setup L.I.a P Bs T pad Cf cf N) {Λ : ℝ} (hL : L.Ok F Λ) (hOut : L.Outer)
      (hτ : 0<scTau N) (hτs : scTau N≤min 1 (pad/2)) (hR : 0<scRf N) (hRτ : scRf N≤scTau N)
      (hsmall : 2*K*scTau N*T0 L≤scRf N)
      (hexp : Real.exp (max 1 Cf*scTau N)≤2)
      (hgeom : 4*scTau N+2*((8748*max 0 (Bs 1)+364)/gz 1 N+6*Cf*scTau N^2)≤1/4)
      (Zh : Config N) (M : Fin n→Fin N×Fin N) (hM : IsMatching M)
      (j : Fin n↪Fin N) (hj : ∀ e,j e=(M e).1)
      (r : ℝ) (hr : 0<r) (hrR : 2*r≤scRf N/2)
      (hd : 2*Cf*scTau N≤scBf N/8)
      (hs : 2*Cf*scTau N+2*(scRf N/scTau N)≤scBf N/2) (hRbf : 16*scRf N≤scBf N)
      (hfast : ∀ e,scBf N/4≤spd F L false Zh (M e).1 (M e).2)
      (eligible : Fin n→Prop)
      (he : ∀ e η,(∀ k,‖η k‖≤1)→F.mult L.I.a (shift Zh η) (M e).1 (M e).2≠0→eligible e)
      (hrow : ∀ e,eligible e→let i := (M e).1; let j := (M e).2
        (4320*max 0 (Bs 1))*(∑ k∈(Finset.univ.erase i).erase j,
          (F.Bw L.I.a Zh (Icc L.I.b L.T') i k+F.Bw L.I.a Zh (Icc L.I.b L.T') j k))≤1/4)
      (hQ : ∀ e,eligible e→∀ η : Fin N→Pos,(∀ i,‖η i‖≤1)→
        ∀ t∈Icc L.I.b L.T',‖Qhat F L χ Zh (shift Zh η) (M e).1 (M e).2 t‖≤scRf N/2 ∧
          ‖deriv (Qhat F L χ Zh (shift Zh η) (M e).1 (M e).2) t‖≤spd F L false Zh (M e).1 (M e).2)
      (D : ℝ) (hD : 0≤D)
      (hprob : ∀ z,IsProbabilityMeasure (F.offLaw N L.I.a z))
      (hdens : ∀ z ξ,ENNReal.ofReal (F.offDens N L.I.a z ξ)≤ENNReal.ofReal D)
      (hunit : ∀ z ξ,1<‖ξ‖→ENNReal.ofReal (F.offDens N L.I.a z ξ)=0)
      (u : {i : Fin N // i∉Set.range j}→Pos),
      let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N=>Pos) (fun i=>i∈Set.range j)
      (Measure.pi fun i : {i : Fin N // i∈Set.range j}=>F.offLaw N L.I.a (Zh i))
        {x | (∀ d : Fin n,hatMatrixFine F L χ Zh (e.symm (x,u)) r (M d).1 (M d).2) ∧
          ∀ i,‖e.symm (x,u) i‖≤1}≤
        ENNReal.ofReal ((1024*D*(volume (ball (0:Pos) 1)).toReal*1001)*(r/scRf N)^2)^n := by
  classical
  obtain ⟨K,hK,H⟩ := hat_tests_tuple_hits Cf hCf
  refine ⟨K,hK,?_⟩
  intro F N n L χ P hP Bs T pad cf hχ hF Λ hL hOut hτ hτs hR hRτ hsmall hexp hgeom
    Zh M hM j hj r hr hrR hd hs hRbf hfast eligible he hrow hQ D hD hprob hdens hunit u e
  let E := {ξ : Fin N→Pos|∀ d : Fin n,hatMatrixFine F L χ Zh ξ r (M d).1 (M d).2}
  have hE : MeasurableSet E := by
    have he : E=⋂ d : Fin n,{ξ : Fin N→Pos|hatMatrixFine F L χ Zh ξ r (M d).1 (M d).2} := by ext ξ; simp [E]
    rw [he]
    exact MeasurableSet.iInter fun d=>hat_matrix_fine_fixed_meas L χ P hP Bs T pad Cf cf hχ hF hL r (M d).1 (M d).2 Zh
  letI (i : Fin N) : IsProbabilityMeasure (F.offLaw N L.I.a (Zh i)) := hprob _
  let B := ENNReal.ofReal ((1024*D*(volume (ball (0:Pos) 1)).toReal*1001)*(r/scRf N)^2)^n
  have Hg (d : Fin n) : Measurable (fun x : Pos=>ENNReal.ofReal (F.offDens N L.I.a (Zh (j d)) x)) :=
    (cur_offdens_meas L.I.a P hP Bs T pad Cf cf hF).comp (measurable_const.prodMk measurable_id)
  change (Measure.pi fun i : {i : Fin N // i∈Set.range j}=>F.offLaw N L.I.a (Zh i))
    {x | e.symm (x,u)∈E ∧ ∀ i,‖e.symm (x,u) i‖≤1}≤B
  apply hat_matrix_active_probability M hM j hj (fun i=>F.offLaw N L.I.a (Zh i)) u E hE B
  intro ξ v
  let g := fun d x=>ENNReal.ofReal (F.offDens N L.I.a (Zh (j d)) x)
  let ν := fun d=>Measure.dirac (v d)
  letI (d : Fin n) : IsProbabilityMeasure (ν d) := inferInstance
  have H' := H L χ P Bs T pad cf hF hL hOut hτ hτs hR hRτ hsmall hexp hgeom Zh M hM ξ r hr hrR
    hd hs hRbf hfast eligible he hrow hQ g Hg (fun d=>hprob (Zh (j d))) ν D hD
    (fun d x=>hdens _ _) (fun d x hx=>hunit _ _ hx)
  exact H'

end ChaosF.Proofs
