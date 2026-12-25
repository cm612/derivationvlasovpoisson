module
public import ChaosF.Section6.Proofs.CurrentSignedJointMeas
public import ChaosF.Section6.Proofs.InitialMeas
public import ChaosF.Section6.Proofs.CurrentSignedCanon
public import ChaosF.Section6.Proofs.CurrentProbabilityCore

@[expose] public section
namespace ChaosF.Proofs
open Set Finset MeasureTheory ChaosF.S6 ChaosF.S7 Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

noncomputable def currentProtectedList {F : Pred} {N : ℕ} (L : Restart N) (χ : ℝ→ℝ)
    (A : ℝ) (m : ℕ) (budget v row : ℝ) (Zh : Config N) (ξ : Fin N→Pos) (S : Finset (Fin N)) : Prop :=
  (Sᶜ.card:ℝ)≤budget ∧ S⊆F.canon L.I.a (shift Zh ξ) A m ∧
  |∑ i∈S,∑ j∈S.filter (fun j=>i<j),currentSignedWeight F L χ Zh (shift Zh ξ) i j|≤v ∧
  ∀ i∈S,∑ j∈S.erase i,|currentSignedWeight F L χ Zh (shift Zh ξ) i j|≤row

/-- Finite choice of a list preserves joint measurability. -/
theorem current_protected_finite_meas {X : Type*} [MeasurableSpace X] {N : ℕ}
    (w : Fin N→Fin N→X→ℝ) (hw : ∀ i j,Measurable (w i j))
    (K : Fin N→Set X) (hK : ∀ i,MeasurableSet (K i)) (budget v row : ℝ) :
    MeasurableSet {x : X | ∃ S : Finset (Fin N),(Sᶜ.card:ℝ)≤budget ∧
      (∀ i∈S,x∈K i) ∧ |∑ i∈S,∑ j∈S.filter (fun j=>i<j),w i j x|≤v ∧
      ∀ i∈S,∑ j∈S.erase i,|w i j x|≤row} := by
  have hh (S : Finset (Fin N)) : MeasurableSet {x : X |
      (Sᶜ.card:ℝ)≤budget ∧ (∀ i∈S,x∈K i) ∧ |∑ i∈S,∑ j∈S.filter (fun j=>i<j),w i j x|≤v ∧
      ∀ i∈S,∑ j∈S.erase i,|w i j x|≤row} := by
    let U := {x : X | (Sᶜ.card:ℝ)≤budget}
    let V := ⋂ i∈S,K i
    let W := {x : X | |∑ i∈S,∑ j∈S.filter (fun j=>i<j),w i j x|≤v}
    let Y := ⋂ i∈S,{x : X | ∑ j∈S.erase i,|w i j x|≤row}
    have hEq : {x : X | (Sᶜ.card:ℝ)≤budget ∧ (∀ i∈S,x∈K i) ∧
      |∑ i∈S,∑ j∈S.filter (fun j=>i<j),w i j x|≤v ∧
      ∀ i∈S,∑ j∈S.erase i,|w i j x|≤row}=U∩V∩W∩Y := by
      ext x
      simp only [U,V,W,Y,mem_inter_iff,mem_setOf_eq,mem_iInter]
      tauto
    rw [hEq]
    have hU : MeasurableSet U := by
      by_cases h : (Sᶜ.card:ℝ)≤budget <;> simp [U,h]
    have hV : MeasurableSet V := S.measurableSet_biInter fun i _=>hK i
    have hW : MeasurableSet W := measurableSet_le
      (Finset.measurable_sum _ (fun i _=>Finset.measurable_sum _ (fun j _=>hw i j))).abs measurable_const
    have hY : MeasurableSet Y := S.measurableSet_biInter fun i _=>measurableSet_le
      (Finset.measurable_sum _ (fun j _=>(hw i j).abs)) measurable_const
    exact ((hU.inter hV).inter hW).inter hY
  have he : {x : X | ∃ S : Finset (Fin N),(Sᶜ.card:ℝ)≤budget ∧
      (∀ i∈S,x∈K i) ∧ |∑ i∈S,∑ j∈S.filter (fun j=>i<j),w i j x|≤v ∧
      ∀ i∈S,∑ j∈S.erase i,|w i j x|≤row}=
      ⋃ S : Finset (Fin N),{x : X | (Sᶜ.card:ℝ)≤budget ∧ (∀ i∈S,x∈K i) ∧
      |∑ i∈S,∑ j∈S.filter (fun j=>i<j),w i j x|≤v ∧
      ∀ i∈S,∑ j∈S.erase i,|w i j x|≤row} := by
    ext x
    simp
  rw [he]
  exact MeasurableSet.iUnion hh

theorem current_shift_joint_meas (N : ℕ) :
    Measurable (fun x : Config N×(Fin N→Pos)=>shift x.1 x.2) := by
  apply Measurable.of_eval
  intro i
  have h1 := (measurable_pi_apply i).comp (measurable_fst : Measurable (Prod.fst : Config N×(Fin N→Pos)→Config N))
  have h2 := (measurable_pi_apply i).comp (measurable_snd : Measurable (Prod.snd : Config N×(Fin N→Pos)→Fin N→Pos))
  exact ((measurable_fst.comp h1).sub ((measurable_const (a:=scRf N)).smul h2)).prodMk (measurable_snd.comp h1)

set_option maxHeartbeats 750000 in
theorem current_physical_weight_meas {F : Pred} {N : ℕ} (L : Restart N) (χ : ℝ→ℝ)
    (hχ : RadialCutoff χ) (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf Λ : ℝ)
    (hF : F.Setup L.I.a P Bs T pad Cf cf N) (hL : L.Ok F Λ) (hP : F.P.Ok) (i j : Fin N) :
    Measurable (fun x : Config N×(Fin N→Pos)=>currentSignedWeight F L χ x.1 (shift x.1 x.2) i j) := by
  let g : Config N×(Fin N→Pos)→Config N×Config N := fun x=>(x.1,shift x.1 x.2)
  let w : Config N×Config N→ℝ := fun x=>currentSignedWeight F L χ x.1 x.2 i j
  have hg : Measurable g := measurable_fst.prodMk (current_shift_joint_meas N)
  have hw : Measurable w := current_signed_joint_meas F L χ hχ P Bs T pad Cf cf Λ hF hL hP i j
  change Measurable (w ∘ g)
  exact hw.comp hg

set_option maxHeartbeats 750000 in
/-- The existential protected-list property is jointly measurable. -/
theorem current_protected_list_meas {F : Pred} {N : ℕ} (L : Restart N) (χ : ℝ→ℝ)
    (hχ : RadialCutoff χ) (A : ℝ) (m : ℕ) (budget v row : ℝ)
    (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf Λ : ℝ) (hF : F.Setup L.I.a P Bs T pad Cf cf N)
    (hL : L.Ok F Λ) (hP : F.P.Ok) (hpad : scTau N≤pad/2) :
    MeasurableSet {x : Config N×(Fin N→Pos) | ∃ S, currentProtectedList (F:=F) L χ A m budget v row x.1 x.2 S} := by
  let X := Config N×(Fin N→Pos)
  let w : Fin N→Fin N→X→ℝ := fun i j x=>currentSignedWeight F L χ x.1 (shift x.1 x.2) i j
  let K : Fin N→Set X := fun i=>{x | i∈F.canon L.I.a (shift x.1 x.2) A m}
  have hw (i j : Fin N) : Measurable (w i j) :=
    current_physical_weight_meas (F:=F) L χ hχ P Bs T pad Cf cf Λ hF hL hP i j
  have hK (i : Fin N) : MeasurableSet (K i) :=
    (initial_canon_meas (F:=F) L.I.a A P Bs T pad Cf cf hF hpad m i).preimage (current_shift_joint_meas N)
  have H := current_protected_finite_meas w hw K hK budget v row
  have he : {x : X | ∃ S,currentProtectedList (F:=F) L χ A m budget v row x.1 x.2 S}=
      {x : X | ∃ S : Finset (Fin N),(Sᶜ.card:ℝ)≤budget ∧
        (∀ i∈S,x∈K i) ∧ |∑ i∈S,∑ j∈S.filter (fun j=>i<j),w i j x|≤v ∧
        ∀ i∈S,∑ j∈S.erase i,|w i j x|≤row} := by
    ext x
    simp only [currentProtectedList,Set.mem_setOf_eq,K,w]
    rfl
  rw [he]
  exact H

/-- A coarse event and a conditional bad-probability bound on a
single protected list produce OffGood without measurable selection. -/
theorem current_protected_offgood {F : Pred} {N : ℕ} (L : Restart N) (χ : ℝ→ℝ)
    (hχ : RadialCutoff χ) (A : ℝ) (m : ℕ) (budget v row a : ℝ)
    (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf Λ : ℝ) (hF : F.Setup L.I.a P Bs T pad Cf cf N)
    (hL : L.Ok F Λ) (hP : F.P.Ok) (hpad : scTau N≤pad/2)
    (Gh : Set (Config N)) (hGh : SampleGood a 1 (Measure.pi fun _ : Fin N=>F.hatLaw N L.I.a) Gh)
    (hcond : ∀ Zh∈Gh,∃ S : Finset (Fin N),
      (Measure.pi fun i=>F.offLaw N L.I.a (Zh i))
        {ξ | ¬currentProtectedList (F:=F) L χ A m budget v row Zh ξ S}≤
        ENNReal.ofReal (Real.exp (-a*likelihoodScale N))) :
    F.OffGood N L.I.a a (fun Zh ξ=>∃ S,currentProtectedList (F:=F) L χ A m budget v row Zh ξ S) := by
  let G := {x : Config N×(Fin N→Pos) | ∃ S,currentProtectedList (F:=F) L χ A m budget v row x.1 x.2 S}
  refine ⟨G,current_protected_list_meas L χ hχ A m budget v row P Bs T pad Cf cf Λ hF hL hP hpad,
    fun x hx=>hx,Gh,hGh.1,by simpa only [one_mul] using hGh.2,?_⟩
  intro Zh hZh
  obtain ⟨S,hS⟩ := hcond Zh hZh
  refine (measure_mono ?_).trans hS
  intro ξ hξ h
  exact hξ ⟨S,h⟩
end ChaosF.Proofs
