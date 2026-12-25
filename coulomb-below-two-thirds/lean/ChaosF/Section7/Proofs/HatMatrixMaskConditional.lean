module
public import ChaosF.Section7.Proofs.HatMatrixMask

@[expose] public section
namespace ChaosF.Proofs
open Set Metric MeasureTheory S6 S7 Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- Disjoint auxiliary tuples give a genuine matching of their fine
endpoints, irrespective of how their other auxiliary labels are used. -/
theorem hat_matrix_tuple_matching {N n d : ℕ} (M : Fin n→Fin (d+2)→Fin N)
    (hM : Function.Injective (Function.uncurry M)) :
    IsMatching (fun e=>(M e 1,M e 0)) := by
  intro a b h
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      have he : (a,(1:Fin (d+2)))=(b,1) := hM h
      exact congrArg Sum.inl (congrArg Prod.fst he)
    | inr b =>
      have he : (a,(1:Fin (d+2)))=(b,0) := hM h
      have H : (1:Fin (d+2))=0 := congrArg Prod.snd he
      have H' := congrArg Fin.val H
      simp at H'
  | inr a =>
    cases b with
    | inl b =>
      have he : (a,(0:Fin (d+2)))=(b,1) := hM h
      have H : (0:Fin (d+2))=1 := congrArg Prod.snd he
      have H' := congrArg Fin.val H
      simp at H'
    | inr b =>
      have he : (a,(0:Fin (d+2)))=(b,0) := hM h
      exact congrArg Sum.inr (congrArg Prod.fst he)

/-- Conditional probability for the measurable mask, varying only
slot 1 of each tuple and retaining all actual physical auxiliary marks. -/
theorem hat_matrix_mask_conditional (Cf : ℝ) (hCf : 0≤Cf) :
    ∃ K : ℝ,0<K ∧ ∀ {F : Pred} {N n d : ℕ} (L : Restart N) (χ : ℝ→ℝ)
      (P : Prof) (hP : P.Ok) (Bs : ℕ→ℝ) (T pad cf : ℝ) (hχ : RadialCutoff χ)
      (hF : F.Setup L.I.a P Bs T pad Cf cf N) {Λ : ℝ} (hL : L.Ok F Λ) (hOut : L.Outer)
      (hτ : 0<scTau N) (hτs : scTau N≤min 1 (pad/2)) (hR : 0<scRf N) (hRτ : scRf N≤scTau N)
      (hsmall : 2*K*scTau N*T0 L≤scRf N)
      (hexp : Real.exp (max 1 Cf*scTau N)≤2)
      (hgeom : 4*scTau N+2*((8748*max 0 (Bs 1)+364)/gz 1 N+6*Cf*scTau N^2)≤1/4)
      (r : ℝ) (hr : 0<r) (hrR : 2*r≤scRf N/2)
      (hd : 2*Cf*scTau N≤scBf N/8)
      (hs : 2*Cf*scTau N+2*(scRf N/scTau N)≤scBf N/2) (hRbf : 16*scRf N≤scBf N)
      (K₀ : ℝ) (hK₀ : K₀≤1) (hsmallRow : (4320*max 0 (Bs 1))*K₀≤1/4)
      (hΓ : 250/gz 2 N≤1)
      (hshift : 2*(1+Real.exp (max 1 Cf))*scTau N*T0 L≤scRf N)
      (hshiftR : (216*max 0 (Bs 1)*(1+Real.exp (max 1 Cf)))*2*(scTau N*T0 L)≤scRf N/2)
      (hshiftV : (216*max 0 (Bs 1)*(1+Real.exp (max 1 Cf)))*2*T0 L≤scBf N/4)
      (D : ℝ) (hD : 0≤D)
      (hprob : ∀ z,IsProbabilityMeasure (F.offLaw N L.I.a z))
      (hdens : ∀ z ξ,ENNReal.ofReal (F.offDens N L.I.a z ξ)≤ENNReal.ofReal D)
      (hunit : ∀ z ξ,1<‖ξ‖→ENNReal.ofReal (F.offDens N L.I.a z ξ)=0)
      (M : Fin n→Fin (d+2)→Fin N) (hM : Function.Injective (Function.uncurry M)) (hn : 1≤n)
      (Zh : Config N) (u : {i : Fin N // ¬∃ e,i=M e 1}→Pos),
      let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N=>Pos) (fun i=>∃ e,i=M e 1)
      (Measure.pi fun i : {i : Fin N // ∃ e,i=M e 1}=>F.offLaw N L.I.a (Zh i))
        {v | ∀ b,hatMatrixTupleEvent F L χ r (fun a=>hatMatrixMask F L K₀ (a 1) (a 0)) (M b) (Zh,e.symm (v,u))}≤
        ENNReal.ofReal ((1024*D*(volume (ball (0:Pos) 1)).toReal*1001)*(r/scRf N)^2)^n := by
  classical
  obtain ⟨K,hK,H⟩ := hat_matrix_family_offsets Cf hCf
  refine ⟨K,hK,?_⟩
  intro F N n d L χ P hP Bs T pad cf hχ hF Λ hL hOut hτ hτs hR hRτ hsmall hexp hgeom r hr hrR
    hd hs hRbf K₀ hK₀ hsmallRow hΓ hshift hshiftR hshiftV D hD hprob hdens hunit M hM hn Zh u e
  let V : Fin n→Fin N×Fin N := fun e=>(M e 1,M e 0)
  let j : Fin n↪Fin N := ⟨fun e=>M e 1,fun a b h=>congrArg Prod.fst (hM (a₁:=(a,1)) (a₂:=(b,1)) h)⟩
  by_cases hg : ∀ b,hatMatrixMask F L K₀ (M b 1) (M b 0) Zh
  swap
  · have he : {v | ∀ b,hatMatrixTupleEvent F L χ r (fun a=>hatMatrixMask F L K₀ (a 1) (a 0))
        (M b) (Zh,e.symm (v,u))}=∅ := by
      ext v
      simp only [mem_setOf_eq,mem_empty_iff_false,iff_false]
      exact fun hv=>hg (fun b=>(hv b).2.1)
    rw [he,measure_empty]
    exact bot_le
  let eligible (b : Fin n) := ∃ η : Fin N→Pos,(∀ k,‖η k‖≤1) ∧ F.mult L.I.a (shift Zh η) (V b).1 (V b).2≠0
  have hrow (b : Fin n) (he : eligible b) :
      (4320*max 0 (Bs 1))*(∑ k∈(Finset.univ.erase (V b).1).erase (V b).2,
        (F.Bw L.I.a Zh (Icc L.I.b L.T') (V b).1 k+F.Bw L.I.a Zh (Icc L.I.b L.T') (V b).2 k))≤1/4 :=
    (mul_le_mul_of_nonneg_left ((hg b).1 he) (by positivity)).trans hsmallRow
  have hQ (b : Fin n) (he : eligible b) :=
    hat_tests_row_jets L χ P hP Bs T pad Cf cf hF hL hOut hτ hexp hΓ hshift Zh V b
      (((hg b).1 he).trans hK₀) hshiftR hshiftV (hg b).2.1 he
  have hpre : (fun i=>i∈Set.range j)=(fun i=>∃ e,i=M e 1) := by
    funext i
    apply propext
    change (∃ e,M e 1=i) ↔ ∃ e,i=M e 1
    simp only [eq_comm]
  have H' := H L χ P hP Bs T pad cf hχ hF hL hOut hτ hτs hR hRτ hsmall hexp hgeom
    Zh V (hat_matrix_tuple_matching M hM) j (fun _=>rfl) r hr hrR hd hs hRbf
    (fun b=>(hg b).2.1) eligible (fun b η hη hm=>⟨η,hη,hm⟩) hrow hQ D hD hprob hdens hunit
  have transfer (p : Fin N→Prop) [dec : DecidablePred p] (hp : p=(fun i=>i∈Set.range j)) :
      ∀ u' : {i : Fin N // ¬p i}→Pos,
        let e' := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N=>Pos) p
        (Measure.pi fun i : {i : Fin N // p i}=>F.offLaw N L.I.a (Zh i))
          {x | (∀ b,hatMatrixFine F L χ Zh (e'.symm (x,u')) r (V b).1 (V b).2) ∧
            ∀ i,‖e'.symm (x,u') i‖≤1}≤
        ENNReal.ofReal ((1024*D*(volume (ball (0:Pos) 1)).toReal*1001)*(r/scRf N)^2)^n := by
    subst p
    have heq : dec = (fun a => Fintype.decidableMemRangeFintype (⇑j) a) := Subsingleton.elim _ _
    subst dec
    have hfin : @Subtype.fintype (Fin N) (fun i=>i∈Set.range j)
        (fun a=>Fintype.decidableMemRangeFintype (⇑j) a) (Fin.fintype N) =
        @Set.fintypeRange (Fin N) (Fin n) _ (⇑j) _ := Subsingleton.elim _ _
    rw [hfin]
    exact H'
  refine (measure_mono ?_).trans (transfer _ hpre.symm u)
  intro v hv
  refine ⟨fun b=>(hv b).2.2.2,?_⟩
  intro i
  exact (hv ⟨0,by omega⟩).2.2.1 i

end ChaosF.Proofs
