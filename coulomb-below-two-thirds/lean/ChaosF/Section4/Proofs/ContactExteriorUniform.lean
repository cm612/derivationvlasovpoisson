module
public import ChaosF.Section2.Proofs.ImpFinal
public import ChaosF.Section4.Proofs.MissPath
public import ChaosF.Section4.Proofs.FdiffInnerGrid

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
set_option backward.isDefEq.respectTransparency false

/-- The exterior kernel does not retain any dependence on the core
profile once the core lies below d/4. -/
theorem contact_exterior_cutoff_independent (χ ζ ζ' : ℝ→ℝ) (hχ : RadialCutoff χ) (hζ : Cutoff ζ) (hζ' : Cutoff ζ')
    (ε d : ℝ) (he : 0<ε) (hd : 0<d) (hed : ε≤d/16) :
    outForce χ ζ ε d=outForce χ ζ' ε d := by
  funext x
  by_cases hx : ‖x‖≤d/4
  · rw [xt_out_zero hχ hd hx,xt_out_zero hχ hd hx]
  · have hx' : ε≤‖x‖ := by linarith [lt_of_not_ge hx]
    rw [xt_out_factor,xt_out_factor,xt_coreForce_far hζ he hx',xt_coreForce_far hζ' he hx']

/-- Uniform exterior impulse test on the inner scale, without fixing ζ
before the constants. Use any single admissible cutoff and identify
its exterior kernel with that of the environment. -/
theorem contact_exterior_fixed (χ : ℝ→ℝ) (hχ : RadialCutoff χ) (T pad Cf cf a : ℝ) (ha : 0<a) :
    ∃ C : ℝ,0<C ∧ ∃ m N₀ : ℕ,∀ E : Env,E.Good pad Cf cf → E.T=T →∀ N≥N₀,2≤N →
       ∀ I : Step N,I.Inner → I.InTime T →∀ back,
         ∃ G : Set (Config N),SampleGood a 1 (productLaw E.f (I.from' back) N) G ∧ ∀ Z∈G,
           ExteriorImpulseBounds (C*logScale N^m) I.h I.d (I.from' back) (I.to' back)
             (fun u i=>outRow (outForce χ E.ζ (E.ε N) I.d) E.f u (fun j=>I.path E back u (Z j)) Finset.univ i) := by
  by_cases h : ∃ ζ : ℝ→ℝ,Cutoff ζ
  swap
  · exact ⟨1,one_pos,0,0,fun E hE =>(h ⟨E.ζ,hE.cut⟩).elim⟩
  obtain ⟨ζ,hζ⟩ := h
  obtain ⟨C,hC,m,n₁,hEib⟩ := exterior_impulse_proof χ ζ hχ hζ (370559*eta) (260880*eta)
    exteriorExponents_inner T pad Cf cf a ha
  obtain ⟨n₂,hcore⟩ := miss_core_small
  refine ⟨C,hC,m,max n₁ n₂,?_⟩
  intro E hE hET N hN hN2 I hI ht back
  have ht' : I.InTime E.T := hET.symm ▸ ht
  obtain ⟨hh,_,hd,_,_⟩ := miss_step_scales I hN2 (Or.inl hI)
  have he : 0<E.ε N := by unfold Env.ε coreRadius; positivity
  have hed : E.ε N≤I.d/16 := hcore N (by omega) hN2 E.β hE.beta I (Or.inl hI)
  have hfrom : I.from' back∈Icc 0 T := ⟨ht.start.trans (miss_from_mem ht back).1,(miss_from_mem ht back).2.trans ht.stop⟩
  have hto : I.to' back∈Icc 0 T := by cases back <;> simp [Step.to',ht.start,ht.stop,ht.order] <;> linarith [ht.start,ht.stop,ht.order]
  have htime : |I.to' back-I.from' back|≤I.h := by cases back <;> simp [Step.from',Step.to',abs_of_nonneg (sub_nonneg.mpr ht.order),abs_of_nonpos (sub_nonpos.mpr ht.order)] <;> linarith [ht.length]
  have hdEq : (N:ℝ)^(-(370559*eta))=I.d := by rw [hI.2]; unfold scd powScale; congr 1; norm_num
  have hhEq : (N:ℝ)^(-(260880*eta))=I.h := by rw [hI.1]; unfold scH powScale; congr 1; norm_num
  obtain ⟨G,hG,hAll⟩ := hEib E.β hE.beta E.f (hET ▸ hE.data) E.φ (hET ▸ hE.flow) N (by omega) hN2 (I.from' back) hfrom (I.to' back) hto (hhEq.symm ▸ htime) Finset.univ
  refine ⟨G,hG,fun Z hZ=>?_⟩
  have hB := (hAll Z hZ).1
  rw [hdEq,hhEq] at hB
  have hEq := contact_exterior_cutoff_independent χ ζ E.ζ hχ hζ hE.cut (E.ε N) I.d he hd hed
  change ExteriorImpulseBounds (C*logScale N^m) I.h I.d (I.from' back) (I.to' back)
    (fun u i=>outRow (outForce χ ζ (E.ε N) I.d) E.f u (fun j=>E.φ u (I.from' back) (Z j)) Finset.univ i) at hB
  rwa [hEq] at hB
end ChaosF.Proofs
