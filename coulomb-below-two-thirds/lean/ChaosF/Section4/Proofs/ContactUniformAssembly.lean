module
public import ChaosF.Section4.Proofs.ContactFixedSet
public import ChaosF.Section3.WorkUnif

@[expose] public section
namespace ChaosF.Proofs
open Classical

/-- The uniform signed estimate of Section 3 supplies the local
contact scalar proof input without changing the frozen constants. -/
theorem contact_uniform_of_signed (h : Work.SignedUnif) (Cf C₀ : ℝ) (hC₀ : 0<C₀) :
    ContactUniformScalar Cf C₀ := by
  obtain ⟨C,hC,n₀,h'⟩ := h Cf (1/100000) C₀ eta (by norm_num [sigmaStar,eta]) hC₀ (by norm_num [sigmaStar,eta]) 3
  refine ⟨C,hC,n₀,?_⟩
  intro N hN hN2 ζ hζ hc P U γ tf hdata
  exact h' ζ hζ hc N hN hN2 P U (fun _=>0) γ tf hdata

theorem contacts_with_fixed_set_proof (T pad Cf cf a : ℝ) (ha : 0<a) (r : RunConst) (hr : r.Pos)
    (h : Work.SignedUnif) :
    ∃ C : ℝ,0<C ∧ ∃ m mt N₀ : ℕ,∀ E : Env,E.Good pad Cf cf → E.T=T →∀ N : ℕ,N₀≤N → 2≤N →
      Tested (N:=N) E a mt fun Z te=>∀ R : Run N,R.Valid E Z te pad Cf cf r → 
        ∀ j<nSteps (innerLen T N) te,let I := R.inner E Z te j
        ((Finset.univ.filter fun i=>i∉I.J ∧ ∃ i'∈I.J,(I.graph Z).Adj i i').card:ℝ)≤
          C*logScale N^m*pPlus (scH N) N :=
  contacts_with_fixed_set_of_uniform T pad Cf cf a ha r hr (contact_uniform_of_signed h Cf (2*r.C) (by linarith [hr.2.2.1]))

end ChaosF.Proofs
