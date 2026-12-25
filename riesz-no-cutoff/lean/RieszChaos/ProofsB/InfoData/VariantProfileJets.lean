module
public import RieszChaos.ProofsB.InfoData.VariantPhysicalRankLimit
public import RieszChaos.ProofsB.InfoData.VariantTransportJets
public import RieszChaos.ProofsB.InfoData.VariantClassicalFromFlow

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory Filter CoulombCutoff
open scoped ContDiff Topology

set_option maxHeartbeats 2000000 in
/-- Actual physical phase regularity with uniform weighted transport constants,
valid for every kernel in the closed variant range. No parameter differentiation
is spent on the physical derivative ladder. -/
theorem w1_variant_profile_jets {T R K A : ℝ}
    (hT : 0≤T) (hR : 0≤R) (hK : 0≤K) (hA : 0≤A) (M : ℕ) :
    ∃ D B : ℝ,1≤D ∧ 1≤B ∧ ∀ α ρ : ℝ,∀ χ : ℝ→ℝ,VariantTailCutoff χ→(1<α ∧ α≤2)→0≤ρ→
      ∀ (fin : Phase→ℝ),ContDiff ℝ (M+1:ℕ) fin→
      (∀ j≤M+1,∀ z,japaneseBracket z^10*‖iteratedFDeriv ℝ j fin z‖≤A) →
      ∀ (F : ℕ→ℝ→Phase→ℝ) (φn : ℕ→ℝ→ℝ→Phase→Phase) (φ : ℝ→ℝ→Phase→Phase) (f : ℝ→Phase→ℝ),
      F 0=(fun _=>fin) →
      (∀ n,F (n+1)=fun t z=>fin (φn n 0 (clampLE T t) z)) →
      (∀ n,IsTimeDepFlow (vlasovField (variantRieszField α ρ χ (F n))) (φn n)) →
      (∀ n t x,‖variantRieszField α ρ χ (F n) t x‖≤R) →
      (∀ n t,Differentiable ℝ (variantRieszField α ρ χ (F n) t)) →
      (∀ n t x,‖fderiv ℝ (variantRieszField α ρ χ (F n) t) x‖≤K) →
      (∀ t z,f t z=fin (φ 0 (clampLE T t) z)) →
      IsTimeDepFlow (vlasovField (variantRieszField α ρ χ f)) φ →
      (∀ t x,‖variantRieszField α ρ χ f t x‖≤R) →
      TendstoUniformly (fun n (p : ℝ×Phase)=>φn n 0 (clampLE T p.1) p.2)
        (fun p=>φ 0 (clampLE T p.1) p.2) atTop →
      (∀ t,ContDiff ℝ M (φ 0 (clampLE T t))) ∧
      (∀ j : ℕ,1≤j→j≤M→∀ t z,‖iteratedFDeriv ℝ j (φ 0 (clampLE T t)) z‖≤D^j) ∧
      (∀ t,ContDiff ℝ M (f t)) ∧
      (∀ j≤M,Continuous (fun p : ℝ×Phase=>iteratedFDeriv ℝ j (f p.1) p.2)) ∧
      ∀ j≤M,∀ k : ℕ,∀ A' : ℝ,0≤A'→
        (∀ i≤j,∀ z,japaneseBracket z^k*‖iteratedFDeriv ℝ i fin z‖≤A')→
        ∀ t z,japaneseBracket z^k*‖iteratedFDeriv ℝ j (f t) z‖≤B^k*((j.factorial:ℝ)*A'*D^j) := by
  obtain ⟨D,hD,HD⟩ := w1_variant_physical_rank_limit hT hR hK hA (M+1) (by omega)
  obtain ⟨B,hB,HB⟩ := w1_uniform_inverse_bracket hT hR
  refine ⟨D,B,hD,hB,?_⟩
  intro α ρ χ hχ hα hρ fin hfin hfinB F φn φ f hF0 hFs hφn hE hEd hEK hfix hφ hfE hconv
  let ψ := fun t=>φ 0 (clampLE T t)
  obtain ⟨hψ,hc,hb⟩ := HD α ρ χ hχ hα hρ fin hfin hfinB F φn ψ hF0 hFs hφn hE hEd hEK hconv
  have heq : M+1-1=M := by omega
  rw [heq] at hψ hc hb
  have hcmp (t : ℝ) (z : Phase) : japaneseBracket z≤B*japaneseBracket (ψ t z) := by
    apply HB (variantRieszField α ρ χ f) φ (fun t _ x=>hfE t x) hφ
    unfold clampLE
    exact ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
  have H := w1_variant_transport_jets M fin (hfin.of_le (by exact_mod_cast (show M≤M+1 by omega)))
    ψ hψ hc D B hD hB hb hcmp
  have hf : f=fun t=>fin ∘ ψ t := funext fun t=>funext fun z=>hfix t z
  exact ⟨hψ,hb,by rw [hf]; exact H⟩

end RieszChaos.ProofsB
