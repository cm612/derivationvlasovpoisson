module

public import RieszChaos.ProofsB.VarSup.PicardPhysical

/-! # Regularity and decay of the clamped nonlinear solution

Adapted from the InfoData estimates for VariantProfileJets.
-/

@[expose] public section
namespace RieszChaos.ProofsB.VarSupPicard

section
open Set MeasureTheory Filter CoulombCutoff
open scoped ContDiff Topology

set_option maxHeartbeats 720000 in
theorem uncut_profile_jets {α : ℝ} (hα : 2 < α ∧ α < 3) {T R K A : ℝ}
    (hT : 0≤T) (hR : 0≤R) (hK : 0≤K) (hA : 0≤A) (M : ℕ) :
    ∃ D B : ℝ,1≤D ∧ 1≤B ∧
      ∀ (fin : Phase→ℝ),ContDiff ℝ (M+1:ℕ) fin→
      (∀ j≤M+1,∀ z,japaneseBracket z^10*‖iteratedFDeriv ℝ j fin z‖≤A) →
      ∀ (F : ℕ→ℝ→Phase→ℝ) (φn : ℕ→ℝ→ℝ→Phase→Phase) (φ : ℝ→ℝ→Phase→Phase) (f : ℝ→Phase→ℝ),
      F 0=(fun _=>fin) →
      (∀ n,F (n+1)=fun t z=>fin (φn n 0 (clampLE T t) z)) →
      (∀ n,IsTimeDepFlow (CoulombCutoff.vlasovField (rieszField α (F n))) (φn n)) →
      (∀ n t x,‖rieszField α (F n) t x‖≤R) →
      (∀ n t,Differentiable ℝ (rieszField α (F n) t)) →
      (∀ n t x,‖fderiv ℝ (rieszField α (F n) t) x‖≤K) →
      (∀ t z,f t z=fin (φ 0 (clampLE T t) z)) →
      IsTimeDepFlow (CoulombCutoff.vlasovField (rieszField α f)) φ →
      (∀ t x,‖rieszField α f t x‖≤R) →
      TendstoUniformly (fun n (p : ℝ×Phase)=>φn n 0 (clampLE T p.1) p.2)
        (fun p=>φ 0 (clampLE T p.1) p.2) atTop →
      (∀ t,ContDiff ℝ M (φ 0 (clampLE T t))) ∧
      (∀ j : ℕ,1≤j→j≤M→∀ t z,‖iteratedFDeriv ℝ j (φ 0 (clampLE T t)) z‖≤D^j) ∧
      (∀ t,ContDiff ℝ M (f t)) ∧
      (∀ j≤M,Continuous (fun p : ℝ×Phase=>iteratedFDeriv ℝ j (f p.1) p.2)) ∧
      ∀ j≤M,∀ k : ℕ,∀ A' : ℝ,0≤A'→
        (∀ i≤j,∀ z,japaneseBracket z^k*‖iteratedFDeriv ℝ i fin z‖≤A')→
        ∀ t z,japaneseBracket z^k*‖iteratedFDeriv ℝ j (f t) z‖≤B^k*((j.factorial:ℝ)*A'*D^j) := by
  obtain ⟨D,hD,HD⟩ := uncut_physical_rank_limit hα hT hR hK hA (M+1) (by omega)
  obtain ⟨B,hB,HB⟩ := uniform_inverse_bracket hT hR
  refine ⟨D,B,hD,hB,?_⟩
  intro fin hfin hfinB F φn φ f hF0 hFs hφn hE hEd hEK hfix hφ hfE hconv
  let ψ := fun t=>φ 0 (clampLE T t)
  obtain ⟨hψ,hc,hb⟩ := HD fin hfin hfinB F φn ψ hF0 hFs hφn hE hEd hEK hconv
  have heq : M+1-1=M := by omega
  rw [heq] at hψ hc hb
  have hcmp (t : ℝ) (z : Phase) : japaneseBracket z≤B*japaneseBracket (ψ t z) := by
    apply HB (rieszField α f) φ (fun t _ x=>hfE t x) hφ
    unfold clampLE
    exact ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
  have H := uncut_transport_jets M fin (hfin.of_le (by exact_mod_cast (show M≤M+1 by omega)))
    ψ hψ hc D B hD hB hb hcmp
  have hf : f=fun t=>fin ∘ ψ t := funext fun t=>funext fun z=>hfix t z
  exact ⟨hψ,hb,by rw [hf]; exact H⟩

end

open Filter CoulombCutoff

/-- Arbitrary decay and regularity of the initial density. -/
def Rapid (g : Phase → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) g ∧ ∀ j k : ℕ, ∃ A : ℝ, 0 ≤ A ∧ ∀ i ≤ j, ∀ z,
    japaneseBracket z ^ k * ‖iteratedFDeriv ℝ i g z‖ ≤ A

def RapidProfile (f : ℝ → Phase → ℝ) : Prop :=
  (∀ t, ContDiff ℝ (⊤ : ℕ∞) (f t)) ∧ ∀ j k : ℕ, ∃ A : ℝ, 0 ≤ A ∧ ∀ t z,
    japaneseBracket z ^ k * ‖iteratedFDeriv ℝ j (f t) z‖ ≤ A

/-- The lifetime is fixed before the derivative order. Only the constants
in the derivative and decay estimates vary with that order. -/
theorem uncut_profile_smooth {α : ℝ} (hα : 2 < α ∧ α < 3) {T R K : ℝ}
    (hT : 0 ≤ T) (hR : 0 ≤ R) (hK : 0 ≤ K)
    (fin : Phase → ℝ) (hf : Rapid fin)
    (F : ℕ → ℝ → Phase → ℝ) (φn : ℕ → ℝ → ℝ → Phase → Phase)
    (φ : ℝ → ℝ → Phase → Phase) (f : ℝ → Phase → ℝ) :
    F 0=(fun _=>fin) →
    (∀ n,F (n+1)=fun t z=>fin (φn n 0 (clampLE T t) z)) →
    (∀ n,IsTimeDepFlow (CoulombCutoff.vlasovField (rieszField α (F n))) (φn n)) →
    (∀ n t x,‖rieszField α (F n) t x‖≤R) →
    (∀ n t,Differentiable ℝ (rieszField α (F n) t)) →
    (∀ n t x,‖fderiv ℝ (rieszField α (F n) t) x‖≤K) →
    (∀ t z,f t z=fin (φ 0 (clampLE T t) z)) →
    IsTimeDepFlow (CoulombCutoff.vlasovField (rieszField α f)) φ →
    (∀ t x,‖rieszField α f t x‖≤R) →
    TendstoUniformly (fun n (p : ℝ×Phase)=>φn n 0 (clampLE T p.1) p.2)
      (fun p=>φ 0 (clampLE T p.1) p.2) atTop →
    RapidProfile f := by
  intro hF0 hFs hφn hE hEd hEK hfix hφ hfE hconv
  have H (j k : ℕ) : (∀ t, ContDiff ℝ j (f t)) ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ t z,
      japaneseBracket z ^ k * ‖iteratedFDeriv ℝ j (f t) z‖ ≤ C := by
    obtain ⟨A,hA,hb⟩ := hf.2 (j+1) 10
    obtain ⟨D,B,hD,hB,hp⟩ := uncut_profile_jets hα hT hR hK hA j
    obtain ⟨_,_,hr,_,hd⟩ := hp fin (contDiff_infty.mp hf.1 _) hb F φn φ f
      hF0 hFs hφn hE hEd hEK hfix hφ hfE hconv
    obtain ⟨U,hU,hu⟩ := hf.2 j k
    exact ⟨hr,_,by positivity,hd j le_rfl k U hU hu⟩
  exact ⟨fun t => contDiff_infty.mpr (fun j => (H j 0).1 t),fun j k => (H j k).2⟩

end RieszChaos.ProofsB.VarSupPicard
