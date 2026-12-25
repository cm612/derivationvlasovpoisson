module
public import ChaosF.Section4.Proofs.ContactBlockTubeAssembly

@[expose] public section
namespace ChaosF.Proofs
open Set Classical S4
set_option backward.isDefEq.respectTransparency false

theorem contact_tubes_shift {n : ℕ} (t : Fin n→ℝ) (y : Fin n→Pos) (a r M V₀ V₁ c : ℝ)
    (h : ContactTubes t y a r M V₀ V₁) :
    ContactTubes (fun j=>t j-c) y a r M V₀ V₁ := by
  intro u x v hv₀ hv₁
  have he : (Finset.univ.filter (fun j=>t j-c∈Icc u (u+a) ∧ ‖x+(t j-c-u)•v-y j‖≤r))=
    Finset.univ.filter (fun j=>t j∈Icc (u+c) (u+c+a) ∧ ‖x+(t j-(u+c))•v-y j‖≤r) := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,mem_Icc]
    rw [show t j-c-u=t j-(u+c) by ring]
    constructor
    · rintro ⟨⟨h₁,h₂⟩,h₃⟩
      exact ⟨⟨by linarith,by linarith⟩,h₃⟩
    · rintro ⟨⟨h₁,h₂⟩,h₃⟩
      exact ⟨⟨by linarith,by linarith⟩,h₃⟩
  change ((Finset.univ.filter (fun j=>t j-c∈Icc u (u+a) ∧ ‖x+(t j-c-u)•v-y j‖≤r)).card:ℝ)≤M
  rw [he]
  exact h (u+c) x v hv₀ hv₁

end ChaosF.Proofs
