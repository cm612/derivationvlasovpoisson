module

public import ChaosF.Section7.Proofs.SignedDisjointCover

@[expose] public section
namespace ChaosF.S7
open S6

/-- The unrestricted source slot for the second restoration price
excludes precisely the four endpoints. This is an equality, so there
are no coincident-source terms lurking in the quadruple-pair price. -/
theorem signed_disjoint_price_complement {F : Pred} {N : ℕ} (L : Restart N)
    (χ : ℝ → ℝ) (Zh : Config N) (e d : Fin N × Fin N) (h : SignedEdgeDisjoint e d) :
    let R := (Finset.univ.erase e.1).erase e.2
    let D : Finset (Fin N) := {d.1,d.2}
    let f := fun i k => Hw F L Zh i k*(‖Jhat F L χ Zh i‖+‖Jhat F L χ Zh k‖)
    edgeDprime (F:=F) L χ Zh e-edgeCprime (F:=F) L χ Zh e d =
      scTau N * ∑ k ∈ R \ D, (f e.1 k + f e.2 k) := by
  classical
  let R := (Finset.univ.erase e.1).erase e.2
  let D : Finset (Fin N) := {d.1,d.2}
  let f := fun i k => Hw F L Zh i k*(‖Jhat F L χ Zh i‖+‖Jhat F L χ Zh k‖)
  have hD : D ⊆ R := by
    intro k hk
    have hk' : k=d.1 ∨ k=d.2 := by simpa [D] using hk
    obtain ⟨h₁,h₂,h₃,h₄⟩ := h
    apply Finset.mem_erase.mpr
    rcases hk' with rfl|rfl
    · exact ⟨h₃.symm,Finset.mem_erase.mpr ⟨h₁.symm,Finset.mem_univ _⟩⟩
    · exact ⟨h₄.symm,Finset.mem_erase.mpr ⟨h₂.symm,Finset.mem_univ _⟩⟩
  have he : (Finset.univ.erase e.2).erase e.1 = R := by
    ext k
    simp [R,and_comm]
  have heD : edgeDprime (F:=F) L χ Zh e = scTau N * ∑ k ∈ R, (f e.1 k+f e.2 k) := by
    unfold edgeDprime dprime
    rw [he,Finset.sum_add_distrib,mul_add]
  have heC : edgeCprime (F:=F) L χ Zh e d = scTau N * ∑ k ∈ D, (f e.1 k+f e.2 k) := by
    unfold edgeCprime cpair
    simp [D,f]
  change _ = scTau N * ∑ k ∈ R \ D, (f e.1 k+f e.2 k)
  rw [heD,heC,←mul_sub]
  congr 1
  linarith only [Finset.sum_sdiff hD (f := fun k => f e.1 k+f e.2 k)]

end ChaosF.S7
