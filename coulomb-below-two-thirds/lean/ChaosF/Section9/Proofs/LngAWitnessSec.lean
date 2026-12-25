module

public import ChaosF.Section9.Proofs.LngAExtract
public import ChaosF.Section9.Proofs.LngAGroupBox
public import ChaosF.Section9.Proofs.LngASecondaryMass

/-! # Secondary encounter witnesses with an ordinary first label -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block)
open S9 Set

private lemma lngA_witness_prepend {N w : ℕ} (D : Block N) (i j : Fin N)
    (hcl : Closed D D.O) (hi : i ∉ D.O) (hj : j ∉ D.O) (hij : i ∉ grp D j)
    (f : Fin w ↪ Fin N) (hf : ∀ l, f l ∈ grp D j) :
    ∃ e : Fin (w + 1) ↪ Fin N, e 0 = i ∧ (∀ l, e l.succ = f l) ∧ ∀ l, e l ∉ D.O := by
  have hnr : i ∉ Set.range f := by
    rintro ⟨l, hl⟩
    exact hij (hl ▸ hf l)
  let e : Fin (w + 1) ↪ Fin N := ⟨Fin.cons i f, Fin.cons_injective_of_injective hnr f.injective⟩
  refine ⟨e, rfl, fun l => by simp [e], fun l => Fin.cases hi (fun k hk => ?_) l⟩
  exact hj (hcl (f k) hk (lngA_mem_grp_symm D (hf k)))

lemma lngA_witness_sec {N m : ℕ} (D : Block N) (hcl : Closed D D.O)
    (hs : ∀ j, j ∉ D.O → (grp D j).card ≤ m) (i j : Fin N) (hi : i ∉ D.O)
    (hj : j ∉ D.O) (ho : ¬ Sec D i) (hsec : Sec D j) :
    (∃ e : Fin 3 ↪ Fin N, e 0 = i ∧ e 1 = j ∧ (∀ l, e l ∉ D.O) ∧
      e 2 ∈ grp D j ∧ (D.γ 0 (e 1),D.γ 0 (e 2)) ∈ lngA_M D.φ N D.t₀) ∨
    (∃ e : Fin 4 ↪ Fin N, e 0 = i ∧ e 1 = j ∧ (∀ l, e l ∉ D.O) ∧
      e 2 ∈ grp D j ∧ e 3 ∈ grp D j ∧
      (D.γ 0 (e 1),D.γ 0 (e 2)) ∈ lngA_B m N ∧
      (D.γ 0 (e 2),D.γ 0 (e 3)) ∈ lngA_M D.φ N D.t₀) := by
  have hij : i ∉ grp D j := by
    intro h
    apply ho
    unfold Sec
    rw [lngA_grp_eq D h]
    exact hsec
  rcases lngA_sec_embed D j hsec with ⟨f, hfj, hgrp, hmeet⟩ | ⟨f, hfj, hgrp, hmeet⟩
  · obtain ⟨e, he₀, hes, heout⟩ := lngA_witness_prepend D i j hcl hi hj hij f hgrp
    have he₁ : e 1 = j := (hes 0).trans hfj
    have he₂ : e 2 = f 1 := hes 1
    refine Or.inl ⟨e, he₀, he₁, heout, he₂ ▸ hgrp 1, ?_⟩
    rw [he₂, show e 1 = f 0 from hes 0]
    exact hmeet
  · obtain ⟨e, he₀, hes, heout⟩ := lngA_witness_prepend D i j hcl hi hj hij f hgrp
    have he₁ : e 1 = j := (hes 0).trans hfj
    have he₂ : e 2 = f 1 := hes 1
    have he₃ : e 3 = f 2 := hes 2
    refine Or.inr ⟨e, he₀, he₁, heout, he₂ ▸ hgrp 1, he₃ ▸ hgrp 2, ?_, ?_⟩
    · rw [he₁, he₂]
      exact lngA_group_box D j (f 1) (hs j hj) (hgrp 1)
    · rw [he₂, he₃]
      exact hmeet

end ChaosF.Proofs
