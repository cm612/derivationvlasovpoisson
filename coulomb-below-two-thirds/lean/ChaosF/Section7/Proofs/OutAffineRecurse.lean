module

public import ChaosF.Section7.Proofs.OutAffineSystem
public import ChaosF.Section7.Proofs.OutAffineSplit
public import ChaosF.Section7.Proofs.OutAffineSub
public import ChaosF.Section7.Proofs.OutAffineExternal

@[expose] public section

namespace ChaosF.Proofs
open Set

/-- On a separated interval, the side containing the chosen label is a smaller system. -/
theorem out_affine_recurse {n m : ℕ} {CK C₀ C c q d h M a b : ℝ} {K : Pos → Pos}
    {X V F : ℝ → Fin n → Pos} (hs : out_affine_System CK C₀ K q d h M a b X V F)
    (hCK : 0 < CK) (hsmall : ((n : ℝ) ^ 2 * CK) * (q * h ^ 2) ≤ d ^ 3)
    (hc : q * h ^ 2 ≤ c * d ^ 3) (ih : ∀ k < n, out_affine_Solve k m CK (C₀ + 1) C c)
    {l r : ℝ} (ha : a ≤ l) (hl : l ≤ r) (hb : r ≤ b) (hsep : out_affine_Sep X d l r)
    (i : Fin n) :
    out_affine_Cover (fun t => X t i) (fun t => V t i) l r (C * d) (C * Real.log M ^ m) := by
  classical
  have hsub : Icc l r ⊆ Icc a b := Icc_subset_Icc ha hb
  have hside (A : Finset (Fin n)) (hiA : i ∈ A) (hA : Aᶜ.Nonempty)
      (hsepA : ∀ t ∈ Icc l r, ∀ j ∈ A, ∀ k ∉ A, d ≤ ‖X t j - X t k‖) :
      out_affine_Cover (fun t => X t i) (fun t => V t i) l r (C * d) (C * Real.log M ^ m) := by
    have hcard : A.card < n := by
      have h := Finset.card_add_card_compl A
      rw [Fintype.card_fin] at h
      have hpos := Finset.card_pos.mpr hA
      omega
    let e : Fin A.card ≃ ↥A := A.equivFin.symm
    let x := fun t j => X t (e j).val
    let v := fun t j => V t (e j).val
    let f := fun t j => F t (e j).val + q • ∑ k ∈ Aᶜ, K (X t (e j).val - X t k)
    obtain ⟨hderiv, hcont⟩ := out_affine_sub q K hs.cont X V F hs.deriv hs.ext A e hsub
    have hcost := out_affine_external hs.hq hs.hd hs.hh hCK ha hl hb hs.len hsmall K
      hs.force X F hs.ext hs.cost A e hsepA hcont
    have hsys : out_affine_System CK (C₀ + 1) K q d h M l r x v f :=
      ⟨hs.cont, hs.radial, hs.force, hs.hq, hs.hd, hs.hh, hl, by linarith [hs.len], hs.hM,
        hderiv, hcont, hcost, fun u hu j k => hs.diam u (hsub hu) (e j).val (e k).val⟩
    have hcover := ih A.card hcard K q d h M l r x v f hsys hc (e.symm ⟨i, hiA⟩)
    simpa only [x, v, e.apply_symm_apply] using hcover
  obtain ⟨A, hA, hcA, hsepA⟩ := hsep
  by_cases hiA : i ∈ A
  · exact hside A hiA hcA hsepA
  · refine hside Aᶜ (Finset.mem_compl.mpr hiA) (by simpa only [compl_compl] using hA) ?_
    intro t ht j hj k hk
    rw [norm_sub_rev]
    exact hsepA t ht k (Finset.notMem_compl.mp hk) j (Finset.mem_compl.mp hj)

end ChaosF.Proofs
