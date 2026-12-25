module

public import ChaosF.Section7.Proofs.OutAffineCover

/-! # Affine tube covers for groups of labels -/

@[expose] public section

namespace ChaosF.Proofs

open Set S7

private lemma out_group_sum {N n : ℕ} (S : Finset (Fin N)) (e : Fin n ≃ ↥S)
    {B : Type} [AddCommMonoid B] (g : Fin N → B) :
    (∑ j : Fin n, g (e j).val) = ∑ j ∈ S, g j :=
  (e.sum_comp (fun j : ↥S => g j.val)).trans (Finset.sum_attach S g)

private lemma out_group_sum_erase {N n : ℕ} (S : Finset (Fin N)) (e : Fin n ≃ ↥S)
    {B : Type} [AddCancelCommMonoid B] (g : Fin N → B) (i : Fin n) :
    (∑ j ∈ Finset.univ.erase i, g (e j).val) = ∑ j ∈ S.erase (e i).val, g j := by
  apply add_right_cancel (b := g (e i).val)
  rw [Finset.sum_erase_add _ _ (Finset.mem_univ i),
    Finset.sum_erase_add _ _ (e i).property, out_group_sum S e g]

/-- The affine cover applies to a group with a fixed cardinality inside any
ambient finite configuration. -/
theorem out_group_affine_cover (n : ℕ) :
    ∃ m : ℕ, ∀ CK C₀ : ℝ, 0 < CK → 0 < C₀ →
      ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (K : Pos → Pos), Continuous K →
        (∃ g : ℝ → ℝ, (∀ r, 0 ≤ g r) ∧ ∀ x, K x = g ‖x‖ • x) →
        (∀ x, x ≠ 0 → ‖K x‖ ≤ CK / ‖x‖ ^ 2) →
        ∀ (q d h M a b : ℝ), 0 < q → 0 < d → 0 < h →
          a ≤ b → b - a ≤ h → q * h ^ 2 ≤ c * d ^ 3 → 3 ≤ M →
          ∀ {N : ℕ} (S : Finset (Fin N)), S.card = n →
          ∀ (X V F : ℝ → Fin N → Pos),
            (∀ i ∈ S, ∀ u ∈ Icc a b,
              HasDerivWithinAt (fun u => X u i) (V u i) (Icc a b) u ∧
              HasDerivWithinAt (fun u => V u i)
                (q • ∑ j ∈ S.erase i, K (X u i - X u j) + F u i) (Icc a b) u) →
            (∀ i ∈ S, ContinuousOn (fun u => F u i) (Icc a b)) →
            (∫ u in a..b, ∑ i ∈ S, ‖F u i‖) ≤ C₀ * d / h →
            (∀ u ∈ Icc a b, ∀ i ∈ S, ∀ j ∈ S, ‖X u i - X u j‖ ≤ M * d) →
            ∃ 𝒮 : Fin N → Finset Seg, ∀ i ∈ S,
              ((𝒮 i).card : ℝ) ≤ C * Real.log M ^ m ∧
              (∀ u ∈ Icc a b, ∃ σ ∈ 𝒮 i, σ.Near (C * d) u (X u i)) ∧
              ∀ σ ∈ 𝒮 i, σ.lo ∈ Icc a b ∧ σ.hi ∈ Icc a b ∧
                ∃ u ∈ Icc a b, ‖σ.v‖ ≤ ‖V u i‖ + C * d / h := by
  classical
  obtain ⟨m, hcover⟩ := out_affine_cover n
  refine ⟨m, fun CK C₀ hCK hC₀ => ?_⟩
  obtain ⟨C, c, hC, hc, hcover⟩ := hcover CK C₀ hCK hC₀
  refine ⟨C, c, hC, hc, ?_⟩
  intro K hK hrad hforce q d h M a b hq hd hh hab hlen hsmall hM N S hS X V F hdv hF hcost hdiam
  let e : Fin n ≃ ↥S :=
    (Fintype.equivFinOfCardEq (show Fintype.card ↥S = n by simpa using hS)).symm
  obtain ⟨𝒯, h𝒯⟩ := hcover K hK hrad hforce q d h M a b hq hd hh hab hlen hsmall hM
    (fun t i => X t (e i).val) (fun t i => V t (e i).val) (fun t i => F t (e i).val)
    (by
      intro i u hu
      simpa only [out_group_sum_erase S e (fun j => K (X u (e i).val - X u j)) i]
        using hdv (e i).val (e i).property u hu)
    (fun i => hF (e i).val (e i).property)
    (by
      change (∫ u in a..b, ∑ j : Fin n, ‖F u (e j).val‖) ≤ C₀ * d / h
      have hsum : (fun u => ∑ j : Fin n, ‖F u (e j).val‖) =
          fun u => ∑ j ∈ S, ‖F u j‖ :=
        funext fun u => out_group_sum S e (fun j => ‖F u j‖)
      rwa [hsum])
    (fun u hu i j => hdiam u hu _ (e i).property _ (e j).property)
  refine ⟨fun i => if hi : i ∈ S then 𝒯 (e.symm ⟨i, hi⟩) else ∅, ?_⟩
  intro i hi
  simpa only [dif_pos hi, Equiv.apply_symm_apply] using h𝒯 (e.symm ⟨i, hi⟩)

end ChaosF.Proofs
