module

public import ChaosF.Section7.Proofs.OutGroupSystem
public import ChaosF.Section7.Proofs.OutGroupImpulse

/-! # Group tubes from the block impulse bounds -/

@[expose] public section

namespace ChaosF.Proofs

open Set S3 S7

private lemma out_group_block_shift {N : ℕ} (E : Env) (Z : ℝ → Config N)
    (D : Block N) (hζ : D.ζ = E.ζ) (hβ : D.β = E.β)
    (hγ : ∀ u, D.γ u = Z (D.t₀ + u)) (a b : ℝ) (j : Fin N) :
    (∫ u in a - D.t₀..b - D.t₀, ∑ i ∈ D.grp j, ∑ k ∈ (D.grp j)ᶜ, D.F u i k) =
      ∫ u in a..b, ∑ i ∈ D.grp j, ∑ k ∈ (D.grp j)ᶜ, Sparse.pairF E.ζ (E.ε N) (Z u) i k := by
  simp only [Block.F, Block.ε, Env.ε, hζ, hβ, hγ]
  rw [intervalIntegral.integral_comp_add_left
      (fun u => ∑ i ∈ D.grp j, ∑ k ∈ (D.grp j)ᶜ, Sparse.pairF E.ζ (coreRadius E.β N) (Z u) i k) D.t₀,
    show D.t₀ + (a - D.t₀) = a by ring,
    show D.t₀ + (b - D.t₀) = b by ring]

/-- Cover the selected physical paths using the regular block estimates for
the total impulse across their group boundaries. -/
theorem out_group_block (n : ℕ) :
    ∃ m : ℕ, ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ {N : ℕ}, 2 ≤ N → ∀ (E : Env) (Z : ℝ → Config N), Cutoff E.ζ → E.Solution Z →
        ∀ (D : Block N) (H : Entries N), D.ζ = E.ζ → D.β = E.β →
          (∀ u, D.γ u = Z (D.t₀ + u)) →
        ∀ {T pad : ℝ} {f : ℝ → Phase → ℝ}, D.Physical T pad f → H.IsHistory D →
        ∀ {Creg creg Λ Λ₀ : ℝ} {mreg : ℕ}, H.RegularBounds D f Creg creg mreg →
          D.ForceTests f Λ Λ₀ → 0 ≤ Creg → 0 ≤ Λ₀ →
        ∀ (d h M a b : ℝ), 0 < d → 0 < h → a ≤ b → b - a ≤ h →
          charge N * h ^ 2 ≤ c * d ^ 3 → 3 ≤ M → 0 ≤ a - D.t₀ → b - D.t₀ ≤ D.tf →
        ∀ (J : Finset (Fin N)),
          (∀ j ∈ J, D.grp j ⊆ (H.before D H.len)ᶜ ∧ (D.grp j).card ≤ n ∧ j ∈ D.grp j) →
          (∀ j ∈ J, ∀ u ∈ Icc a b, ∀ i ∈ D.grp j, ∀ l ∈ D.grp j,
            ‖(Z u i).1 - (Z u l).1‖ ≤ M * d) →
          ∀ V₀ : ℝ, 0 ≤ V₀ →
            (∀ j ∈ J, ∀ i ∈ D.grp j, ∀ u ∈ Icc a b, ‖(Z u i).2‖ ≤ V₀) →
          ∃ 𝒮 : Finset Seg, (∑ σ ∈ 𝒮, (1 + ‖σ.v‖)) ≤
            ((J.card : ℝ) + h *
              ((n : ℝ) * (H.extU D H.len D.tf + H.displacedImpulse D D.tf) +
                (J.card : ℝ) * (n : ℝ) * (Λ₀ * (h + (N : ℝ) ^ (-10 : ℝ)) +
                  Creg * logScale N ^ mreg * (charge N / D.ε) *
                    (1 / sc eUm N + h / sc ehs N))) / d) *
              (C * Real.log M ^ m * (1 + C * d / h) * ((n : ℝ) * (1 + V₀))) ∧
            ∀ j ∈ J, ∀ u ∈ Icc a b, ∃ σ ∈ 𝒮, σ.Near (C * d) u (Z u j).1 := by
  obtain ⟨m, C, c, hC, hc, hsystem⟩ := out_group_system n
  refine ⟨m, C, c, hC, hc, ?_⟩
  intro N hN E Z hcut hZ D H hζ hβ hγ T pad f hD hH Creg creg Λ Λ₀ mreg hreg hf hCreg hΛ₀
    d h M a b hd hh hab hlen hsmall hM ha hb J hJ hdiam V₀ hV₀ hV
  obtain ⟨𝒮, hbudget, hcov⟩ := hsystem hN E Z hcut hZ d h M a b hd hh hab hlen hsmall hM
    J D.grp (fun j hj => (hJ j hj).2) hdiam V₀ hV₀ hV
  have hI := out_group_impulse D H hD hH hN hreg hf hCreg hΛ₀
    ha (sub_le_sub_right hab _) hb (by linarith : b - D.t₀ - (a - D.t₀) ≤ h)
    J n (fun j hj => ⟨(hJ j hj).1, (hJ j hj).2.1⟩)
  simp only [out_group_block_shift E Z D hζ hβ hγ a b] at hI
  have hlog : 0 ≤ Real.log M := Real.log_nonneg (by linarith)
  refine ⟨𝒮, hbudget.trans ?_, hcov⟩
  exact mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hI hh.le) hd.le))
    (by positivity)

end ChaosF.Proofs
