module

public import ChaosF.Section7.Proofs.OutAffineStep
public import ChaosF.Section7.Proofs.OutAffineConstants

/-! # Affine covers by induction on the number of particles (L6210–6245) -/

@[expose] public section

namespace ChaosF.Proofs

open Set S7

lemma out_affine_induction (n : ℕ) (CK C₀ : ℝ) (hK : 0 < CK) (h₀ : 0 < C₀) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ k ≤ n, out_affine_Solve k n CK C₀ C c := by
  induction n generalizing C₀ with
  | zero =>
    refine ⟨1, 1, one_pos, one_pos, ?_⟩
    intro k hk K q d h M a b X V F hs hq i
    exact False.elim ((not_lt.mpr hk) (Nat.zero_lt_of_lt i.isLt))
  | succ n ih =>
    obtain ⟨C, c, hC, hc, hprev⟩ := ih (C₀+1) (by linarith)
    obtain ⟨C', c', hC', hc', hstep⟩ := out_affine_constants (n+1) hK h₀ hC hc
    refine ⟨C', c', hC', hc', ?_⟩
    intro k hk
    obtain ⟨h1, h2, h3, h4, h5⟩ := hstep k hk
    exact out_affine_step hK h₀ hC h1 h2 h3 h4 h5 (fun l hl => hprev l (by omega))

theorem out_affine_cover (n : ℕ) : ∃ m : ℕ, ∀ CK C₀ : ℝ, 0 < CK → 0 < C₀ → ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (K : Pos → Pos), Continuous K → (∃ g : ℝ → ℝ, (∀ r, 0 ≤ g r) ∧ ∀ x, K x = g ‖x‖ • x) → (∀ x, x ≠ 0 → ‖K x‖ ≤ CK / ‖x‖ ^ 2) →
    ∀ (q d h M a b : ℝ), 0 < q → 0 < d → 0 < h → a ≤ b → b - a ≤ h → q * h ^ 2 ≤ c * d ^ 3 → 3 ≤ M → ∀ (X V F : ℝ → Fin n → Pos),
      (∀ i, ∀ u ∈ Icc a b, HasDerivWithinAt (fun u => X u i) (V u i) (Icc a b) u ∧ HasDerivWithinAt (fun u => V u i) (q • ∑ j ∈ Finset.univ.erase i, K (X u i - X u j) + F u i) (Icc a b) u) →
      (∀ i, ContinuousOn (fun u => F u i) (Icc a b)) → (∫ u in a..b, ∑ i, ‖F u i‖) ≤ C₀ * d / h → (∀ u ∈ Icc a b, ∀ i j, ‖X u i - X u j‖ ≤ M * d) →
        ∃ 𝒮 : Fin n → Finset Seg, (∀ i, ((𝒮 i).card : ℝ) ≤ C * Real.log M ^ m ∧ (∀ u ∈ Icc a b, ∃ σ ∈ 𝒮 i, σ.Near (C * d) u (X u i)) ∧
          ∀ σ ∈ 𝒮 i, σ.lo ∈ Icc a b ∧ σ.hi ∈ Icc a b ∧ ∃ u ∈ Icc a b, ‖σ.v‖ ≤ ‖V u i‖ + C * d / h) := by
  refine ⟨n, ?_⟩
  intro CK C₀ hK h₀
  obtain ⟨C, c, hC, hc, sol⟩ := out_affine_induction n CK C₀ hK h₀
  refine ⟨C, c, hC, hc, ?_⟩
  intro K hcont hrad hforce q d h M a b hq hd hh hab hlen hsmall hM X V F hdv hF hcost hdiam
  have hs : out_affine_System CK C₀ K q d h M a b X V F :=
    ⟨hcont, hrad, hforce, hq, hd, hh, hab, hlen, hM, hdv, hF, hcost, hdiam⟩
  have hcover := sol n le_rfl K q d h M a b X V F hs hsmall
  unfold out_affine_Cover at hcover
  choose S hsize hmeet hseg using hcover
  refine ⟨S, fun i => ⟨hsize i, hmeet i, ?_⟩⟩
  intro σ hσ
  obtain ⟨hleft, hright, u, hu, hv⟩ := hseg i σ hσ
  exact ⟨hleft, hright, u, hu, hv.trans (le_add_of_nonneg_right (by positivity))⟩

end ChaosF.Proofs
