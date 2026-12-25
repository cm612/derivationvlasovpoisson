module

public import ChaosF.Section3.Proofs.WsAll
public import ChaosF.Section3.Proofs.WkFixedUnif
public import ChaosF.Section3.WorkDefs
public import ChaosF.Setting.CutoffBound

/-! # Part F: the work estimates (Sections 10 to 12) in physical units

These are the only consequences of the stress theory which Sections 3 to 9 use.  Their proof is the rescaling (Part D, `Blocks/Rescale`) of the stress estimates for the radial profile
`g` of `eq:core`.

The constants depend on `ζ` only through a bound `Cz` of its first three derivatives (`CutoffBound`): this is the uniform form (`…_unif`), needed in Section 4,
where the constants are chosen before the environment.  The forms for one `ζ` follow by `Cutoff.exists_bound`.
-/

@[expose] public section

namespace ChaosF

open MeasureTheory Set Classical
open scoped ENNReal

namespace Work

/-- **Estimates on the fixed set.**  Uniform in `ζ`. -/
theorem fixed_bounds_unif (Cz : ℝ) (Δ C₀ : ℝ) (hΔ : sigmaStar < Δ) (hC₀ : 0 < C₀) (D : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ ζ : ℝ → ℝ, Cutoff ζ → CutoffBound Cz ζ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ (P : Pars) (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N) (tf : ℝ),
      Data ζ P Δ C₀ D A entry γ tf → FixedBounds ζ P A γ tf (C * logScale N ^ m) :=
  ChaosF.Proofs.fixed_unif Cz Δ C₀ hΔ hC₀ D

/-- **Estimates on the fixed set.** -/
theorem fixed_bounds (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (Δ C₀ : ℝ) (hΔ : sigmaStar < Δ) (hC₀ : 0 < C₀) (D : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ (P : Pars) (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N) (tf : ℝ),
      Data ζ P Δ C₀ D A entry γ tf → FixedBounds ζ P A γ tf (C * logScale N ^ m) := by
  obtain ⟨Cz, -, hz⟩ := hζ.exists_bound
  obtain ⟨C, hC, m, N₀, h⟩ := fixed_bounds_unif Cz Δ C₀ hΔ hC₀ D
  exact ⟨C, hC, m, N₀, h ζ hζ hz⟩

/-- **The signed scalar estimate `sel:signed`** on the growing subset, for every test; `Cg` bounds `‖H_g‖ + U ‖D_v³ g‖` on the box.  Uniform in `ζ`. -/
theorem signed_scalar_unif (Cz : ℝ) (Δ C₀ δ' : ℝ) (hΔ : sigmaStar < Δ) (hC₀ : 0 < C₀) (hδ : sigmaStar / 2 < δ') (D : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ ζ : ℝ → ℝ, Cutoff ζ → CutoffBound Cz ζ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ (P : Pars) (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N) (tf : ℝ),
      Data ζ P Δ C₀ D A entry γ tf → ∀ (g : ℝ → Phase → ℝ) (J : Finset ℝ) (Cg : ℝ), Test tf g J →
        (∀ u ∈ Icc 0 tf, ∀ x v, Box N (2 * D) x v → ‖Hg g u x v‖ + P.U * ‖iteratedFDeriv ℝ 3 (fun v => g u (x, v)) v‖ ≤ Cg) →
        |Zv ζ P A entry γ tf g| ≤ (N : ℝ) ^ δ' * Cg * gain P N +
          C * (pairs (Sparse.members A entry) tf (fun u i l =>
              s P N ^ 2 * Sparse.mu (‖(γ u i).1 - (γ u l).1‖ / P.ε) * ‖DHg g u (γ u l).1 (γ u l).2‖) +
            ∑ t ∈ J, ∑ i ∈ Sparse.members A entry t, ∑ l ∈ (Sparse.members A entry t).filter (fun l => i < l),
              s P N ^ 2 * Sparse.mu (‖(γ t i).1 - (γ t l).1‖ / P.ε) * ‖jump g t (γ t l).1 (γ t l).2‖) :=
  ChaosF.Proofs.ws_signed_all Cz Δ C₀ δ' hΔ hC₀ hδ D

/-- **The signed scalar estimate `sel:signed`** on the growing subset, for every test; `Cg` bounds `‖H_g‖ + U ‖D_v³ g‖` on the box. -/
theorem signed_scalar (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (Δ C₀ δ' : ℝ) (hΔ : sigmaStar < Δ) (hC₀ : 0 < C₀) (hδ : sigmaStar / 2 < δ') (D : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ (P : Pars) (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N) (tf : ℝ),
      Data ζ P Δ C₀ D A entry γ tf → ∀ (g : ℝ → Phase → ℝ) (J : Finset ℝ) (Cg : ℝ), Test tf g J →
        (∀ u ∈ Icc 0 tf, ∀ x v, Box N (2 * D) x v → ‖Hg g u x v‖ + P.U * ‖iteratedFDeriv ℝ 3 (fun v => g u (x, v)) v‖ ≤ Cg) →
        |Zv ζ P A entry γ tf g| ≤ (N : ℝ) ^ δ' * Cg * gain P N +
          C * (pairs (Sparse.members A entry) tf (fun u i l =>
              s P N ^ 2 * Sparse.mu (‖(γ u i).1 - (γ u l).1‖ / P.ε) * ‖DHg g u (γ u l).1 (γ u l).2‖) +
            ∑ t ∈ J, ∑ i ∈ Sparse.members A entry t, ∑ l ∈ (Sparse.members A entry t).filter (fun l => i < l),
              s P N ^ 2 * Sparse.mu (‖(γ t i).1 - (γ t l).1‖ / P.ε) * ‖jump g t (γ t l).1 (γ t l).2‖) := by
  obtain ⟨Cz, -, hz⟩ := hζ.exists_bound
  obtain ⟨C, hC, N₀, h⟩ := signed_scalar_unif Cz Δ C₀ δ' hΔ hC₀ hδ D
  exact ⟨C, hC, N₀, h ζ hζ hz⟩

/-- **`II:eq:signed`**: the score, and sums of at most `k` separated bumps removed at arbitrary times, with the spatial scale
`2HW = ε Th` and the speed scale `U`; the bumps in velocity alone may have any speed scale `U' ∈ [U, 1]`.  Uniform in `ζ`. -/
theorem signed_score_bumps_unif (Cz : ℝ) (T pad Cf cf Δ C₀ δ' : ℝ) (hΔ : sigmaStar < Δ) (hC₀ : 0 < C₀) (hδ : sigmaStar / 2 < δ') (D : ℕ)
    (ψ : Pos → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψ1 : ∀ x, ‖x‖ ≤ 5 → ψ x = 1) (hψ0 : ∀ x, 10 ≤ ‖x‖ → ψ x = 0) (hψr : ∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ ζ : ℝ → ℝ, Cutoff ζ → CutoffBound Cz ζ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ (P : Pars) (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N) (tf : ℝ),
      Data ζ P Δ C₀ D A entry γ tf → P.U ≤ 1 → P.Th * (P.ε / P.U) ≤ 1 →
        (∀ f : ℝ → Phase → ℝ, ChaosData T pad Cf cf f → ∀ t₀ ∈ Icc 0 T, t₀ + tf < T + pad →
          |ZB ζ P A entry γ tf (fun u z => score f (t₀ + u) z)| ≤ C * (N : ℝ) ^ δ' * gain P N) ∧
        ∀ (n : ℕ) (c : Fin n → Phase) (t : Fin n → ℝ), (n : ℝ) ≤ P.k → (∀ α, t α ∈ Icc 0 tf) →
          ((∀ α α', α ≠ α' → 100 ≤ max (‖(c α).1 - (c α').1‖ / (P.Th * P.ε)) (‖(c α).2 - (c α').2‖ / P.U)) →
            |ZB ζ P A entry γ tf (fun u z => gradient (fun v => bumps ψ (P.Th * P.ε / 2) P.U c t True u (z.1, v)) z.2)| ≤ C * (N : ℝ) ^ δ' * gain P N / P.U ^ 2) ∧
          ∀ U', P.U ≤ U' → U' ≤ 1 → (∀ α α', α ≠ α' → 100 * U' ≤ ‖(c α).2 - (c α').2‖) →
            |ZB ζ P A entry γ tf (fun u z => gradient (fun v => bumps ψ 1 U' c t False u (z.1, v)) z.2)| ≤ C * (N : ℝ) ^ δ' * gain P N / U' ^ 2 :=
  ChaosF.Proofs.wb_score_all fixed_bounds_unif ChaosF.Proofs.ws_signed_all Cz T pad Cf cf Δ C₀ δ' hΔ hC₀ hδ D ψ hψ hψ1 hψ0 hψr

/-- **`II:eq:signed`**: the score, and sums of at most `k` separated bumps removed at arbitrary times, with the spatial scale
`2HW = ε Th` and the speed scale `U`; the bumps in velocity alone may have any speed scale `U' ∈ [U, 1]`. -/
theorem signed_score_bumps (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf Δ C₀ δ' : ℝ) (hΔ : sigmaStar < Δ) (hC₀ : 0 < C₀) (hδ : sigmaStar / 2 < δ') (D : ℕ)
    (ψ : Pos → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψ1 : ∀ x, ‖x‖ ≤ 5 → ψ x = 1) (hψ0 : ∀ x, 10 ≤ ‖x‖ → ψ x = 0) (hψr : ∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ (P : Pars) (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N) (tf : ℝ),
      Data ζ P Δ C₀ D A entry γ tf → P.U ≤ 1 → P.Th * (P.ε / P.U) ≤ 1 →
        (∀ f : ℝ → Phase → ℝ, ChaosData T pad Cf cf f → ∀ t₀ ∈ Icc 0 T, t₀ + tf < T + pad →
          |ZB ζ P A entry γ tf (fun u z => score f (t₀ + u) z)| ≤ C * (N : ℝ) ^ δ' * gain P N) ∧
        ∀ (n : ℕ) (c : Fin n → Phase) (t : Fin n → ℝ), (n : ℝ) ≤ P.k → (∀ α, t α ∈ Icc 0 tf) →
          ((∀ α α', α ≠ α' → 100 ≤ max (‖(c α).1 - (c α').1‖ / (P.Th * P.ε)) (‖(c α).2 - (c α').2‖ / P.U)) →
            |ZB ζ P A entry γ tf (fun u z => gradient (fun v => bumps ψ (P.Th * P.ε / 2) P.U c t True u (z.1, v)) z.2)| ≤ C * (N : ℝ) ^ δ' * gain P N / P.U ^ 2) ∧
          ∀ U', P.U ≤ U' → U' ≤ 1 → (∀ α α', α ≠ α' → 100 * U' ≤ ‖(c α).2 - (c α').2‖) →
            |ZB ζ P A entry γ tf (fun u z => gradient (fun v => bumps ψ 1 U' c t False u (z.1, v)) z.2)| ≤ C * (N : ℝ) ^ δ' * gain P N / U' ^ 2 := by
  obtain ⟨Cz, -, hz⟩ := hζ.exists_bound
  obtain ⟨C, hC, N₀, h⟩ := signed_score_bumps_unif Cz T pad Cf cf Δ C₀ δ' hΔ hC₀ hδ D ψ hψ hψ1 hψ0 hψr
  exact ⟨C, hC, N₀, h ζ hζ hz⟩

end Work

end ChaosF
