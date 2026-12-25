module

public import ChaosF.Section9.Proofs.LngCWrap
public import ChaosF.Section9.Proofs.LngCSlowUnif

/-! # Weighted tube coverage and its application to the target lists -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries VisitTest sc eH eW live)
open S9 Set Classical

theorem lngC_long_tubes_proof (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) (r : RunConst) (hr : r.Pos) (z₀ : ℝ) (hz₀ : 0 < z₀) :
    ∃ m₁ : ℕ, ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ P : Pm, P.Big m₁ κ₀ ∅ → ∀ Cs : ℝ, 0 < Cs → ∃ N₀ : ℕ, ∀ E : Env, E.ζ = ζ → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ (R : Run N) (Z : ℝ → Config N) (te : ℝ) (g : ℕ) (D : Block N), Over pad Cf cf r E R Z te g D → Ready P D T pad Cf cf E.f →
        ∀ H : Entries N, IsHistory D H → ∀ n t, Prefix D H Cs n t → ∀ z ∈ Icc z₀ (261 / 1000 + xD), ∀ l : ℕ, let U := 2 ^ l * (sc xr N / 4)
          U ≤ (N : ℝ) ^ (5 : ℝ) → ∃ (n' : ℕ) (τ : Fin n' → VisitTest) (ω : Fin n' → ℝ),
            (∀ e, 0 ≤ ω e ∧ (∃ ζ : Phase, ‖ζ‖ ≤ (N : ℝ) ^ m₁ ∧ (τ e).path = fun u => (ζ.1 + u • ζ.2, ζ.2)) ∧ 0 ≤ (τ e).start ∧ (τ e).start + (τ e).len ≤ 3 * sc xT N ∧
              (τ e).len = sc (xT - z) N / max 1 U ∧ (τ e).U = U ∧
              (τ e).B = P.Lv N * (if logScale N ^ 4 * sc eW N ≤ U then sc (xT - 4 * z / 3 + eW) N else sc (xT - z) N * U / max 1 U)) ∧
            ∑ e, ω e ≤ P.Lv N * (D.k * (charge N / D.ε) * sc z N / min 1 U) ∧
            ∀ i, i ∉ D.O → ∀ t₁ ∈ Icc 0 t, ∀ t₂ ∈ Icc t₁ t, t₂ ≤ entry D H i →
              shellB D H U t₁ t₂ i ≤ ∑ e ∈ Finset.univ.filter (fun e => ∃ u ∈ Icc t₁ t₂, u ∈ Icc (τ e).start ((τ e).start + (τ e).len) ∧
                ‖((τ e).path u).1 - (D.γ u i).1‖ ≤ (τ e).B ∧ ‖((τ e).path u).2 - (D.γ u i).2‖ ≤ P.Lv N * U), ω e :=
  lngC_long_tubes lngC_slow_unif ζ hζ T pad Cf cf r hr z₀ hz₀

theorem lngC_long_targets
    (hlong_partners : ∀ (ζ : ℝ → ℝ) (_hζ : Cutoff ζ) (T pad Cf cf : ℝ),
    ∃ m₁ : ℕ, ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∃ 𝒵₀ : Finset ℝ, (∀ x ∈ 𝒵₀, 0 < x) ∧ ∀ P : Pm, P.Big m₁ κ₀ 𝒵₀ → ∃ c : ℝ, 0 < c ∧ ∀ θ : ℝ, 0 < θ → ∃ N₀ : ℕ, ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N →
      ∀ D : Block N, D.ζ = ζ → Ready P D T pad Cf cf f → ∀ H : Entries N, IsHistory D H →
        ((live D.O fun i => (¬ Sec D i ∧ ∃ x, IsLvl N x ∧ (N : ℝ) ^ (-c) * sc x N < partI D H (stopD D H) (sc (xVp x) N / logScale N) (min D.tf (att D H (sc x N) i)) i) ∨
          (¬ Sec D i ∧ (N : ℝ) ^ (-c) * sc xDd N < partI D H (fun _ => D.tf + 1) (sc xVd N / logScale N) (min D.tf (att D H (sc xDd N) i)) i) ∨
          (N : ℝ) ^ (-c) * sc eH N < crossP D H D.tf i).card : ℝ) ≤ θ * D.k)
    (hlate_sources : ∀ (ζ : ℝ → ℝ) (_hζ : Cutoff ζ) (T pad Cf cf : ℝ) (r : RunConst) (_hr : r.Pos),
    ∃ m₁ : ℕ, ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∃ 𝒵₀ : Finset ℝ, (∀ x ∈ 𝒵₀, 0 < x) ∧ ∀ P : Pm, P.Big m₁ κ₀ 𝒵₀ → ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ Cs θ : ℝ, 0 < Cs → 0 < θ → ∃ N₀ : ℕ, ∀ E : Env, E.ζ = ζ → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ (R : Run N) (Z : ℝ → Config N) (te : ℝ) (g : ℕ) (D : Block N), Over pad Cf cf r E R Z te g D → Ready P D T pad Cf cf E.f →
        ∀ H : Entries N, IsHistory D H → ∀ n t, Prefix D H Cs n t → ∀ D' ∈ Icc (sc (eH - δ) N) (sc xD N), ∀ Lst : ℝ → Finset VisitTest, (∀ x, IsLvl N x → FinalList P D D' x (Lst x)) →
          ((live D.O fun i => ¬ Sec D i ∧ ∃ x, IsLvl N x ∧ x < xD ∧ att D H (sc x N) i ≤ min t (entry D H i) ∧
              (∃ τ ∈ Lst x, ∃ u, att D H (sc x N) i + sc (xT + x - xD) N ≤ u ∧ Hits P D τ u i) ∧
              (N : ℝ) ^ (-c) * sc x N < partI D H (fun _ => D.tf + 1) (sc (xVp x) N / logScale N) (att D H (sc x N) i) i -
                partI D H (stopD D H) (sc (xVp x) N / logScale N) (att D H (sc x N) i) i).card : ℝ) ≤ θ * (D.k * (sc xD N / D')))
    (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) (r : RunConst) (hr : r.Pos) :
    ∃ m₁ : ℕ, ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∃ 𝒵₀ : Finset ℝ, (∀ x ∈ 𝒵₀, 0 < x) ∧ ∀ P : Pm, P.Big m₁ κ₀ 𝒵₀ → ∃ δ : ℝ, 0 < δ ∧ ∀ Cs θ : ℝ, 0 < Cs → 0 < θ → ∃ N₀ : ℕ, ∀ E : Env, E.ζ = ζ → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ (R : Run N) (Z : ℝ → Config N) (te : ℝ) (g : ℕ) (D : Block N), Over pad Cf cf r E R Z te g D → Ready P D T pad Cf cf E.f →
        ∀ H : Entries N, IsHistory D H → ∀ n t, Prefix D H Cs n t → ∀ D' ∈ Icc (sc (eH - δ) N) (sc xD N),
          ∃ (Ex : Finset (Fin N)) (Aux : Finset Pos) (Lst : ℝ → Finset VisitTest), (Ex.card : ℝ) ≤ θ * (D.k * (sc xD N / D')) ∧ (Aux.card : ℝ) ≤ θ * D.k ∧ (∀ v ∈ Aux, ‖v‖ ≤ (N : ℝ) ^ m₁) ∧
            (∀ x, IsLvl N x → FinalList P D D' x (Lst x)) ∧
            ∀ i, i ∉ D.O → i ∉ Ex → D' ≤ imp D H t i → ¬ Sec D i ∧ ∃ x, IsLvl N x ∧ x < xD ∧ ∃ τ ∈ Lst x, ∃ u₂, Hits P D τ u₂ i ∧ ∃ u₁ ∈ Icc 0 D.tf, u₁ < trg D H D' i ∧ u₁ + sc (xT + x - xD) N ≤ u₂ ∧
              (((∃ v ∈ Aux, ‖(D.γ 0 i).2 - v‖ ≤ P.Lv N * sc (xVs x) N) ∨ ∃ l, l ∈ cur D H u₁ ∧ ‖(D.γ 0 i).2 - (D.γ 0 l).2‖ ≤ P.Lv N * sc (xVs x) N) ∨
                ∃ l, l ∉ cur D H u₁ ∧ l ≠ i ∧ ‖(D.bar u₁ i).2 - (D.bar u₁ l).2‖ ≤ P.Lv N * sc (xVp x) N ∧
                  ‖(D.bar u₁ i).1 - (D.bar u₁ l).1‖ ≤ P.Lv N * (if Sec D l then sc (xT + xf) N else sc (xT + xD) N)) :=
  lngC_target_assembly (wb_score_all fixed_unif ws_signed_all) hlong_partners hlate_sources ζ hζ T pad Cf cf r hr
    (lngC_target_tubes lngC_slow_unif ζ hζ T pad Cf cf r hr)

end ChaosF.Proofs
