module

public import ChaosF.Section7.Proofs.PthPropAlong

/-! # Propagation of the step errors (L7562–7960) -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set

theorem pth_propagation (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (χ : ℝ → ℝ)
    (hP : P.Ok) (hχ : RadialCutoff χ)
    (hmiss : AlongPath P Bs T pad Cf cf χ fun {N} F L Z U κ K c' Λ₂ c S₀ S =>
    SmallUpTo F L Z U κ K c' Λ₂ c S fun _ _ i j => L.ℓ * ∑ back : Bool, (L.I.miss F.E Z (outForce χ F.E.ζ (F.E.ε N) L.I.d) back S₀ i + L.I.miss F.E Z (outForce χ F.E.ζ (F.E.ε N) L.I.d) back S₀ j))
    (hthird : AlongPath P Bs T pad Cf cf χ fun {N} F L Z U κ K c' Λ₂ c S₀ S =>
    SmallUpTo F L Z U κ K c' Λ₂ c S fun back _ i j => scTau N * ∑ k ∈ (S.erase i).erase j, Tw F L back (Z (L.I.from' back)) (Icc F.α F.θ) i k *
      ∑ back' : Bool, L.I.miss F.E Z (outForce χ F.E.ζ (F.E.ε N) L.I.d) back' S₀ k) :
    AlongPath P Bs T pad Cf cf χ fun F L Z U κ K c' Λ₂ c _ S =>
    SmallUpTo F L Z U κ K c' Λ₂ c S fun back _ i j => L.Ltime * ∑ k ∈ (S.erase i).erase j,
      (Tw F L back (Z (L.I.from' back)) (Icc F.α F.θ) i k * (dvv F L Z i + dvv F L Z k) + Tw F L back (Z (L.I.from' back)) (Icc F.α F.θ) j k * (dvv F L Z j + dvv F L Z k)) := by
  have h₁ : AlongPath P Bs T pad Cf cf χ (pth_prop_endpoint χ) := by
    unfold pth_prop_endpoint pth_prop_miss
    simpa only [Finset.sum_add_distrib] using hmiss
  have h₂ : AlongPath P Bs T pad Cf cf χ (pth_prop_middle χ) := hthird
  exact pth_prop_along P Bs T pad Cf cf χ hP hχ (pth_compare_join h₁ h₂)

end ChaosF.Proofs
