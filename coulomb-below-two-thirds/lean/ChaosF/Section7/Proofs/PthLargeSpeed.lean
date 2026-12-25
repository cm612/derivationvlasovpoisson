module

public import ChaosF.Section7.RestartDefs

@[expose] public section

namespace ChaosF.Proofs
open S6 S7

private theorem pth_large_price_control {r h u b η : ℝ}
    (hr : 0 < r) (hh : 0 < h) (hu : r / h ≤ u) (hη : 0 ≤ η)
    (hb : b ≤ η * u ∨ h * b / r ≤ η) : b ≤ η * u := by
  rcases hb with h₁ | h₂
  · exact h₁
  · have h' := (div_le_iff₀ hr).mp h₂
    have hb' : b ≤ η * (r / h) := by
      rw [← mul_div_assoc]
      exact (le_div_iff₀ hh).mpr (by simpa only [mul_comm b h] using h')
    exact hb'.trans (mul_le_mul_of_nonneg_left hu hη)

/-- The two admissible price estimates keep the transferred speed below three times the launch speed. -/
theorem pth_large_speed {r u v h b b' base Λ η : ℝ}
    (hr : 0 < r) (hh : 0 < h) (hu : r / h ≤ u) (hΛ : 0 ≤ Λ) (hη : 0 ≤ η)
    (hsmall : 3 * Λ * (3 * η) ≤ 1) (hbase : base ≤ η * (r / h))
    (hb : b ≤ η * u ∨ h * b / r ≤ η) (hb' : b' ≤ η * u ∨ h * b' / r ≤ η)
    (hv : v ≤ 2*u + Λ*(base+b+b')) : v ≤ 3*u := by
  have hu₀ : 0 ≤ u := (div_pos hr hh).le.trans hu
  have hbase' := hbase.trans (mul_le_mul_of_nonneg_left hu hη)
  have hsum : base + b + b' ≤ (3*η)*u := by
    linarith only [hbase', pth_large_price_control hr hh hu hη hb,
      pth_large_price_control hr hh hu hη hb']
  have hcoef : Λ*(3*η) ≤ 1 := by linarith only [hsmall]
  calc
    _ ≤ 2*u + Λ*(base+b+b') := hv
    _ ≤ 2*u + Λ*((3*η)*u) := add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum hΛ)
    _ = 2*u + (Λ*(3*η))*u := by ring
    _ ≤ 3*u := by linarith only [mul_le_mul_of_nonneg_right hcoef hu₀]

/-- The partner edge uses the second price test. Every distinct edge uses the third price test. -/
theorem pth_large_price_le {N : ℕ} (F : Pred) (L : Restart N) (Z : Config N)
    (back : Bool) (Λ : ℝ) (S₀ : Finset (Fin N)) (hp : L.I.Prices F.E back Λ S₀ Z)
    (i j : Fin N) (hij : Ne F L back Z S₀ i j)
    (_hr : 0 < L.I.pr F.E back (Z i) (Z j)) (hu : 0 < L.I.pu F.E back (Z i) (Z j))
    (k : Fin N) (hk : Ne F L back Z S₀ i k) (hd : L.I.pr F.E back (Z i) (Z k) ≤ L.I.d) :
    L.I.pb F.E back (Z i) (Z k) ≤ powScale (-9000) N * L.I.pu F.E back (Z i) (Z j) ∨
      L.I.h * L.I.pb F.E back (Z i) (Z k) / L.I.pr F.E back (Z i) (Z j) ≤ powScale (-9000) N := by
  obtain ⟨hi, hj, hne, hnear⟩ := hij
  obtain ⟨_, hkS, hik, _⟩ := hk
  by_cases hkj : k = j
  · subst k
    exact Or.inl ((div_le_iff₀ hu).mp (hp.max₂ i hi j hj hne hnear))
  · exact Or.inr (hp.max₃ i hi j hj k hkS hne hik (fun he => hkj he.symm) hnear hd)

end ChaosF.Proofs
