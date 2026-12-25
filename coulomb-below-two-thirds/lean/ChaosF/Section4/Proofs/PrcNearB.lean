module

public import ChaosF.Section4.Proofs.PrcDeg
public import ChaosF.Section4.Proofs.PrcNum

/-! # Part F, Section 4: numerical helpers for the near prices (`S:prices`)

Elementary inequalities used in `PrcNear`: the exponential of a large likelihood scale, the
cell bound `N² h r² u⁴ ≤ 2L² p` on a bad cell (`r² u³ < q² p / h`, `q = 1/N`), monotonicity of
degrees in the label set, and powers of `L ≥ 1`. -/

@[expose] public section

namespace ChaosF.Proofs

open Finset

/-- Three events are absorbed by the confidence `exp p` once `p ≥ 2`. -/
lemma prc_near_three_le_exp {p : ℝ} (hp : 2 ≤ p) : (3 : ℝ) ≤ Real.exp p := by
  have h1 : (2 : ℝ) + 1 ≤ Real.exp 2 := Real.add_one_le_exp 2
  have h2 : Real.exp 2 ≤ Real.exp p := Real.exp_le_exp.2 hp
  linarith

/-- On a bad cell `r² u³ < q² p / h` (with `q = 1/N`) the covering size `N² h r² u⁴` is at most
`2 L² p`, given `u ≤ 2 L²`. -/
lemma prc_near_bad_cell {N h r u p L : ℝ} (hN : 0 < N) (hh : 0 < h) (hp : 0 ≤ p)
    (hu : 0 ≤ u) (hL : u ≤ 2 * L ^ 2) (hbad : r ^ 2 * u ^ 3 < (N⁻¹) ^ 2 * p / h) :
    N ^ 2 * (h * r ^ 2 * u ^ 4) ≤ 2 * L ^ 2 * p := by
  have e1 : r ^ 2 * u ^ 3 * h < (N⁻¹) ^ 2 * p := (lt_div_iff₀ hh).1 hbad
  have e3 : (N ^ 2 * u) * (r ^ 2 * u ^ 3 * h) ≤ (N ^ 2 * u) * ((N⁻¹) ^ 2 * p) :=
    mul_le_mul_of_nonneg_left e1.le (by positivity)
  have e4 : (N ^ 2 * u) * ((N⁻¹) ^ 2 * p) = u * p := by
    field_simp
  have e5 : u * p ≤ 2 * L ^ 2 * p := mul_le_mul_of_nonneg_right hL hp
  calc N ^ 2 * (h * r ^ 2 * u ^ 4) = (N ^ 2 * u) * (r ^ 2 * u ^ 3 * h) := by ring
    _ ≤ (N ^ 2 * u) * ((N⁻¹) ^ 2 * p) := e3
    _ = u * p := e4
    _ ≤ 2 * L ^ 2 * p := e5

/-- Powers of `L ≥ 1` are monotone in the exponent. -/
lemma prc_near_pow_le {L : ℝ} (hL : 1 ≤ L) {a b : ℕ} (hab : a ≤ b) : L ^ a ≤ L ^ b :=
  pow_le_pow_right₀ hL hab

/-- Degrees are monotone in the label set. -/
lemma prc_near_card_mono {N : ℕ} (P : Fin N → Fin N → Prop) [DecidableRel P]
    (S T : Finset (Fin N)) (hST : S ⊆ T) (i : Fin N) :
    (((S.erase i).filter fun j => P i j).card : ℝ) ≤ (((T.erase i).filter fun j => P i j).card : ℝ) := by
  exact_mod_cast card_le_card (filter_subset_filter _ (erase_subset_erase _ hST))

/-- Complements reverse inclusion: `D₀ ⊆ D` gives `Dᶜ ⊆ D₀ᶜ`. -/
lemma prc_near_compl_sub {N : ℕ} {D₀ D : Finset (Fin N)} (h : D₀ ⊆ D) : Dᶜ ⊆ D₀ᶜ :=
  compl_subset_compl.2 h

end ChaosF.Proofs
