module

public import ChaosF.Final.Proofs.TrjReg

/-! # Part F, `trj_small`: the pair count of one inner step, as a real bound (brief item (3)(c); prefix `trj_`)

`trj_step_real` combines `trj_step_count_M` (with the decomposition of `trj_reg_split` from the
exceptional set `Ex` of `contact_lists`) with the bounds of the sizes: `|O| ≤ C (N² h (2r)² + p)`
from the visits, `|J| ≤ CR p`, `|S₀ᶜ| ≤ Λ P`, `P ≤ p + Λ' p₊`, `|X| ≤ |Ex| ≤ Λ' p`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical

theorem trj_step_real (E : Env) {N : ℕ} (χ : ℝ → ℝ) (I : ChaosF.Step N) (Z : ℝ → ChaosF.Config N)
    (Λl Λc : ℝ) (ml m₁c M : ℕ) (S₀ S Ex : Finset (Fin N)) (CR p q Cv r : ℝ) (α : ℕ)
    (hL : ChaosF.S4.InnerLists I E χ Z Λl ml S₀ S)
    (hEx : ∀ i, i ∉ I.J → i ∉ Ex → (I.regComp Z i).card ≤ m₁c)
    (hExc : (Ex.card : ℝ) ≤ Λc * p)
    (hJc : (I.J.card : ℝ) ≤ CR * p)
    (hPq : I.P ≤ p + Λc * q)
    (hΛl : 0 ≤ Λl) (hΛc : 0 ≤ Λc) (hCR : 0 ≤ CR) (hCv : 0 ≤ Cv) (hp0 : 0 ≤ p)
    (hε0 : 0 ≤ E.ε N) (hh0 : 0 ≤ I.h)
    (hδ : Λl * powScale (-20700) N ≤ 1 / 2)
    (hεr : E.ε N ≤ r) (hαr : r ≤ E.ε N * 2 ^ α) (hαu : E.ε N * 2 ^ α ≤ 2 * r) (hrd : r ≤ I.d)
    (hvis : ∃ O : Finset (Fin N), (O.card : ℝ) ≤ Cv * ((N : ℝ) ^ 2 * I.h * (E.ε N * 2 ^ α) ^ 2 + p) ∧
      ∀ i j : Fin N, i ≠ j →
        (∃ u ∈ Icc I.a I.b, ‖(I.path E false u (Z (I.from' false) i)).1 -
          (I.path E false u (Z (I.from' false) j)).1‖ ≤ 2 * (E.ε N * 2 ^ α)) → i ∈ O ∨ j ∈ O)
    (hMl : ml ≤ M) (hMc : m₁c ≤ M) :
    (trjPairCount Z I.a I.b r : ℝ) ≤
      2 * M * (Cv * ((N : ℝ) ^ 2 * I.h * (4 * r ^ 2) + p)) + 2 * (CR * p) * (Λl * (p + Λc * q)) +
        (Λc * p) ^ 2 + M * (Λl * (p + Λc * q)) := by
  have hS : I.IsList Z Λl M S₀ :=
    { closed := hL.source.list.closed, avoid := hL.source.list.avoid,
      bounded := fun i hi => le_trans (hL.source.list.bounded i hi) hMl,
      speed := hL.source.list.speed, missing := hL.source.list.missing }
  obtain ⟨X, Y, hXE, hdec, hYd⟩ := trj_reg_split I Z r hrd M Ex
    (fun i hi hn => le_trans (hEx i hi hn) hMc)
  obtain ⟨O, hOB, hcnt⟩ := trj_step_count_M E χ I Z Λl ml M S₀ S hL hS r α _ hεr hαr hrd hδ hvis X Y
    ⟨fun i i' h1 h2 _ => hdec i i' h1 h2, hYd⟩
  have hc : (trjPairCount Z I.a I.b r : ℝ) ≤
      2 * M * O.card + 2 * I.J.card * S₀ᶜ.card + X.card ^ 2 + M * S₀ᶜ.card := by
    exact_mod_cast hcnt
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hq2 : (E.ε N * 2 ^ α) ^ 2 ≤ 4 * r ^ 2 := by
    have hx0 : 0 ≤ E.ε N * 2 ^ α := mul_nonneg hε0 (by positivity)
    have := pow_le_pow_left₀ hx0 hαu 2
    nlinarith
  have hO' : (O.card : ℝ) ≤ Cv * ((N : ℝ) ^ 2 * I.h * (4 * r ^ 2) + p) := by
    refine hOB.trans (mul_le_mul_of_nonneg_left ?_ hCv)
    have hN2h : 0 ≤ (N : ℝ) ^ 2 * I.h := mul_nonneg (by positivity) hh0
    nlinarith [mul_le_mul_of_nonneg_left hq2 hN2h]
  have hS' : (S₀ᶜ.card : ℝ) ≤ Λl * (p + Λc * q) :=
    hL.source.list.missing.trans (mul_le_mul_of_nonneg_left hPq hΛl)
  have hJ2 : 2 * (I.J.card : ℝ) * S₀ᶜ.card ≤ 2 * (CR * p) * (Λl * (p + Λc * q)) := by
    have h0 : (0 : ℝ) ≤ S₀ᶜ.card := Nat.cast_nonneg _
    have h1 := mul_le_mul hJc hS' h0 (mul_nonneg hCR hp0)
    linarith
  have hX2 : (X.card : ℝ) ^ 2 ≤ (Λc * p) ^ 2 := by
    have hXc : (X.card : ℝ) ≤ Λc * p := le_trans (by exact_mod_cast hXE) hExc
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hXc 2
  have hMS : (M : ℝ) * S₀ᶜ.card ≤ M * (Λl * (p + Λc * q)) := mul_le_mul_of_nonneg_left hS' hM0
  have hM2 : 2 * (M : ℝ) * O.card ≤ 2 * M * (Cv * ((N : ℝ) ^ 2 * I.h * (4 * r ^ 2) + p)) := by
    have := mul_le_mul_of_nonneg_left hO' (by positivity : (0 : ℝ) ≤ 2 * M)
    linarith
  linarith

end ChaosF.Proofs
