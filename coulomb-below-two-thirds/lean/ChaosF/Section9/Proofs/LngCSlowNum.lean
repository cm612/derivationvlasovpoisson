module

public import ChaosF.Section9.Proofs.LngCSlowBound

/-! # Numerical bound for the integrated slow tests -/

@[expose] public section

namespace ChaosF.Proofs

lemma lngC_slow_num {A L Cs Cp k b U W X Y : ℝ}
    (hA : 1 ≤ A) (hL : 1 ≤ L) (_hc : 0 ≤ Cs) (hp : 0 ≤ Cp) (hk : 0 ≤ k)
    (hb : 0 ≤ b) (hu : 0 < U) (hx : X ≤ k) (hy : Y ≤ Cs * (k * U))
    (hw : U * W ≤ 128 * b *
      (k * (Cp * (2*L)) + (A * L^3 * (400 * Cp * X) + k * Cp + Cp * (A * L^3) / U * Y))) :
    W ≤ (128 * (404 + Cs) * Cp * A * L^3) * (k * b) / U := by
  let M := A * L^3
  have hLM : L ≤ M := (by simpa only [pow_one] using pow_le_pow_right₀ hL (show 1 ≤ 3 by decide) : L ≤ L^3).trans
    (le_mul_of_one_le_left (pow_nonneg (zero_le_one.trans hL) _) hA)
  have hm : 0 ≤ M := (zero_le_one.trans hL).trans hLM
  have h1 : k * (Cp * (2*L)) ≤ 2 * (k * Cp) * M := by
    calc
      _ = 2 * (k * Cp) * L := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hLM (by positivity)
  have h2 : M * (400 * Cp * X) ≤ 400 * (k * Cp) * M := by
    calc
      _ ≤ M * (400 * Cp * k) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx (by positivity)) hm
      _ = _ := by ring
  have h3 : k * Cp ≤ (k * Cp) * M :=
    le_mul_of_one_le_right (mul_nonneg hk hp) (hL.trans hLM)
  have h4 : Cp * M / U * Y ≤ Cs * (k * Cp) * M := by
    calc
      _ ≤ Cp * M / U * (Cs * (k * U)) :=
        mul_le_mul_of_nonneg_left hy (by positivity)
      _ = _ := by field_simp [hu.ne'] <;> ring
  have hsum : k * (Cp * (2*L)) + (M * (400 * Cp * X) + k * Cp + Cp * M / U * Y) ≤
      (404 + Cs) * (k * Cp) * M := by
    have hsum' := add_le_add h1 (add_le_add (add_le_add h2 h3) h4)
    have hslack : 0 ≤ (k * Cp) * M := by positivity
    linarith only [hsum', hslack]
  apply (le_div_iff₀ hu).mpr
  calc
    W * U = U * W := mul_comm _ _
    _ ≤ 128 * b * _ := hw
    _ ≤ 128 * b * ((404 + Cs) * (k * Cp) * M) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by unfold M; ring

end ChaosF.Proofs
