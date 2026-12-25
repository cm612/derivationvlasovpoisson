module

public import ChaosF.Section9.Proofs.LngAExtTail

/-! # The exterior tail on the fixed long-history prefix -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries sc)
open S9 Set MeasureTheory

theorem lngA_ext_tail_sum (T pad Cf cf : ℝ) (r : RunConst) (hr : r.Pos) (P : Pm)
    (hp : 0 < P.C) (hr' : 1 ≤ P.CR) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N →
      ∀ (E : Env) (R : Run N) (Z : ℝ → Config N) (te : ℝ) (g : ℕ) (D : Block N),
        Over pad Cf cf r E R Z te g D → Ready P D T pad Cf cf E.f → Cutoff E.ζ →
        (N : ℝ) ^ (-10 : ℝ) ≤ blockLen E.T N → blockLen E.T N ≤ sc xT N →
        ∀ (H : Entries N), IsHistory D H →
        ∀ (n : ℕ) (t : ℝ), Current D H n t → ((before D H n).card : ℝ) ≤ D.k →
        (∀ u ∈ Icc 0 t, ∀ j ∉ before D H n,
          ‖(D.γ u j).1 - (D.bar u j).1‖ ≤ 3 * sc xT N * S9.guard D j) →
        (∑ i ∈ before D H n, ∫ u in (0 : ℝ)..t, lngA_ext_tail D i u) ≤
          (4 + 10 * r.CR) * (D.k * sc xT N) := by
  obtain ⟨N₀, hwindow⟩ := lngB_ext_window P hp hr'
  refine ⟨N₀, ?_⟩
  intro N hN₀ hN E R Z te g D hov hR hζ hsmall hblock H _ n t ht hk hd
  have hD := hR.physical
  have hcut : Cutoff D.ζ := by rw [hov.eq]; exact hζ
  have hs : t ∈ Icc 0 D.tf := ⟨ht.2.1, ht.2.2.1⟩
  have htime : t ≤ 2 * sc xT N := hs.2.trans hD.range.2
  have hCR : 0 ≤ r.CR := zero_le_one.trans hr.1
  let M := (4 + 10 * r.CR) * sc xT N
  have hM : 0 ≤ M := by unfold M sc; positivity
  have htail : 2 * r.CR * (t + 2 * blockLen E.T N) ≤ 2 * r.CR * (4 * sc xT N) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith
  have hrow (i : Fin N) : (∫ u in (0 : ℝ)..t, lngA_ext_tail D i u) ≤ M := by
    rw [(lngA_ext_tail_int hN D hD i hs).2]
    have hann := hwindow N hN₀ hN D hR hcut H n t ht hk hd i t ⟨hs.1, le_rfl⟩
    have hfar := lngB_ext_far_window pad Cf cf r hr hN E hζ R Z te g D hov hsmall i t hs
    refine (add_le_add (hann.trans htime) (hfar.trans htail)).trans ?_
    dsimp only [M]
    nlinarith [mul_nonneg hCR (show 0 ≤ sc xT N from Real.rpow_nonneg (Nat.cast_nonneg N) _)]
  calc
    _ ≤ ∑ _i ∈ before D H n, M := Finset.sum_le_sum fun i _ => hrow i
    _ = ((before D H n).card : ℝ) * M := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ D.k * M := mul_le_mul_of_nonneg_right hk hM
    _ = _ := by dsimp only [M]; ring

end ChaosF.Proofs
