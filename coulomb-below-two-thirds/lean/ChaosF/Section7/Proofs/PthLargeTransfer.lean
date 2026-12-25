module

public import ChaosF.Section7.Proofs.PthLargeDev

@[expose] public section

namespace ChaosF.Proofs
open Set ChaosF.S6 ChaosF.S7

/-- Transfer the price speed to the opposite launch using the relative velocity deviation. -/
theorem pth_large_transfer {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N) (χ : ℝ → ℝ)
    {c₀ Λ : ℝ} {m₁ : ℕ} {S₀ : Finset (Fin N)} (hlist : StepList L.I F.E χ Z c₀ Λ m₁ S₀)
    (hΛ : 0 ≤ Λ) (hh : 0 < L.I.h) (hd : L.I.d ≤ dPlus L.I.h N) (back b' : Bool) (i j : Fin N)
    (hij : Ne F L back (Z (L.I.from' back)) S₀ i j)
    (hr : 0 < L.I.pr F.E back (Z (L.I.from' back) i) (Z (L.I.from' back) j))
    (hb : L.I.from' b' ∈ Icc L.I.a L.I.b) :
    let u := L.I.pu F.E back (Z (L.I.from' back) i) (Z (L.I.from' back) j)
    L.I.pr F.E b' (Z (L.I.from' b') i) (Z (L.I.from' b') j) ≤
      3 * L.I.pr F.E back (Z (L.I.from' back) i) (Z (L.I.from' back) j) →
    ‖(L.I.ref F.E Z back (L.I.from' b') i).2 - (L.I.ref F.E Z back (L.I.from' b') j).2‖ ≤ 2*u →
    2*Λ*(L.I.h*(L.I.h+a0 L.I.d N) + Λ*(powScale (-9000) N * u)) ≤ u →
    L.I.pu F.E b' (Z (L.I.from' b') i) (Z (L.I.from' b') j) ≤ 3*u := by
  intro u hrad href hdev
  let s := L.I.from' b'
  let D := L.I.dev F.E Z back s i - L.I.dev F.E Z back s j
  let V := (L.I.ref F.E Z back s i).2 - (L.I.ref F.E Z back s j).2
  have hD : ‖D.2‖ ≤ u := (norm_snd_le D).trans
    ((pth_large_dev F L Z χ hlist hΛ hh hd back i j hij hr s hb).trans hdev)
  have he : (Z s i).2 - (Z s j).2 = V + D.2 := by
    simp only [V, D, Step.dev, Prod.snd_sub]
    abel
  unfold Step.pu
  apply max_le
  · change ‖(Z s i).2 - (Z s j).2‖ ≤ 3*u
    rw [he]
    exact (norm_add_le _ _).trans ((add_le_add href hD).trans_eq (by ring))
  · calc
      _ ≤ (3 * L.I.pr F.E back (Z (L.I.from' back) i) (Z (L.I.from' back) j)) / L.I.h :=
        div_le_div_of_nonneg_right hrad hh.le
      _ = 3 * (L.I.pr F.E back (Z (L.I.from' back) i) (Z (L.I.from' back) j) / L.I.h) := by
        rw [mul_div_assoc]
      _ ≤ 3*u := mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)

end ChaosF.Proofs
