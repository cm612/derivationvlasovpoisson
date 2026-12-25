module

public import ChaosF.Section7.Proofs.PthExcessOuterOne

@[expose] public section

namespace ChaosF.Proofs
open S6 S7 Set MeasureTheory

variable {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N) (χ : ℝ → ℝ)
variable {κ c₀ c Λ₀ Λ Λ₁ : ℝ} {m₁ : ℕ} {S₀ S : Finset (Fin N)} {U : Fin N → ℝ → Pos}

/-- Combine the two single-label estimates into the outer marker price. -/
theorem pth_excess_outer (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ)
    (hn : 2 ≤ N) (hF : ∀ b, F.Setup (L.I.from' b) P Bs T pad Cf cf N)
    (hχ : RadialCutoff χ) (h : PathData F L Z U χ κ c₀ c Λ₀ Λ Λ₁ m₁ S₀ S)
    (ht : L.I.InTime F.E.T) (hh : 0 < L.I.h) (hh' : 0 < L.h') (hh₁ : L.I.h ≤ L.h')
    (hs : L.h' ≤ 1 / 20) (hcf : Cf * (4 * L.h') ≤ 1 / 16)
    (hsize : 5 + 2 * (logScale N ^ 2 + Cf) ≤ (N:ℝ))
    (hc : (N : ℝ)^(-c₀) ≤ 1/8)
    (ho : L.Outer) (hΛ : 0 ≤ Λ₀)
    (hd : 0 < L.I.d) (hed : F.E.ε N ≤ L.I.d / 4) (hdD : L.I.d ≤ dPlus L.I.h N)
    (hdSc : L.I.d ≤ scD N) (hD : scD N ≤ L.I.h)
    (b : Bool)
    (hdw : ∀ r ∈ S, ∀ j ∈ S₀, (∫ v in Icc L.I.a L.I.b, charge N /
      (ratioRho L.I F.E b (Z (L.I.from' b) r) (Z (L.I.from' b) j) v)^2) ≤
      16*L.I.pb F.E b (Z (L.I.from' b) r) (Z (L.I.from' b) j))
    (i k : Fin N) (hi : i ∈ S) (hk : k ∈ S) (hik : i ≠ k)
    (t : ℝ) (ht' : t ∈ Icc F.α F.θ) (hem : L.Em t ≠ 0)
    (hclear : pth_excess_clear F L Z S₀ i)
    (hslow : ¬ SlowAt F L b (Z (L.I.from' b)) S₀ i)
    (hclear' : pth_excess_clear F L Z S₀ k)
    (hslow' : ¬ SlowAt F L b (Z (L.I.from' b)) S₀ k)
    (hδ : scTau N * (dvv F L Z i + dvv F L Z k) ≤ scRf N) :
    let X := Z (L.I.from' b)
    let x u := (F.rel (L.I.from' b) X i k u).1
    ‖x t‖ ≤ 5 * scRf N → (∀ u ∈ Icc L.I.a L.I.b, scRf N ≤ ‖x u‖) →
    ‖(F.rel L.I.a (Z L.I.a) i k t).1 - (F.rel L.I.b (Z L.I.b) i k t).1‖ ≤
      (2 * pth_excess_A N Cf Λ₀) * (scRf N * pth_excess_priceAt F L b X S₀ i k) := by
  intro X x hx hsep
  let A := pth_excess_A N Cf Λ₀
  let H := L.h'
  let R := scRf N
  let τ := scTau N
  let B := pth_excess_floor L
  let I := pth_excess_rowCost F L b X S₀ i k
  let J := pth_excess_rowCost F L b X S₀ k i
  let Q := pth_excess_pair L X i k
  let q (a : Bool) (j : Fin N) := (F.path (L.I.from' a) (Z (L.I.from' a)) j t).1
  have hswap (u : ℝ) : ‖(F.rel (L.I.from' b) X k i u).1‖ = ‖x u‖ := by
    simp only [x, Pred.rel, Prod.fst_sub, norm_sub_rev (F.path (L.I.from' b) X k u).1]
  have hqsymm : pth_excess_pair L X k i = Q := by
    unfold Q pth_excess_pair pth_excess_v
    rw [norm_sub_rev (X k).2 (X i).2]
  have h₁ : ‖q (!b) i - q b i‖ ≤ A * (H * (B + I) + R * Q + H ^ 3 * dvv F L Z i) :=
    pth_excess_outer_one F L Z χ P Bs T pad Cf cf hn hF hχ h ht hh hh' hh₁ hs hcf hsize hc ho
      hΛ hd hed hdD hdSc hD b hdw i k hi hk hik t ht' hem hclear hslow hx hsep
  have h₂ : ‖q (!b) k - q b k‖ ≤ A * (H * (B + J) + R * Q + H ^ 3 * dvv F L Z k) := by
    have hh₂ := pth_excess_outer_one F L Z χ P Bs T pad Cf cf hn hF hχ h ht hh hh' hh₁ hs hcf
      hsize hc ho hΛ hd hed hdD hdSc hD b hdw k i hk hi hik.symm t ht' hem hclear' hslow'
      (by rw [hswap]; exact hx) (fun u hu => by rw [hswap]; exact hsep u hu)
    rw [hqsymm] at hh₂
    exact hh₂
  have hrel : ‖(F.rel L.I.a (Z L.I.a) i k t).1 - (F.rel L.I.b (Z L.I.b) i k t).1‖ ≤
      ‖q (!b) i - q b i‖ + ‖q (!b) k - q b k‖ := by
    change ‖(q false i - q false k) - (q true i - q true k)‖ ≤ _
    cases b
    · rw [norm_sub_rev, sub_sub_sub_comm]
      exact norm_sub_le _ _
    · rw [sub_sub_sub_comm]
      exact norm_sub_le _ _
  have hI : 0 ≤ I := pth_excess_rowCost_nonneg F L b X S₀ ht hh hn i k
  have hJ : 0 ≤ J := pth_excess_rowCost_nonneg F L b X S₀ ht hh hn k i
  have hlog : 0 ≤ logScale N := zero_le_one.trans (st_logScale_one hn)
  have hCf : 0 ≤ Cf := (hF b).env.data.C_pos.le
  have hA : 0 ≤ A := by unfold A pth_excess_A; positivity
  have hp : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hτ : 0 < τ := Real.rpow_pos_of_pos hp _
  have hR : 0 < R := Real.rpow_pos_of_pos hp _
  have hlocal : H ^ 3 * (dvv F L Z i + dvv F L Z k) ≤ R * (H ^ 3 / τ) := by
    have hδ' : dvv F L Z i + dvv F L Z k ≤ R / τ := by
      apply (le_div_iff₀ hτ).mpr
      simpa only [mul_comm (dvv F L Z i + dvv F L Z k) τ] using hδ
    exact (mul_le_mul_of_nonneg_left hδ' (pow_nonneg hh'.le _)).trans_eq (by ring)
  have hprice : H * (B + I + J) + R * Q + R * (H ^ 3 / τ) =
      R * pth_excess_priceAt F L b X S₀ i k := by
    unfold pth_excess_priceAt pth_excess_factor
    rw [ite_eq_left ho]
    change H * (B + I + J) + R * Q + R * (H ^ 3 / τ) =
      R * (H ^ 3 / τ + 1 * Q + (H / R) * (B + I + J))
    field_simp [hR.ne', hτ.ne']
    ring
  calc
    _ ≤ A * (H * (B + I) + R * Q + H ^ 3 * dvv F L Z i) +
        A * (H * (B + J) + R * Q + H ^ 3 * dvv F L Z k) := hrel.trans (add_le_add h₁ h₂)
    _ = A * (H * (2 * B + I + J) + 2 * (R * Q) + H ^ 3 * (dvv F L Z i + dvv F L Z k)) := by ring
    _ ≤ A * (2 * (H * (B + I + J)) + 2 * (R * Q) + 2 * (R * (H ^ 3 / τ))) := by
      apply mul_le_mul_of_nonneg_left _ hA
      refine add_le_add (add_le_add ?_ le_rfl) (hlocal.trans ?_)
      · have hh₀ : 0 ≤ H := hh'.le
        nlinarith only [mul_nonneg hh₀ hI, mul_nonneg hh₀ hJ]
      · have hn₀ : 0 ≤ R * (H ^ 3 / τ) := by positivity
        linarith
    _ = (2 * A) * (H * (B + I + J) + R * Q + R * (H ^ 3 / τ)) := by ring
    _ = _ := by rw [hprice]

end ChaosF.Proofs
