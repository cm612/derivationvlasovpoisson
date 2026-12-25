module

public import ChaosF.Section7.Proofs.PthExcessTerms
public import ChaosF.Section7.Proofs.PthExcessPrice
public import ChaosF.Section7.Proofs.PthExcessTransfer

@[expose] public section

namespace ChaosF.Proofs
open Set S6 S7

/-- The inner-step deviation weights bound the marker-local mismatch by the charging price. -/
theorem pth_excess_inner {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf Λ : ℝ) (hN : 2 ≤ N)
    (h : F.Setup L.I.a P Bs T pad Cf cf N) (ho : L.Ok F Λ) (hz : F.E.Solution Z)
    (hi : L.InnerL) (b : Bool) (S₀ : Finset (Fin N)) (D : ℝ) (hD : 0 ≤ D)
    (hd : DevBound F L b (Z (L.I.from' b)) D S₀ (fun r => if r ∈ S₀ then dvv F L Z r else 0))
    (i k : Fin N) (hi₀ : i ∈ S₀) (hk₀ : k ∈ S₀) (hik : i ≠ k) (t : ℝ)
    (ht : t ∈ Icc F.α F.θ) (hem : L.Em t ≠ 0) :
    let X := Z (L.I.from' b)
    scRf N ≤ L.I.pr F.E b (X i) (X k) →
    ‖(X i).2‖ ≤ logScale N ^ 2 → ‖(X k).2‖ ≤ logScale N ^ 2 →
    ‖(F.rel L.I.a (Z L.I.a) i k t).1 - (F.rel L.I.b (Z L.I.b) i k t).1‖ ≤
      (16 * (1 + Real.exp (max 1 Cf)) * D * logScale N ^ 2) *
        (scRf N * pth_excess_priceAt F L b X S₀ i k) := by
  intro X hpr hvi hvk
  have hn : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hp : (0 : ℝ) < N := zero_lt_one.trans hn
  have hR : 0 < scRf N := Real.rpow_pos_of_pos hp _
  have hτ : 0 < scTau N := Real.rpow_pos_of_pos hp _
  have hh : 0 < L.I.h := by rw [hi.1]; exact Real.rpow_pos_of_pos hp _
  have hh' : 0 < L.h' := by rw [hi.2.2.2]; exact Real.rpow_pos_of_pos hp _
  have hd₀ : 0 < L.I.d := by rw [hi.2.1]; exact Real.rpow_pos_of_pos hp _
  have hnot : ¬ L.Outer := by
    intro hout
    have hlt : scH N < sch1 N := Real.rpow_lt_rpow_of_exponent_lt hn (by norm_num [eta])
    rw [← hi.1, ← hout.1] at hlt
    exact (lt_irrefl _) hlt
  have htime : L.I.InTime F.E.T :=
    ⟨h.ok.start.trans ho.start, ho.order, ho.suffix.trans (ho.stop.trans h.ok.stop), ho.len⟩
  let C := 1 + Real.exp (max 1 Cf)
  let A := pth_excess_floor L
  let I := pth_excess_rowCost F L b X S₀ i k
  let J := pth_excess_rowCost F L b X S₀ k i
  let Q := pth_excess_pair L X i k
  let B := bn F L b X S₀ i k
  let G := logScale N ^ 2
  have hC : 0 ≤ C := by unfold C; positivity
  have hA : 0 ≤ A := pth_excess_floor_nonneg L hh hd₀
  have hI : 0 ≤ I := pth_excess_rowCost_nonneg F L b X S₀ htime hh hN i k
  have hJ : 0 ≤ J := pth_excess_rowCost_nonneg F L b X S₀ htime hh hN k i
  have hG : 1 ≤ G := one_le_pow₀ (st_logScale_one hN)
  have hG₀ : 0 ≤ G := zero_le_one.trans hG
  have hB : B ≤ 2 * G * Q := pth_excess_inner_edge F L b X S₀ i k hN hi hpr hvi hvk
  have hAi : L.I.h * (L.I.h + a0 L.I.d N) = A := by
    unfold A pth_excess_floor
    rw [ite_eq_right hnot]
  have hi' : dvv F L Z i ≤ D * (A + (I + B)) := by
    have hs := hd.edges i hi₀
    rw [ite_eq_left hi₀, hAi, ← Finset.sum_erase_add (S₀.erase i) (bn F L b X S₀ i)
      (Finset.mem_erase.mpr ⟨hik.symm, hk₀⟩)] at hs
    exact hs
  have hk' : dvv F L Z k ≤ D * (A + (J + B)) := by
    have hs := hd.edges k hk₀
    rw [ite_eq_left hk₀, hAi, ← Finset.sum_erase_add (S₀.erase k) (bn F L b X S₀ k)
      (Finset.mem_erase.mpr ⟨hik, hi₀⟩), pth_prop_bn_symm F L b X S₀ k i] at hs
    exact hs
  have hdvv : dvv F L Z i + dvv F L Z k ≤ 4 * D * G * (A + I + J + Q) := by
    calc
      _ ≤ D * (A + (I + B)) + D * (A + (J + B)) := add_le_add hi' hk'
      _ = D * ((2 * A + I + J) + 2 * B) := by ring
      _ ≤ D * (4 * G * (A + I + J) + 4 * G * Q) := by
        apply mul_le_mul_of_nonneg_left _ hD
        apply add_le_add
        · calc
            _ ≤ 4 * (A + I + J) := by linarith
            _ ≤ (4 * G) * (A + I + J) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        · exact (mul_le_mul_of_nonneg_left hB (by norm_num)).trans_eq (by ring)
      _ = _ := by ring
  have hprice : L.h' * (A + I + J + Q) ≤ scRf N * pth_excess_priceAt F L b X S₀ i k := by
    have hs : 0 ≤ L.h' ^ 3 / scTau N := by positivity
    unfold pth_excess_priceAt pth_excess_factor
    rw [ite_eq_right hnot]
    change L.h' * (A + I + J + Q) ≤ scRf N *
      (L.h' ^ 3 / scTau N + pth_excess_J L * Q + pth_excess_J L * (A + I + J))
    calc
      _ = scRf N * (pth_excess_J L * Q + pth_excess_J L * (A + I + J)) := by
        unfold pth_excess_J
        field_simp [hR.ne']
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hR.le
  calc
    _ ≤ 4 * L.h' * (C * (dvv F L Z i + dvv F L Z k)) :=
      pth_excess_short F L Z P Bs T pad Cf cf Λ hN h ho hz i k t ht hem
    _ ≤ 4 * L.h' * (C * (4 * D * G * (A + I + J + Q))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdvv hC) (by positivity)
    _ = (16 * C * D * G) * (L.h' * (A + I + J + Q)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hprice (by positivity)

end ChaosF.Proofs
