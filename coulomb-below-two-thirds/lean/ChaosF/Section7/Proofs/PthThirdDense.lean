module

public import ChaosF.Section7.Proofs.PthShortDyadic
public import ChaosF.Section7.Proofs.PthOmitTube
public import ChaosF.Section6.Proofs.GuardIntegrals

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set MeasureTheory Classical
open scoped ENNReal

/-- The tube entry is bounded by the inverse cube of any positive lower bound on separation. -/
theorem pth_third_tail {N : ℕ} (F : Pred) (L : Restart N) (b : Bool) (X : Config N)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ)
    (hF : F.Setup (L.I.from' b) P Bs T pad Cf cf N) (hR : 0 < scRf N) (hτ : 0 < scTau N)
    (i k : Fin N) (x : ℝ) (hx : 0 < x)
    (hmin : ∀ t ∈ Icc F.α F.θ, x ≤ ‖(F.rel (L.I.from' b) X i k t).1‖) :
    Tw F L b X (Icc F.α F.θ) i k ≤ charge N * scTau N ^ 2 * (x ^ 3)⁻¹ := by
  have hq : 0 ≤ charge N := by unfold charge; positivity
  unfold Tw
  refine (min_le_right _ _).trans ?_
  unfold Pred.Bw
  have hint :
      (∫ t in Icc F.α F.θ, ((scRf N + ‖(F.rel (L.I.from' b) X i k t).1‖) ^ 3)⁻¹) ≤
        (F.θ - F.α) * (x ^ 3)⁻¹ := by
    have h := setIntegral_mono_on (guard_B_int (L.I.from' b) X P Bs T pad Cf cf hF i k hR)
      (continuous_const.continuousOn.integrableOn_Icc (μ := volume)
        (f := fun _ : ℝ => (x ^ 3)⁻¹)) measurableSet_Icc
      (fun t ht => inv_anti₀ (pow_pos hx 3) (pow_le_pow_left₀ hx.le
        ((hmin t ht).trans (le_add_of_nonneg_left hR.le)) 3))
    simpa only [setIntegral_const, measureReal_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hF.ok.order), smul_eq_mul] using h
  calc
    _ ≤ charge N * scTau N * ((F.θ - F.α) * (x ^ 3)⁻¹) :=
      mul_le_mul_of_nonneg_left hint (mul_nonneg hq hτ.le)
    _ ≤ charge N * scTau N * (scTau N * (x ^ 3)⁻¹) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hF.ok.length (by positivity))
        (mul_nonneg hq hτ.le)
    _ = _ := by ring

/-- A capped tube column splits into its short-distance count and a weighted inverse-cube sum. -/
theorem pth_third_dense {N : ℕ} (F : Pred) (L : Restart N) (b : Bool) (X : Config N)
    (y : Fin N → Fin N → ℝ → Pos) (κ : ℝ) (S : Finset (Fin N))
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) {Λ : ℝ}
    (hN : 2 ≤ N) (h : Tubes F L b X y κ Λ S) (hv : Visits F L b X y κ Λ S)
    (hΛ : 0 ≤ Λ) (hτ : 0 < scTau N) (hτ₁ : scTau N ≤ 1)
    (hF : F.Setup (L.I.from' b) P Bs T pad Cf cf N)
    (hh : 0 < L.I.h) (hh₁ : L.I.h ≤ 1) (hr : scRf N ≤ L.I.h)
    (z : ℝ) (hz : z ∈ Icc (F.E.ε N) (scRho N)) (k : Fin N) :
    let M := charge N / z ^ 2
    let D := 2 * N * scTau N
    let B := 2 * (1 + ‖(X k).2‖) * Λ
    let A := scTau N ^ 2 / powScale 19000 N
    pth_total S (fun _ _ => True) (fun i j =>
      Ww F L b X y κ z (Icc L.I.b L.T') i j * min A (Tw F L b X (Icc F.α F.θ) i k)) ≤
      A * (B * (M + D * L.I.h ^ 2)) +
        charge N * scTau N ^ 2 * (72 * logScale N * B * (M / L.I.h ^ 3 + D / L.I.h)) := by
  intro M D B A
  let s := L.I.from' b
  let J := Icc F.α F.θ
  let W := Ww F L b X y κ z (Icc L.I.b L.T')
  let Q := fun i => Tw F L b X J i k
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hM : 0 ≤ M := div_nonneg hq (sq_nonneg _)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hA : 0 ≤ A := by dsimp [A, powScale]; positivity
  have hR : 0 < scRf N :=
    Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
  have hW (i j) : 0 ≤ W i j := by
    unfold W Ww
    split
    · exact hM
    · exact le_rfl
  have hmin (i : Fin N) : ∃ t ∈ J, IsMinOn (fun u => ‖(F.rel s X i k u).1‖) J t :=
    isCompact_Icc.exists_isMinOn ⟨F.α, le_rfl, hF.ok.order⟩
      (guard_rel_cont s X P Bs T pad Cf cf hF i k).fst.norm
  choose t ht hm using hmin
  let x := fun i => ‖(F.rel s X i k (t i)).1‖
  have htest (r : ℝ) (hr' : r ∈ Icc L.I.h 2) :
      pth_total S (fun i _ => r = 1 ∨ x i ≤ r) W ≤ B * (M + D * r ^ 2) := by
    have htest' := pth_omit_tube F L b X y κ S hN h hv hΛ hτ hτ₁ hF.ok.order hF.ok.length
      (X k) r (hr.trans hr'.1) hr'.2 z hz
    refine (pth_total_restrict S _ _ W (fun i _ hi => ?_) (fun i _ j _ _ _ => hW i j)).trans htest'
    exact hi.imp id (fun hx => ⟨t i, ht i, hx⟩)
  let H := fun (i j : Fin N) => L.I.h = 1 ∨ x i ≤ L.I.h
  let near := fun i j => @ite ℝ (H i j) (Classical.propDecidable _) (W i j) 0
  let far := fun i j => W i j * ((max L.I.h (x i)) ^ 3)⁻¹
  let K := charge N * scTau N ^ 2
  have hK : 0 ≤ K := mul_nonneg hq (sq_nonneg _)
  have hfar (i j) : 0 ≤ far i j :=
    mul_nonneg (hW i j) (by positivity [hh.le.trans (le_max_left L.I.h (x i))])
  have hpoint (i j : Fin N) : W i j * min A (Q i) ≤ A * near i j + K * far i j := by
    by_cases hi : H i j
    · rw [show near i j = W i j by simp only [near, ite_eq_left hi]]
      exact ((mul_le_mul_of_nonneg_left (min_le_left _ _) (hW i j)).trans_eq (mul_comm _ _)).trans
        (le_add_of_nonneg_right (mul_nonneg hK (hfar i j)))
    · have hxi : L.I.h < x i := lt_of_not_ge fun hx => hi (Or.inr hx)
      have htail := pth_third_tail F L b X P Bs T pad Cf cf hF hR hτ i k (x i) (hh.trans hxi)
        (fun u hu => isMinOn_iff.mp (hm i) u hu)
      have hm' : min A (Q i) ≤ K * (x i ^ 3)⁻¹ := (min_le_right _ _).trans htail
      simp only [near, ite_eq_right hi, mul_zero, zero_add, far, max_eq_right hxi.le]
      exact (mul_le_mul_of_nonneg_left hm' (hW i j)).trans_eq (by ring)
  calc
    _ ≤ pth_total S (fun _ _ => True) (fun i j => A * near i j + K * far i j) :=
      pth_total_mono S _ _ _ (fun i _ j _ _ _ => hpoint i j)
    _ = A * pth_total S H W + K * pth_total S (fun _ _ => True) far := by
      rw [pth_total_add, pth_total_mul, pth_total_mul]
      have hn := pth_omit_indicator S (fun _ _ => True) H W
      simp only [true_and] at hn
      change pth_total S (fun _ _ => True) near = pth_total S H W at hn
      rw [hn]
    _ ≤ _ := add_le_add
      (mul_le_mul_of_nonneg_left (htest L.I.h ⟨le_rfl, hh₁.trans (by norm_num)⟩) hA)
      (mul_le_mul_of_nonneg_left
        (pth_short_dyadic hN S W hW x L.I.h M D B hh hh₁ hr hM hD hB htest) hK)

end ChaosF.Proofs
