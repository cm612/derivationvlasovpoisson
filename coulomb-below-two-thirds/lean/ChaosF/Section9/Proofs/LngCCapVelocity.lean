module

public import ChaosF.Section9.Proofs.LngBInhOcc
public import ChaosF.Section3.Proofs.RfDefs
public import ChaosF.Section3.Proofs.CpCapA

/-! # Integrated acceleration for the capped refinement -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries sc eW)
open S9 Set MeasureTheory Classical

theorem lngC_cap_velocity (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) :
    ∃ m₁ : ℕ, ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ P : Pm, P.Big m₁ κ₀ ∅ →
      ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ (f : ℝ → Phase → ℝ) (N : ℕ),
      N₀ ≤ N → 2 ≤ N → ∀ D : Block N, D.ζ = ζ → Ready P D T pad Cf cf f →
      ∀ H : Entries N, IsHistory D H → ∀ n t, Current D H n t →
      ((before D H n).card : ℝ) ≤ D.k → ∀ J : ℝ,
        rf_VelProp ζ ⟨D.ε, sc eW N, charge N / D.ε / sc eW N ^ 2, J, logScale N ^ (-(8:ℝ))⟩
          (before D H n) D.γ t C (C * (charge N / D.ε ^ 2))
          (C * (charge N / D.ε ^ 2) * ((N:ℝ) ^ (8/1000:ℝ) * (D.ε / sc eW N))) := by
  obtain ⟨C₀, hC₀, hcore⟩ := cp_cap_core ζ hζ
  obtain ⟨m₁, κ₀, hκ, hocc⟩ := lngB_occupation
    (lngB_regular (lngB_strong sv_projected_virial)) ζ hζ T pad Cf cf
  refine ⟨m₁, κ₀, hκ, ?_⟩
  intro P hP
  obtain ⟨B, hB, m, N₁, h₁⟩ := hocc P hP
  obtain ⟨N₂, h₂⟩ := lngA_inh_outside m
  let C := C₀ + C₀ * B + 1
  have hCB : C₀ * B ≤ C := by dsimp [C]; linarith
  have hC₀C : C₀ ≤ C := by dsimp [C]; linarith [mul_nonneg hC₀ hB.le]
  have hC : 0 < C := by dsimp [C]; linarith [mul_nonneg hC₀ hB.le]
  refine ⟨C, hC, max N₁ N₂, ?_⟩
  intro f N hn hN D he hR H hh n t ht hk J i hi a ha b hb
  let A := before D H n
  let O := Finset.univ.filter (fun j => j ∉ A)
  let q := charge N / D.ε ^ 2
  let E := (N:ℝ) ^ (8/1000:ℝ) * (D.ε / sc eW N)
  let w (u : ℝ) (j : Fin N) := ((1 + D.r u i j / D.ε) ^ 2)⁻¹
  let M (u : ℝ) := ∑ j ∈ O, w u j
  let L (u : ℝ) := rf_L D.ε A D.γ i u
  have heps := block_eps_pos D hN
  have hn₁ : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hW : 0 < sc eW N := Real.rpow_pos_of_pos (zero_lt_one.trans_le hn₁) _
  have heps₁ : D.ε ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hn₁ (by linarith [hR.physical.beta.1])
  have hqN : 0 ≤ charge N := by unfold charge; positivity
  have hq : 0 ≤ q := div_nonneg hqN (sq_nonneg _)
  have hE : 0 ≤ E := mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (div_nonneg heps.le hW.le)
  have hR1 (u : ℝ) (j : Fin N) : 1 ≤ 1 + D.r u i j / D.ε :=
    le_add_of_nonneg_right (div_nonneg (norm_nonneg _) heps.le)
  have hF (u : ℝ) (j : Fin N) : D.F u i j ≤ C₀ * q * w u j := by
    have h := mul_le_mul_of_nonneg_left
      (hcore D.ε heps heps₁ ((D.γ u i).1 - (D.γ u j).1)) hqN
    rw [← he] at h
    refine h.trans (le_of_eq ?_)
    dsimp only [q, w, S3.Block.r]
    field_simp
  have hpt (u : ℝ) : ‖rf_acc ζ D.ε D.γ i u‖ ≤ C * q * L u + C₀ * q * M u := by
    have hs : ‖rf_acc ζ D.ε D.γ i u‖ ≤ ∑ j ∈ Finset.univ.erase i, D.F u i j := by
      unfold rf_acc
      rw [← he, norm_smul, Real.norm_of_nonneg hqN]
      refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hqN).trans (le_of_eq ?_)
      rw [Finset.mul_sum]
      rfl
    have hA' : ((Finset.univ : Finset (Fin N)).erase i).filter (· ∈ A) = A.erase i := by
      ext j
      simp [and_comm]
    have hO' : ((Finset.univ : Finset (Fin N)).erase i).filter (· ∉ A) = O := by
      ext j
      simp only [O, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
      exact and_iff_right_of_imp (fun hj hji => hj (hji ▸ hi))
    refine hs.trans ?_
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase i) (· ∈ A), hA', hO']
    apply add_le_add
    · unfold L rf_L
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => (hF u j).trans ?_
      have hR2 := hR1 u j
      have hWgt : w u j ≤ Sparse.mu (D.r u i j / D.ε) :=
        inv_anti₀ (zero_lt_one.trans_le hR2) (le_self_pow₀ hR2 two_ne_zero)
      exact (mul_le_mul_of_nonneg_left hWgt (mul_nonneg hC₀ hq)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC₀C hq)
          (inv_nonneg.mpr (zero_le_one.trans hR2)))
    · unfold M
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => hF u j
  have hsub : Icc a b ⊆ Icc 0 D.tf := Icc_subset_Icc ha.1 (hb.2.trans ht.2.2.1)
  have hRcon (j : Fin N) : ContinuousOn (fun u => 1 + D.r u i j / D.ε) (Icc 0 D.tf) :=
    continuousOn_const.add ((((lngA_phys_gamma D hR.physical i).sub
      (lngA_phys_gamma D hR.physical j)).norm).div_const _)
  have hL : IntervalIntegrable L volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc hb.1
    refine (continuousOn_finsetSum _ fun j _ => (hRcon j).inv₀ fun u _ =>
      ne_of_gt (zero_lt_one.trans_le (hR1 u j))).mono hsub
  have hM : IntervalIntegrable M volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc hb.1
    refine (continuousOn_finsetSum _ fun j _ => ((hRcon j).pow 2).inv₀ fun u _ =>
      pow_ne_zero _ (ne_of_gt (zero_lt_one.trans_le (hR1 u j)))).mono hsub
  have hacc : IntervalIntegrable (fun u => ‖rf_acc ζ D.ε D.γ i u‖) volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc hb.1
    rw [← he]
    exact ((continuousOn_finsetSum _ fun j hj =>
      lngB_force_cont D hR.physical hN i j (Ne.symm (Finset.mem_erase.mp hj).1)).const_smul
      (charge N)).norm.mono hsub
  have hmain := intervalIntegral.integral_mono_on hb.1 hacc
    ((hL.const_mul (C * q)).add (hM.const_mul (C₀ * q))) (fun u _ => hpt u)
  rw [intervalIntegral.integral_add (hL.const_mul _) (hM.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmain
  have hoccM : (∫ u in a..b, M u) ≤ B * (b - a + E) :=
    (h₁ f N (by omega) hN D he hR H hh n t ht hk i hi a ha b hb).trans
      (mul_le_mul_of_nonneg_left (add_le_add_right (h₂ N (by omega) hN D.ε heps) _) hB.le)
  have hbound : C₀ * q * (∫ u in a..b, M u) ≤ (b-a) * (C*q) + C*q*E := by
    calc
      _ ≤ (C₀ * q) * (B * (b - a + E)) :=
        mul_le_mul_of_nonneg_left hoccM (mul_nonneg hC₀ hq)
      _ = (C₀ * B) * (q * (b - a + E)) := by ring
      _ ≤ C * (q * (b - a + E)) :=
        mul_le_mul_of_nonneg_right hCB (mul_nonneg hq (add_nonneg (sub_nonneg.mpr hb.1) hE))
      _ = _ := by ring
  have hcoeff : charge N / D.ε / sc eW N ^ 2 * sc eW N / (D.ε / sc eW N) = q := by
    dsimp only [q]
    field_simp
  change (∫ u in a..b, ‖rf_acc ζ D.ε D.γ i u‖) ≤
    (∫ u in a..b, C * (charge N / D.ε / sc eW N ^ 2 * sc eW N / (D.ε / sc eW N)) * L u + C * q) + C * q * E
  rw [hcoeff, intervalIntegral.integral_add (hL.const_mul _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
  linarith only [hmain, hbound]

end ChaosF.Proofs
