module

public import ChaosF.Section7.RestartDefs
public import ChaosF.Section7.Proofs.PthImpulse
public import ChaosF.Section7.Proofs.PthScales

@[expose] public section

namespace ChaosF.Proofs
open Set Finset
open ChaosF.S6 ChaosF.S7
set_option backward.isDefEq.respectTransparency false

/-- A bounded multiplier row and the complementary impulse test make one predictor unclipped. -/
theorem pth_den_of_row {F : Pred} {N : ℕ} (s : ℝ) (Z : Config N) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (hP : F.P.Ok)
    {A Λ : ℝ} {S : Finset (Fin N)} (hS : F.Coarse s Z A Λ S) {i : Fin N} (hi : i ∈ S)
    (j : Fin N)
    (hrow : ∑ k ∈ (Finset.univ.erase i).erase j, F.Lrow s Z i k ≤ 2000 * Λ / gz 2 N)
    (hclip : let g := (N : ℝ) ^ (eta / 50)
      g * (2000 * Λ / g ^ 2 + 2 * ((g⁻¹) ^ 3 + max 0 (Bs 0) * (2000 * Λ / g ^ 2))) ≤ 1) :
    F.den s Z i j = 1 := by
  have hN : 0 < N := by have := h.two; omega
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hR : 0 < scRf N := Real.rpow_pos_of_pos hn _
  have hτ : 0 < scTau N := Real.rpow_pos_of_pos hn _
  let g := (N : ℝ) ^ (eta / 50)
  have hg₁ : gz 1 N = g := by simp [gz, g]
  have hg₂ : gz 2 N = g ^ 2 := by
    unfold gz g
    rw [← Real.rpow_mul_natCast hn.le]
    congr 1
    push_cast
    ring
  have hgneg : gz (-3) N = (g⁻¹) ^ 3 := by
    unfold gz g
    rw [← Real.rpow_neg hn.le, ← Real.rpow_mul_natCast hn.le]
    congr 1
    push_cast
    ring
  have hb := (pth_beta_le s Z P Bs T pad Cf cf h hP hR hτ i j).trans hrow
  have hg := pth_gamma_le s Z P Bs T pad Cf cf h hP hR hτ hS hi j
  have hg' := mul_le_mul_of_nonneg_left hrow (le_max_left 0 (Bs 0))
  unfold Pred.den
  apply max_eq_left
  calc
    _ ≤ gz 1 N * (2000 * Λ / gz 2 N +
        2 * (gz (-3) N + max 0 (Bs 0) * (2000 * Λ / gz 2 N))) := by
      apply mul_le_mul_of_nonneg_left _ (guard_gz_pos N hN 1).le
      linarith only [hb, hg, hg']
    _ ≤ 1 := by rw [hg₁, hg₂, hgneg]; exact hclip

/-- A positive multiplier supplies the needed row bound for both orientations. -/
theorem pth_mult_unclipped {F : Pred} {N : ℕ} (s : ℝ) (Z : Config N)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N)
    (hP : F.P.Ok) (hexp : Real.exp (max 1 Cf * scTau N) ≤ 2)
    (hf : 4 * scRf N ≤ 2 * scYf N) (hy : 4 * scRf N ≤ 2 * scYv N)
    (hu : 4 * scRf N ≤ 2 * scUv N) {A Λ : ℝ} {S : Finset (Fin N)}
    (hS : F.Coarse s Z A Λ S) {i j : Fin N} (hi : i ∈ S) (hj : j ∈ S)
    (hm : 0 < F.mult s Z i j)
    (hclip : let g := (N : ℝ) ^ (eta / 50)
      g * (2000 * Λ / g ^ 2 + 2 * ((g⁻¹) ^ 3 + max 0 (Bs 0) * (2000 * Λ / g ^ 2))) ≤ 1) :
    F.den s Z i j = 1 ∧ F.den s Z j i = 1 := by
  have hN : 1 ≤ N := by have := h.two; omega
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hR : 0 < scRf N := Real.rpow_pos_of_pos hn _
  have hτ : 0 < scTau N := Real.rpow_pos_of_pos hn _
  have hrow {l m : Fin N} (hl : l ∈ S)
      (hc : ∀ k ∈ (Finset.univ.erase l).erase m, gz 2 N * F.Lrow s Z l k < 2) :
      F.den s Z l m = 1 := by
    apply pth_den_of_row s Z P Bs T pad Cf cf h hP hS hl m _ hclip
    exact pth_sum_row hN (fun k _ => pth_Lrow_nonneg s Z hP h.ok.order hR hτ l k) hc
      (pth_min_row s Z P Bs T pad Cf cf h hP hexp hf hy hu hS hl m)
  refine ⟨hrow hi (fun k hk => (pth_mult_row hP hm hk).1), hrow hj ?_⟩
  intro k hk
  have hk' : k ∈ (Finset.univ.erase i).erase j := by
    rcases Finset.mem_erase.mp hk with ⟨hki, hk⟩
    have hkj := Finset.ne_of_mem_erase hk
    exact Finset.mem_erase.mpr ⟨hkj, Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩⟩
  exact (pth_mult_row hP hm hk').2

/-- On each path array, a positive pair multiplier forces both predictor denominators to be one. -/
theorem pth_unclipped (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (χ : ℝ → ℝ)
    (hP : P.Ok) (_hχ : RadialCutoff χ) :
    AlongPath P Bs T pad Cf cf χ fun F L Z _ _ _ _ _ _ _ S =>
      ∀ back, ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 0 < mu F L Z back i j →
        F.den (L.I.from' back) (Z (L.I.from' back)) i j = 1 ∧
        F.den (L.I.from' back) (Z (L.I.from' back)) j i = 1 := by
  intro c₀ Cl ml m₁ _hc₀
  refine ⟨0, 1, by norm_num, ?_⟩
  intro K _hK c' _hc'
  refine ⟨1, 0, 0, ?_⟩
  intro κ _hκ Ct _hCt mt _hmt c₁ C₁ m₂ _hc₁
  obtain ⟨Ne, he⟩ := pth_exp_small Cf
  obtain ⟨Ns, hs⟩ := pth_scale_small
  obtain ⟨Nc, hc⟩ := pth_clip_small C₁ m₂ Bs
  refine ⟨1, 1, by norm_num, by norm_num, 0, max Ne (max Ns Nc), ?_⟩
  intro F N L Z U S₀ S hN hsetup hdata back i hi j hj _hij hm
  obtain ⟨S', hsub, hcoarse⟩ := (hdata.tests back).coarse
  have h := hsetup back
  have hprof : F.P.Ok := h.prof ▸ hP
  obtain ⟨hf, hy, hu⟩ := hs N (by omega)
  exact pth_mult_unclipped _ _ P Bs T pad Cf cf h hprof (he N (by omega)) hf
    (by simpa only [scYv] using hy) (by simpa only [scUv] using hu) hcoarse
    (hsub hi) (hsub hj) hm (hc N (by omega))

#print axioms pth_den_of_row
#print axioms pth_mult_unclipped
#print axioms pth_unclipped

end ChaosF.Proofs
