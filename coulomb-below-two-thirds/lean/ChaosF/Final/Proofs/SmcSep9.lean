module

public import ChaosF.Final.Proofs.SmcSep1
public import ChaosF.Final.Proofs.SmcSep6
public import ChaosF.Final.Proofs.SmcSep7
public import ChaosF.Final.Proofs.SmcSep8

/-! # Part F, `smc_sep_compl`: the union bound and the constants.

`smc_sep_bound`: from the likelihood tail (constants `C, c`, as in `smc_MainResult`), the complement of `smc_sep` has
probability `<= C' e^{-c' p}`, `p = likelihoodScale N`, with `C', c'` uniform in `f` and `N >= 2`. -/

@[expose] public section

namespace ChaosF

open MeasureTheory InformationTheory Set Filter
open scoped ENNReal

/-- The polynomial in `N` of the union bound is dominated by `p^m`, `p = likelihoodScale N >= 1`. -/
lemma smc_poly (T : ℝ) (hT : 0 ≤ T) (p : ℝ) (hp : 1 ≤ p) (N : ℝ) (hN0 : 0 ≤ N) (V : ℝ)
    (hV : V = p ^ 2 + 8 * N ^ 2 * T) (m n2 n4 : ℕ) (hm : n2 + n4 + 2 ≤ m) (h2 : N ^ 2 ≤ p ^ n2)
    (h4 : N ^ 4 ≤ p ^ n4) :
    N ^ 2 * (2 * V * T + 1) ≤ (2 * T + 16 * T ^ 2 + 1) * p ^ m := by
  rw [hV]
  have hA : N ^ 2 * p ^ 2 ≤ p ^ m := by
    calc N ^ 2 * p ^ 2 ≤ p ^ n2 * p ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
      _ = p ^ (n2 + 2) := by ring
      _ ≤ p ^ m := pow_le_pow_right₀ hp (by omega)
  have hB : N ^ 2 ≤ p ^ m := h2.trans (pow_le_pow_right₀ hp (by omega))
  have hC : N ^ 4 ≤ p ^ m := h4.trans (pow_le_pow_right₀ hp (by omega))
  calc N ^ 2 * (2 * (p ^ 2 + 8 * N ^ 2 * T) * T + 1) = 2 * T * (N ^ 2 * p ^ 2) + 16 * T ^ 2 * N ^ 4 + N ^ 2 := by
        ring
    _ ≤ 2 * T * p ^ m + 16 * T ^ 2 * p ^ m + p ^ m :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left hA (by linarith))
          (mul_le_mul_of_nonneg_left hC (by positivity))) hB
    _ = (2 * T + 16 * T ^ 2 + 1) * p ^ m := by ring

/-- The union bound and the constants of `smc_sep_compl`, from the likelihood tail. -/
theorem smc_sep_bound (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (T pad C₀ c₀ : ℝ)
    (hT : 0 < T) (hC₀ : 0 < C₀) (hc₀ : 0 < c₀) (C c : ℝ) (hC' : 0 < C) (hc' : 0 < c)
    (hLik : ∀ f : ℝ → Phase → ℝ, ChaosData T pad C₀ c₀ f → ∀ N : ℕ, 2 ≤ N →
      DensityVersion ζ β f N ∧
        productLaw f 0 N (likelihoodBad ζ β T C f) ≤ ENNReal.ofReal (C * Real.exp (-c * likelihoodScale N))) :
    ∃ C' c' : ℝ, 0 < C' ∧ 0 < c' ∧ ∀ f : ℝ → Phase → ℝ, ChaosData T pad C₀ c₀ f → ∀ N : ℕ, 2 ≤ N →
      (productLaw f 0 N) (smc_sep (N := N) ζ β T)ᶜ ≤ ENNReal.ofReal (C' * Real.exp (-c' * likelihoodScale N)) := by
  obtain ⟨Cs, cs, hCs, hcs, hsp⟩ := smc_speed_tail T pad C₀ c₀ hC₀ hc₀
  obtain ⟨M, hM0, hMv⟩ := ChaosF.Proofs.vp_vel_lint c₀ hc₀
  obtain ⟨n1, hn1⟩ := smc_natpow 1
  obtain ⟨n2, hn2⟩ := smc_natpow 2
  obtain ⟨n4, hn4⟩ := smc_natpow 4
  have hcf : 0 < min 1 c := lt_min one_pos hc'
  have hcf1 : min 1 c ≤ 1 := min_le_left _ _
  have hcfc : min 1 c ≤ c := min_le_right _ _
  have hsp0 : (0 : ℝ) ≤ ChaosF.Proofs.sp_C0 := ChaosF.Proofs.sp_C0_nonneg
  have hQ0 : 0 ≤ 2 * T + 16 * T ^ 2 + 1 := by nlinarith [sq_nonneg T]
  have hD0 : 0 ≤ C₀ * M * (ChaosF.Proofs.sp_C0 * 8) :=
    mul_nonneg (mul_nonneg hC₀.le hM0) (mul_nonneg hsp0 (by norm_num))
  have hA0 : 0 ≤ Cs * (((n1.factorial : ℕ) : ℝ) * Real.exp ((2 + 0) ^ 2 / (4 * cs))) :=
    mul_nonneg hCs.le (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le)
  have hK0' : 0 ≤ (2 * T + 16 * T ^ 2 + 1) * (C₀ * M * (ChaosF.Proofs.sp_C0 * 8)) *
      (((n2 + n4 + 2).factorial : ℕ) : ℝ) * Real.exp ((2 + C) ^ 2 / (4 * 2)) :=
    mul_nonneg (mul_nonneg (mul_nonneg hQ0 hD0) (Nat.cast_nonneg _)) (Real.exp_pos _).le
  refine ⟨Cs * (((n1.factorial : ℕ) : ℝ) * Real.exp ((2 + 0) ^ 2 / (4 * cs))) + C +
      (2 * T + 16 * T ^ 2 + 1) * (C₀ * M * (ChaosF.Proofs.sp_C0 * 8)) *
        (((n2 + n4 + 2).factorial : ℕ) : ℝ) * Real.exp ((2 + C) ^ 2 / (4 * 2)) + 1,
    min 1 c, by linarith, hcf, fun f hf N hN => ?_⟩
  obtain ⟨hDV, hLB⟩ := hLik f hf N hN
  have hp1 : 1 ≤ likelihoodScale N := smc_p_one N hN
  have hp0 : 0 ≤ likelihoodScale N := by linarith
  have hr0 : 0 ≤ smc_r N := (Real.exp_pos _).le
  have hr_eq : smc_r N = Real.exp (-(likelihoodScale N) ^ 2) := rfl
  have hV : smc_V N T = likelihoodScale N ^ 2 + 8 * (N : ℝ) ^ 2 * T := rfl
  have hVpos : 0 < smc_V N T := by
    have h1 : 0 ≤ 8 * (N : ℝ) ^ 2 * T := mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hT.le
    have h2 : 1 ≤ likelihoodScale N ^ 2 := by nlinarith
    rw [hV]; linarith
  have hδ : 0 < smc_r N / (2 * smc_V N T) := div_pos (Real.exp_pos _) (by linarith)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hN0 : (0 : ℝ) ≤ N := by linarith
  -- speed event
  have hS := hsp f hf N (likelihoodScale N ^ 2) (sq_nonneg _)
  have hSp : (N : ℝ) * (Cs * Real.exp (-cs * likelihoodScale N ^ 2)) ≤
      Cs * (((n1.factorial : ℕ) : ℝ) * Real.exp ((2 + 0) ^ 2 / (4 * cs))) * Real.exp (-likelihoodScale N) := by
    have h1 : (N : ℝ) ≤ likelihoodScale N ^ n1 := by
      have := hn1 N hN
      simpa using this
    have hl := smc_lemA n1 0 cs hcs (likelihoodScale N) hp0
    rw [show (0 : ℝ) * likelihoodScale N - cs * likelihoodScale N ^ 2 = -cs * likelihoodScale N ^ 2 by ring] at hl
    calc (N : ℝ) * (Cs * Real.exp (-cs * likelihoodScale N ^ 2))
        ≤ likelihoodScale N ^ n1 * (Cs * Real.exp (-cs * likelihoodScale N ^ 2)) :=
          mul_le_mul_of_nonneg_right h1 (mul_nonneg hCs.le (Real.exp_pos _).le)
      _ = Cs * (likelihoodScale N ^ n1 * Real.exp (-cs * likelihoodScale N ^ 2)) := by ring
      _ ≤ Cs * (((n1.factorial : ℕ) : ℝ) * Real.exp ((2 + 0) ^ 2 / (4 * cs)) * Real.exp (-likelihoodScale N)) :=
          mul_le_mul_of_nonneg_left hl hCs.le
      _ = _ := by ring
  -- likelihood tail
  have hLe : C * Real.exp (-c * likelihoodScale N) ≤ C * Real.exp (-min 1 c * likelihoodScale N) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_right hcfc hp0])) hC'.le
  -- mesh events
  have hcard : (Finset.univ ×ˢ Finset.univ ×ˢ Finset.range (smc_K0 N T) : Finset (Fin N × Fin N × ℕ)).card =
      N * N * smc_K0 N T := by
    simp only [Finset.card_product, Finset.card_univ, Fintype.card_fin, Finset.card_range]
    ring
  have hBterm0 : 0 ≤ Real.exp (C * likelihoodScale N) *
      (C₀ * M * (ChaosF.Proofs.sp_C0 * (2 * smc_r N) ^ 3)) :=
    mul_nonneg (Real.exp_pos _).le
      (mul_nonneg (mul_nonneg hC₀.le hM0) (mul_nonneg hsp0 (pow_nonneg (by linarith) 3)))
  have hterm : ∀ x ∈ (Finset.univ ×ˢ Finset.univ ×ˢ Finset.range (smc_K0 N T) : Finset (Fin N × Fin N × ℕ)),
      productLaw f 0 N (smc_Amesh ζ β f C T x.1 x.2.1 x.2.2) ≤
        ENNReal.ofReal (Real.exp (C * likelihoodScale N) *
          (C₀ * M * (ChaosF.Proofs.sp_C0 * (2 * smc_r N) ^ 3))) := by
    rintro ⟨i, j, k⟩ hx
    simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_range, true_and] at hx
    by_cases hij : i = j
    · have hsub : smc_Amesh ζ β f C T i j k ⊆ ∅ := fun Z hZ => absurd hij hZ.1
      exact (measure_mono hsub).trans (by rw [measure_empty]; exact zero_le)
    have hk : k ≤ ⌊T / (smc_r N / (2 * smc_V N T))⌋₊ := by
      unfold smc_K0 at hx; omega
    have hs := smc_mesh_mem T _ hT.le hδ k hk
    have hpair := smc_pair_prob hf ζ hζ β hN hDV hs (C * likelihoodScale N) (smc_r N) M hr0 hM0 hMv i j hij
    refine le_trans (measure_mono ?_) (hpair.trans ?_)
    · intro Z hZ
      exact ⟨hZ.2.1, hZ.2.2.1, hZ.2.2.2⟩
    rw [ChaosF.Proofs.vp_vol_ball (0 : Pos) (2 * smc_r N) (by linarith)]
    rw [← ENNReal.ofReal_mul (mul_nonneg hC₀.le hM0), ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  have hUb : productLaw f 0 N (⋃ x ∈ (Finset.univ ×ˢ Finset.univ ×ˢ Finset.range (smc_K0 N T) : Finset (Fin N × Fin N × ℕ)),
      smc_Amesh ζ β f C T x.1 x.2.1 x.2.2) ≤
      ENNReal.ofReal (((N * N * smc_K0 N T : ℕ) : ℝ) * (Real.exp (C * likelihoodScale N) *
          (C₀ * M * (ChaosF.Proofs.sp_C0 * (2 * smc_r N) ^ 3)))) := by
    calc _ ≤ ∑ x ∈ (Finset.univ ×ˢ Finset.univ ×ˢ Finset.range (smc_K0 N T) : Finset (Fin N × Fin N × ℕ)),
            productLaw f 0 N (smc_Amesh ζ β f C T x.1 x.2.1 x.2.2) := measure_biUnion_finset_le _ _
      _ ≤ ∑ x ∈ (Finset.univ ×ˢ Finset.univ ×ˢ Finset.range (smc_K0 N T) : Finset (Fin N × Fin N × ℕ)),
            ENNReal.ofReal (Real.exp (C * likelihoodScale N) *
              (C₀ * M * (ChaosF.Proofs.sp_C0 * (2 * smc_r N) ^ 3))) := Finset.sum_le_sum (fun x hx => hterm x hx)
      _ = ((Finset.univ ×ˢ Finset.univ ×ˢ Finset.range (smc_K0 N T) : Finset (Fin N × Fin N × ℕ)).card : ENNReal) *
            ENNReal.ofReal (Real.exp (C * likelihoodScale N) *
              (C₀ * M * (ChaosF.Proofs.sp_C0 * (2 * smc_r N) ^ 3))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = _ := by
          rw [hcard, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  -- the real bound for the mesh
  have hK0 : (smc_K0 N T : ℝ) ≤ (2 * smc_V N T * T + 1) * Real.exp (likelihoodScale N ^ 2) := by
    have hfl := Nat.floor_le (div_nonneg hT.le hδ.le)
    have hTd : T / (smc_r N / (2 * smc_V N T)) = 2 * smc_V N T * T * Real.exp (likelihoodScale N ^ 2) := by
      rw [div_div_eq_mul_div, hr_eq, Real.exp_neg, div_inv_eq_mul]; ring
    have he1 : 1 ≤ Real.exp (likelihoodScale N ^ 2) := Real.one_le_exp (sq_nonneg _)
    have hVT : 0 ≤ smc_V N T * T := mul_nonneg hVpos.le hT.le
    calc (smc_K0 N T : ℝ) = (⌊T / (smc_r N / (2 * smc_V N T))⌋₊ : ℝ) + 1 := by unfold smc_K0; push_cast; ring
      _ ≤ T / (smc_r N / (2 * smc_V N T)) + 1 := by linarith
      _ = 2 * smc_V N T * T * Real.exp (likelihoodScale N ^ 2) + 1 := by rw [hTd]
      _ ≤ (2 * smc_V N T * T + 1) * Real.exp (likelihoodScale N ^ 2) := by nlinarith
  have hpoly := smc_poly T hT.le (likelihoodScale N) hp1 N hN0 (smc_V N T) hV (n2 + n4 + 2) n2 n4 le_rfl
    (hn2 N hN) (hn4 N hN)
  have hEq : Real.exp (likelihoodScale N ^ 2) * (Real.exp (C * likelihoodScale N) *
      (C₀ * M * (ChaosF.Proofs.sp_C0 * (2 * smc_r N) ^ 3))) =
      (C₀ * M * (ChaosF.Proofs.sp_C0 * 8)) * Real.exp (C * likelihoodScale N - 2 * likelihoodScale N ^ 2) := by
    have e1 : Real.exp (likelihoodScale N ^ 2) * Real.exp (C * likelihoodScale N) *
        (Real.exp (-(likelihoodScale N) ^ 2)) ^ 3 = Real.exp (C * likelihoodScale N - 2 * likelihoodScale N ^ 2) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      congr 1 <;> push_cast <;> ring
    rw [hr_eq, ← e1]
    ring
  have hl2 := smc_lemA (n2 + n4 + 2) C 2 (by norm_num) (likelihoodScale N) hp0
  have hmesh_real : ((N * N * smc_K0 N T : ℕ) : ℝ) * (Real.exp (C * likelihoodScale N) *
      (C₀ * M * (ChaosF.Proofs.sp_C0 * (2 * smc_r N) ^ 3))) ≤
      (2 * T + 16 * T ^ 2 + 1) * (C₀ * M * (ChaosF.Proofs.sp_C0 * 8)) *
        (((n2 + n4 + 2).factorial : ℕ) : ℝ) * Real.exp ((2 + C) ^ 2 / (4 * 2)) * Real.exp (-likelihoodScale N) := by
    have hNN : 0 ≤ (N : ℝ) * N := mul_nonneg hN0 hN0
    calc ((N * N * smc_K0 N T : ℕ) : ℝ) * (Real.exp (C * likelihoodScale N) *
          (C₀ * M * (ChaosF.Proofs.sp_C0 * (2 * smc_r N) ^ 3)))
        = ((N : ℝ) * N * (smc_K0 N T : ℝ)) * (Real.exp (C * likelihoodScale N) *
          (C₀ * M * (ChaosF.Proofs.sp_C0 * (2 * smc_r N) ^ 3))) := by push_cast; ring
      _ ≤ ((N : ℝ) * N * ((2 * smc_V N T * T + 1) * Real.exp (likelihoodScale N ^ 2))) * (Real.exp (C * likelihoodScale N) *
          (C₀ * M * (ChaosF.Proofs.sp_C0 * (2 * smc_r N) ^ 3))) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK0 hNN) hBterm0
      _ = (N ^ 2 * (2 * smc_V N T * T + 1)) * (Real.exp (likelihoodScale N ^ 2) * (Real.exp (C * likelihoodScale N) *
          (C₀ * M * (ChaosF.Proofs.sp_C0 * (2 * smc_r N) ^ 3)))) := by ring
      _ = (N ^ 2 * (2 * smc_V N T * T + 1)) * ((C₀ * M * (ChaosF.Proofs.sp_C0 * 8)) *
          Real.exp (C * likelihoodScale N - 2 * likelihoodScale N ^ 2)) := by rw [hEq]
      _ ≤ ((2 * T + 16 * T ^ 2 + 1) * likelihoodScale N ^ (n2 + n4 + 2)) *
          ((C₀ * M * (ChaosF.Proofs.sp_C0 * 8)) * Real.exp (C * likelihoodScale N - 2 * likelihoodScale N ^ 2)) :=
          mul_le_mul_of_nonneg_right hpoly (mul_nonneg hD0 (Real.exp_pos _).le)
      _ = (2 * T + 16 * T ^ 2 + 1) * (C₀ * M * (ChaosF.Proofs.sp_C0 * 8)) *
          (likelihoodScale N ^ (n2 + n4 + 2) * Real.exp (C * likelihoodScale N - 2 * likelihoodScale N ^ 2)) := by ring
      _ ≤ (2 * T + 16 * T ^ 2 + 1) * (C₀ * M * (ChaosF.Proofs.sp_C0 * 8)) *
          ((((n2 + n4 + 2).factorial : ℕ) : ℝ) * Real.exp ((2 + C) ^ 2 / (4 * 2)) * Real.exp (-likelihoodScale N)) :=
          mul_le_mul_of_nonneg_left hl2 (mul_nonneg hQ0 hD0)
      _ = _ := by ring
  -- assemble
  have hcov : productLaw f 0 N (smc_sep (N := N) ζ β T)ᶜ ≤
      productLaw f 0 N (goodInitial ζ β)ᶜ + productLaw f 0 N {Z : Config N | ∃ i, likelihoodScale N ^ 2 < ‖(Z i).2‖} +
        productLaw f 0 N (likelihoodBad ζ β T C f) + productLaw f 0 N (⋃ x ∈ (Finset.univ ×ˢ Finset.univ ×ˢ Finset.range (smc_K0 N T) : Finset (Fin N × Fin N × ℕ)),
          smc_Amesh ζ β f C T x.1 x.2.1 x.2.2) :=
    (measure_mono (smc_sep_subset ζ hζ β hβ T hT N hN f C)).trans
      ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
        (add_le_add (measure_union_le _ _) le_rfl)) le_rfl))
  rw [smc_good_null ζ hζ β hβ hf N hN, zero_add] at hcov
  have hS' := hS.trans (ENNReal.ofReal_le_ofReal hSp)
  have hL' := hLB.trans (ENNReal.ofReal_le_ofReal hLe)
  have hU' := hUb.trans (ENNReal.ofReal_le_ofReal (hmesh_real.trans le_rfl))
  have hEp : Real.exp (-likelihoodScale N) ≤ Real.exp (-min 1 c * likelihoodScale N) :=
    Real.exp_le_exp.2 (by nlinarith)
  have hE := Real.exp_pos (-min 1 c * likelihoodScale N)
  refine hcov.trans ((add_le_add (add_le_add hS' hL') hU').trans ?_)
  have n1' : 0 ≤ Cs * (((n1.factorial : ℕ) : ℝ) * Real.exp ((2 + 0) ^ 2 / (4 * cs))) * Real.exp (-likelihoodScale N) :=
    mul_nonneg hA0 (Real.exp_pos _).le
  have n2' : 0 ≤ C * Real.exp (-min 1 c * likelihoodScale N) := mul_nonneg hC'.le hE.le
  have n3' : 0 ≤ (2 * T + 16 * T ^ 2 + 1) * (C₀ * M * (ChaosF.Proofs.sp_C0 * 8)) *
      (((n2 + n4 + 2).factorial : ℕ) : ℝ) * Real.exp ((2 + C) ^ 2 / (4 * 2)) * Real.exp (-likelihoodScale N) :=
    mul_nonneg hK0' (Real.exp_pos _).le
  rw [← ENNReal.ofReal_add n1' n2', ← ENNReal.ofReal_add (add_nonneg n1' n2') n3']
  apply ENNReal.ofReal_le_ofReal
  nlinarith [mul_le_mul_of_nonneg_left hEp hA0, mul_le_mul_of_nonneg_left hEp hK0', hE]

end ChaosF
