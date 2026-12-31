module

public import RieszChaos.ProofsB.SignCore.SgmC4B

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory Metric
open scoped ENNReal

/-- The bound for one background `N`: main part plus negligible part. -/
theorem sgmc4_per_N (D : CutTrial) (hpos : ∀ N s z, 1 ≤ N → s ∈ Icc 0 D.T → 0 < D.F N s z)
    {r N₀ n N : ℕ} (hN₀ : N₀ ≤ N) (hN : 1 ≤ N) (η η₀ κ δ₀ C K P : ℝ) (m : ℕ)
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hη : η = η₀ + η₀) (hκr : κ * (r : ℝ) ≤ η₀) (hη0 : 0 < η)
    (hP0 : 0 ≤ P)
    (s : ℝ) (hs : s ∈ Icc 0 D.T) (blocks : Fin r → SignBlock N) (hdisj : SignBlocksDisjoint blocks)
    (hmult : SgmcMult D blocks) (u : Fin r → ℝ) (hu : ∀ e, u e ∈ Icc 0 (signH D.row N))
    (hloc : ∀ q : SgmPar D r N₀, SgmcMult D q.blocks →
      ‖∫ x, sgmcX D n q.blocks q.s q.u (sgmZ q x) * Real.exp (sgmL q x)‖ₑ ≤
        ∫⁻ x, (sgmcMain D κ δ₀ C m n q.blocks q.s q.u (sgmZ q x) +
            sgmcRest D δ₀ C n q.blocks q.s q.u (sgmZ q x)) *
          ENNReal.ofReal (Real.exp (sgmL q x)))
    (hF : ∫⁻ Z, (sgmcSet D κ δ₀ blocks s).indicator (fun Z => ENNReal.ofReal
        (sgmcT blocks Z * sgmcV D n blocks s u Z * sgmcP D κ m blocks s Z))
          Z ∂productLaw (D.F N) s N ≤
      ENNReal.ofReal (K * (N : ℝ) ^ η₀ * (signRstar D.row N ^ (2 + (D.row.d : ℝ)) *
        (signBPrime D.row N / signH D.row N)) ^ r * signM D.row N ^ signTripleCount blocks))
    (hint : Integrable (sgmcX D n blocks s u) (productLaw (D.F N) s N))
    (hb1 : ∫ Z in (sgmGood D N s δ₀)ᶜ, |sgmcX D n blocks s u Z| ∂productLaw (D.F N) s N ≤
      (N : ℝ) ^ (-(P + 1 + C)))
    (hb2 : productLaw (D.F N) s N (sgmGood D N s δ₀)ᶜ ≤
      ENNReal.ofReal ((N : ℝ) ^ (-(P + 1 + C))))
    (hP : (N : ℝ) ^ (-P) ≤ (signRstar D.row N ^ (2 + (D.row.d : ℝ)) / signH D.row N) ^ r *
      signM D.row N ^ signTripleCount blocks) :
    ‖∫ Z, sgmcX D n blocks s u Z ∂productLaw (D.F N) s N‖ₑ ≤
      ENNReal.ofReal ((C * K + (C + 1)) * (N : ℝ) ^ η *
        ((signRstar D.row N ^ (2 + (D.row.d : ℝ)) / signH D.row N) ^ r *
          signM D.row N ^ signTripleCount blocks)) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hN0 : (0 : ℝ) ≤ N := hNpos.le
  set T : ℝ := (signRstar D.row N ^ (2 + (D.row.d : ℝ)) / signH D.row N) ^ r *
      signM D.row N ^ signTripleCount blocks with hTdef
  have hT0 : 0 ≤ T := le_trans (Real.rpow_nonneg hN0 _) hP
  have hη0' : 0 ≤ η := hη0.le
  let p : SgmPar D r N₀ :=
    { N := N, hN := ⟨hN₀, hN⟩, s := s, hs := hs, blocks := blocks, disj := hdisj, u := u,
      hu := hu, Z := fun _ => 0 }
  obtain ⟨hMeas, hGood⟩ := sgmc_meas D hN n hs blocks hmult u κ δ₀ C m
  have hRmeas := sgmc4_rest_meas D n hN blocks hmult.1 s u δ₀ C hGood
  have hmeas : Measurable (sgmcMain D κ δ₀ C m n blocks s u +
      sgmcRest D δ₀ C n blocks s u) := hMeas.add hRmeas
  have h1 := sgmc4_norm_le D hpos p n κ δ₀ C m hloc hmult hint hmeas
  simp only [Pi.add_apply] at h1
  rw [lintegral_add_left hMeas] at h1
  have hMain := sgmc4_main_bound D hN blocks s u κ δ₀ C m K η₀ η hC hK hη hκr
    (signBPrime_pos' D.row hN) (signH_pos' D.row hN) hT0 hF
  have hRest := sgmc4_rest_le D hN blocks s u δ₀ C (P + 1 + C) hC hint hGood hb1 hb2
  have hA1 : (N : ℝ) ^ C * (N : ℝ) ^ (-(P + 1 + C)) = (N : ℝ) ^ (-(P + 1)) := by
    rw [← Real.rpow_add hNpos]
    congr 1
    ring
  have hA2 : (N : ℝ) ^ (-(P + 1 + C)) ≤ (N : ℝ) ^ (-(P + 1)) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hA3 : (N : ℝ) ^ (-(P + 1)) ≤ (N : ℝ) ^ (-P) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hA4 : (N : ℝ) ^ (-P) ≤ (N : ℝ) ^ η * T :=
    le_trans hP (le_mul_of_one_le_left hT0 (Real.one_le_rpow hN1 hη0'))
  have hrest_alg : C * (N : ℝ) ^ C * (N : ℝ) ^ (-(P + 1 + C)) + (N : ℝ) ^ (-(P + 1 + C)) ≤
      (C + 1) * ((N : ℝ) ^ η * T) := by
    have e1 : C * (N : ℝ) ^ C * (N : ℝ) ^ (-(P + 1 + C)) = C * (N : ℝ) ^ (-(P + 1)) := by
      rw [mul_assoc, hA1]
    rw [e1]
    have hC1 : C * (N : ℝ) ^ (-(P + 1)) ≤ C * (N : ℝ) ^ (-(P + 1)) := le_rfl
    have hfin : (N : ℝ) ^ (-(P + 1)) ≤ (N : ℝ) ^ η * T := hA3.trans hA4
    nlinarith
  have hCK : 0 ≤ C * K := mul_nonneg hC hK
  have hNη : 0 ≤ (N : ℝ) ^ η := Real.rpow_nonneg hN0 _
  have hmainnn : 0 ≤ C * K * (N : ℝ) ^ η * T := mul_nonneg (mul_nonneg hCK hNη) hT0
  have hrestnn : 0 ≤ C * (N : ℝ) ^ C * (N : ℝ) ^ (-(P + 1 + C)) + (N : ℝ) ^ (-(P + 1 + C)) :=
    add_nonneg (mul_nonneg (mul_nonneg hC (Real.rpow_nonneg hN0 _))
      (Real.rpow_nonneg hN0 _)) (Real.rpow_nonneg hN0 _)
  calc ‖∫ Z, sgmcX D n blocks s u Z ∂productLaw (D.F N) s N‖ₑ
      ≤ ∫⁻ Z, sgmcMain D κ δ₀ C m n blocks s u Z ∂productLaw (D.F N) s N +
          ∫⁻ Z, sgmcRest D δ₀ C n blocks s u Z ∂productLaw (D.F N) s N := h1
    _ ≤ ENNReal.ofReal (C * K * (N : ℝ) ^ η * T) +
          ENNReal.ofReal (C * (N : ℝ) ^ C * (N : ℝ) ^ (-(P + 1 + C)) +
            (N : ℝ) ^ (-(P + 1 + C))) := add_le_add hMain hRest
    _ = ENNReal.ofReal (C * K * (N : ℝ) ^ η * T +
          (C * (N : ℝ) ^ C * (N : ℝ) ^ (-(P + 1 + C)) + (N : ℝ) ^ (-(P + 1 + C)))) :=
          (ENNReal.ofReal_add hmainnn hrestnn).symm
    _ ≤ ENNReal.ofReal (C * K * (N : ℝ) ^ η * T + (C + 1) * ((N : ℝ) ^ η * T)) :=
          ENNReal.ofReal_le_ofReal (by linarith [hrest_alg])
    _ = ENNReal.ofReal ((C * K + (C + 1)) * (N : ℝ) ^ η * T) := by
          congr 1
          ring

end RieszChaos.ProofsB
