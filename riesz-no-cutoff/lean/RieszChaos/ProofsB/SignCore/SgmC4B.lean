module

public import RieszChaos.ProofsB.SignCore.SgmC4A
public import RieszChaos.ProofsB.S4.S4Aux

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory Metric
open scoped ENNReal

/-- The change of variables in the varied marks, for one fixed background. -/
theorem sgmc4_norm_le (D : CutTrial) (hpos : ∀ N s z, 1 ≤ N → s ∈ Icc 0 D.T → 0 < D.F N s z)
    {r N₀ : ℕ} (p : SgmPar D r N₀) (n : ℕ) (κ δ₀ C : ℝ) (m : ℕ)
    (hloc : ∀ q : SgmPar D r N₀, SgmcMult D q.blocks →
      ‖∫ x, sgmcX D n q.blocks q.s q.u (sgmZ q x) * Real.exp (sgmL q x)‖ₑ ≤
        ∫⁻ x, (sgmcMain D κ δ₀ C m n q.blocks q.s q.u (sgmZ q x) +
            sgmcRest D δ₀ C n q.blocks q.s q.u (sgmZ q x)) *
          ENNReal.ofReal (Real.exp (sgmL q x)))
    (hmult : SgmcMult D p.blocks)
    (hint : Integrable (sgmcX D n p.blocks p.s p.u) (productLaw (D.F p.N) p.s p.N))
    (hmeas : Measurable (sgmcMain D κ δ₀ C m n p.blocks p.s p.u +
      sgmcRest D δ₀ C n p.blocks p.s p.u)) :
    ‖∫ Z, sgmcX D n p.blocks p.s p.u Z ∂productLaw (D.F p.N) p.s p.N‖ₑ ≤
      ∫⁻ Z, (sgmcMain D κ δ₀ C m n p.blocks p.s p.u + sgmcRest D δ₀ C n p.blocks p.s p.u) Z
        ∂productLaw (D.F p.N) p.s p.N := by
  rw [sgm_fubini hpos p hint]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  refine (lintegral_mono fun Z => hloc { p with Z := Z } hmult).trans ?_
  exact (sgm_tonelli hpos p hmeas).symm.le

/-- The main part: the forest bound, with the constants of the multipliers and the gains. -/
theorem sgmc4_main_bound (D : CutTrial) {N r n : ℕ} (hN : 1 ≤ N) (blocks : Fin r → SignBlock N)
    (s : ℝ) (u : Fin r → ℝ) (κ δ₀ C : ℝ) (m : ℕ) (K η₀ η : ℝ) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hη : η = η₀ + η₀) (hκr : κ * (r : ℝ) ≤ η₀) (hb : 0 < signBPrime D.row N)
    (hH : 0 < signH D.row N)
    (hT0 : 0 ≤ (signRstar D.row N ^ (2 + (D.row.d : ℝ)) / signH D.row N) ^ r *
      signM D.row N ^ signTripleCount blocks)
    (hF : ∫⁻ Z, (sgmcSet D κ δ₀ blocks s).indicator (fun Z => ENNReal.ofReal
        (sgmcT blocks Z * sgmcV D n blocks s u Z * sgmcP D κ m blocks s Z))
          Z ∂productLaw (D.F N) s N ≤
      ENNReal.ofReal (K * (N : ℝ) ^ η₀ * (signRstar D.row N ^ (2 + (D.row.d : ℝ)) *
        (signBPrime D.row N / signH D.row N)) ^ r * signM D.row N ^ signTripleCount blocks)) :
    ∫⁻ Z, sgmcMain D κ δ₀ C m n blocks s u Z ∂productLaw (D.F N) s N ≤
      ENNReal.ofReal (C * K * (N : ℝ) ^ η * ((signRstar D.row N ^ (2 + (D.row.d : ℝ)) /
        signH D.row N) ^ r * signM D.row N ^ signTripleCount blocks)) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hb' := hb.ne'
  have hH' := hH.ne'
  set c : ℝ := C * (signBPrime D.row N)⁻¹ ^ r * ((N : ℝ) ^ κ) ^ r with hc
  have hc0 : 0 ≤ c := by
    rw [hc]
    exact mul_nonneg (mul_nonneg hC (pow_nonneg (inv_nonneg.2 hb.le) r))
      (pow_nonneg (Real.rpow_nonneg hNpos.le _) r)
  have hpt : ∀ Z, sgmcMain D κ δ₀ C m n blocks s u Z = ENNReal.ofReal c *
      (sgmcSet D κ δ₀ blocks s).indicator (fun Z => ENNReal.ofReal
        (sgmcT blocks Z * sgmcV D n blocks s u Z * sgmcP D κ m blocks s Z)) Z := by
    intro Z
    unfold sgmcMain
    by_cases hZ : Z ∈ sgmcSet D κ δ₀ blocks s
    · rw [Set.indicator_of_mem hZ, Set.indicator_of_mem hZ, hc, ENNReal.ofReal_mul]
      rw [← hc]
      exact hc0
    · rw [Set.indicator_of_notMem hZ, Set.indicator_of_notMem hZ, mul_zero]
  have hNκ : ((N : ℝ) ^ κ) ^ r = (N : ℝ) ^ (κ * r) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
  have hNle : ((N : ℝ) ^ κ) ^ r * (N : ℝ) ^ η₀ ≤ (N : ℝ) ^ η := by
    rw [hNκ, ← Real.rpow_add hNpos, hη]
    apply Real.rpow_le_rpow_of_exponent_le hN1
    linarith
  have hrate : ((signBPrime D.row N)⁻¹) ^ r * (signRstar D.row N ^ (2 + (D.row.d : ℝ)) *
      (signBPrime D.row N / signH D.row N)) ^ r =
      (signRstar D.row N ^ (2 + (D.row.d : ℝ)) / signH D.row N) ^ r := by
    rw [← mul_pow]
    congr 1
    field_simp
  have hreal : c * (K * (N : ℝ) ^ η₀ * (signRstar D.row N ^ (2 + (D.row.d : ℝ)) *
      (signBPrime D.row N / signH D.row N)) ^ r * signM D.row N ^ signTripleCount blocks) ≤
      C * K * (N : ℝ) ^ η * ((signRstar D.row N ^ (2 + (D.row.d : ℝ)) /
        signH D.row N) ^ r * signM D.row N ^ signTripleCount blocks) := by
    calc c * (K * (N : ℝ) ^ η₀ * (signRstar D.row N ^ (2 + (D.row.d : ℝ)) *
          (signBPrime D.row N / signH D.row N)) ^ r * signM D.row N ^ signTripleCount blocks)
        = (C * K * (((N : ℝ) ^ κ) ^ r * (N : ℝ) ^ η₀)) *
            (((signBPrime D.row N)⁻¹) ^ r * (signRstar D.row N ^ (2 + (D.row.d : ℝ)) *
              (signBPrime D.row N / signH D.row N)) ^ r) *
            signM D.row N ^ signTripleCount blocks := by
          rw [hc]; ring
      _ = (C * K * (((N : ℝ) ^ κ) ^ r * (N : ℝ) ^ η₀)) *
            ((signRstar D.row N ^ (2 + (D.row.d : ℝ)) / signH D.row N) ^ r) *
            signM D.row N ^ signTripleCount blocks := by rw [hrate]
      _ = (C * K * (((N : ℝ) ^ κ) ^ r * (N : ℝ) ^ η₀)) *
            ((signRstar D.row N ^ (2 + (D.row.d : ℝ)) / signH D.row N) ^ r *
              signM D.row N ^ signTripleCount blocks) := by ring
      _ ≤ (C * K * (N : ℝ) ^ η) * ((signRstar D.row N ^ (2 + (D.row.d : ℝ)) /
            signH D.row N) ^ r * signM D.row N ^ signTripleCount blocks) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hNle (mul_nonneg hC hK)) hT0
      _ = C * K * (N : ℝ) ^ η * ((signRstar D.row N ^ (2 + (D.row.d : ℝ)) /
            signH D.row N) ^ r * signM D.row N ^ signTripleCount blocks) := by ring
  calc ∫⁻ Z, sgmcMain D κ δ₀ C m n blocks s u Z ∂productLaw (D.F N) s N
      = ∫⁻ Z, ENNReal.ofReal c * (sgmcSet D κ δ₀ blocks s).indicator (fun Z => ENNReal.ofReal
          (sgmcT blocks Z * sgmcV D n blocks s u Z * sgmcP D κ m blocks s Z)) Z
          ∂productLaw (D.F N) s N := lintegral_congr fun Z => hpt Z
    _ = ENNReal.ofReal c * ∫⁻ Z, (sgmcSet D κ δ₀ blocks s).indicator (fun Z => ENNReal.ofReal
          (sgmcT blocks Z * sgmcV D n blocks s u Z * sgmcP D κ m blocks s Z)) Z
          ∂productLaw (D.F N) s N := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal c * ENNReal.ofReal (K * (N : ℝ) ^ η₀ * (signRstar D.row N ^
          (2 + (D.row.d : ℝ)) * (signBPrime D.row N / signH D.row N)) ^ r *
            signM D.row N ^ signTripleCount blocks) := by gcongr
    _ = ENNReal.ofReal (c * (K * (N : ℝ) ^ η₀ * (signRstar D.row N ^ (2 + (D.row.d : ℝ)) *
          (signBPrime D.row N / signH D.row N)) ^ r * signM D.row N ^ signTripleCount blocks)) :=
          (ENNReal.ofReal_mul hc0).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hreal

/-- The negligible part, from the bound outside the strict good set. -/
theorem sgmc4_rest_le (D : CutTrial) {N r n : ℕ} (hN : 1 ≤ N) (blocks : Fin r → SignBlock N)
    (s : ℝ) (u : Fin r → ℝ) (δ₀ C A : ℝ) (hC : 0 ≤ C)
    (hint : Integrable (sgmcX D n blocks s u) (productLaw (D.F N) s N))
    (hgood : MeasurableSet (sgmGood D N s δ₀))
    (hb1 : ∫ Z in (sgmGood D N s δ₀)ᶜ, |sgmcX D n blocks s u Z| ∂productLaw (D.F N) s N ≤
      (N : ℝ) ^ (-A))
    (hb2 : productLaw (D.F N) s N (sgmGood D N s δ₀)ᶜ ≤ ENNReal.ofReal ((N : ℝ) ^ (-A))) :
    ∫⁻ Z, sgmcRest D δ₀ C n blocks s u Z ∂productLaw (D.F N) s N ≤
      ENNReal.ofReal (C * (N : ℝ) ^ C * (N : ℝ) ^ (-A) + (N : ℝ) ^ (-A)) := by
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hA0 : 0 ≤ (N : ℝ) ^ (-A) := Real.rpow_nonneg hN0 _
  have hc0 : 0 ≤ C * (N : ℝ) ^ C := mul_nonneg hC (Real.rpow_nonneg hN0 _)
  have hI : Integrable (fun Z => |sgmcX D n blocks s u Z|)
      ((productLaw (D.F N) s N).restrict (sgmGood D N s δ₀)ᶜ) :=
    (hint.abs).integrableOn
  unfold sgmcRest
  rw [lintegral_indicator hgood.compl, lintegral_add_left measurable_const, setLIntegral_const,
    ← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun Z => abs_nonneg _)]
  calc ENNReal.ofReal (C * (N : ℝ) ^ C) * productLaw (D.F N) s N (sgmGood D N s δ₀)ᶜ +
        ENNReal.ofReal (∫ Z in (sgmGood D N s δ₀)ᶜ, |sgmcX D n blocks s u Z| ∂productLaw (D.F N) s N)
      ≤ ENNReal.ofReal (C * (N : ℝ) ^ C) * ENNReal.ofReal ((N : ℝ) ^ (-A)) +
          ENNReal.ofReal ((N : ℝ) ^ (-A)) :=
        add_le_add (by gcongr) (ENNReal.ofReal_le_ofReal hb1)
    _ = ENNReal.ofReal (C * (N : ℝ) ^ C * (N : ℝ) ^ (-A) + (N : ℝ) ^ (-A)) := by
        rw [← ENNReal.ofReal_mul hc0, ← ENNReal.ofReal_add (mul_nonneg hc0 hA0) hA0]

end RieszChaos.ProofsB
