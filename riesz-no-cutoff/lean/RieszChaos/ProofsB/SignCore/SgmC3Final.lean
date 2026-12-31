module

public import RieszChaos.ProofsB.SignCore.SgmC3Hyp
public import RieszChaos.ProofsB.SignCore.SgmC3Price
public import RieszChaos.ProofsB.SignCore.SgmC3Arith
public import RieszChaos.ProofsB.SignCore.SgmC3Cost
public import RieszChaos.ProofsB.SignCore.SgmInputs
public import RieszChaos.ProofsB.SignCore.Sgt4CMain
public import RieszChaos.ProofsB.SignCore.Sgt4CMarks

/-! # The integral of the main part (C3), from the price, the count, the arithmetic,
the seed cost and the forest estimate -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory Metric
open scoped ENNReal

/-- The marks are monotone in the level `δ`. -/
theorem sgmc3f_marks_mono (D : CutTrial) (s : ℝ) {N : ℕ} (hN : 1 ≤ N) {δ₀ δ : ℝ}
    (h : δ₀ ≤ δ) {Z : Config N} (hZ : Z ∈ cut_tri_good_marks D s N δ₀) :
    Z ∈ cut_tri_good_marks D s N δ := by
  unfold cut_tri_good_marks at hZ ⊢
  refine ⟨hZ.1, fun i => lt_of_lt_of_le (hZ.2 i) ?_⟩
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) h

/-- The power of a constant is a power of `N`, for a `Nat` exponent. -/
theorem sgmc3f_four_pow (k : ℕ) : (4 : ℝ≥0∞) ^ k = ENNReal.ofReal ((4 : ℝ) ^ k) := by
  rw [ENNReal.ofReal_pow (by norm_num)]
  norm_num

/-- The forest exponent: `κ r + 2 r η' ≤ η` for the chosen `κ`, `η'`. -/
theorem sgmc3f_exponent (r : ℕ) {η η' κ : ℝ} (hη : 0 < η) (hκη : κ ≤ η')
    (hη'le : η' ≤ η / (8 * ((r : ℝ) + 1))) (hκ0 : 0 ≤ κ) :
    κ * (r : ℝ) + 2 * (r : ℝ) * η' ≤ η := by
  have hr1 : (0 : ℝ) < 8 * ((r : ℝ) + 1) := by positivity
  have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hq0 : 0 ≤ η / (8 * ((r : ℝ) + 1)) := div_nonneg hη.le hr1.le
  have hq_eq : η / (8 * ((r : ℝ) + 1)) * (8 * ((r : ℝ) + 1)) = η :=
    div_mul_cancel₀ η hr1.ne'
  have h1 : κ * (r : ℝ) ≤ η / (8 * ((r : ℝ) + 1)) * (r : ℝ) :=
    mul_le_mul_of_nonneg_right (hκη.trans hη'le) hr0
  have h2 : 2 * (r : ℝ) * η' ≤ 2 * (r : ℝ) * (η / (8 * ((r : ℝ) + 1))) :=
    mul_le_mul_of_nonneg_left hη'le (by positivity)
  have h3 : 3 * (r : ℝ) * (η / (8 * ((r : ℝ) + 1))) ≤ η := by
    nlinarith [mul_nonneg hr0 hq0]
  nlinarith

/-- The real inequality of the final bound, with the powers of `N` combined. -/
theorem sgmc3f_real (cC c4 Q0 Nn κ η' η q R M : ℝ) (r T : ℕ) (hNn : 1 ≤ Nn)
    (hκ : 0 ≤ κ) (hexp : κ * (r : ℝ) + 2 * (r : ℝ) * η' ≤ η)
    (hcC : 0 ≤ cC) (hQ0 : 0 ≤ Q0) (hc4 : 0 ≤ c4) (hq : 0 ≤ q) (hR : 0 ≤ R) (hM : 0 ≤ M) :
    cC * Q0 * (c4 * Nn ^ (2 * (r : ℝ) * η') * R ^ r * M ^ T) * (Nn ^ κ * q) ^ r ≤
      cC * Q0 * c4 * Nn ^ η * (R * q) ^ r * M ^ T := by
  have hNpos : 0 < Nn := by linarith
  have hpow : (Nn ^ κ) ^ r * Nn ^ (2 * (r : ℝ) * η') ≤ Nn ^ η := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le, ← Real.rpow_add hNpos]
    exact Real.rpow_le_rpow_of_exponent_le hNn hexp
  have hY : 0 ≤ cC * Q0 * c4 * R ^ r * M ^ T * q ^ r :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hcC hQ0) hc4)
      (pow_nonneg hR r)) (pow_nonneg hM T)) (pow_nonneg hq r)
  calc cC * Q0 * (c4 * Nn ^ (2 * (r : ℝ) * η') * R ^ r * M ^ T) * (Nn ^ κ * q) ^ r
      = (cC * Q0 * c4 * R ^ r * M ^ T * q ^ r) * ((Nn ^ κ) ^ r * Nn ^ (2 * (r : ℝ) * η')) := by
        ring
    _ ≤ (cC * Q0 * c4 * R ^ r * M ^ T * q ^ r) * Nn ^ η := mul_le_mul_of_nonneg_left hpow hY
    _ = cC * Q0 * c4 * Nn ^ η * (R * q) ^ r * M ^ T := by ring

/-- C3. The integral of the main part: forests, visits, potentials and links. -/
theorem sgmc_forest (D : CutTrial) (he : sgm_envelope D) {r : ℕ} (hr : r ≤ 64) {η : ℝ}
    (hη : 0 < η) : ∃ κ₂ : ℝ, 0 < κ₂ ∧ ∀ κ ∈ Ioc 0 κ₂, ∀ m : ℕ, ∃ δ₁ : ℝ, 0 < δ₁ ∧
    ∃ K : ℝ, 0 ≤ K ∧ ∀ δ₀ ∈ Ioc 0 δ₁, ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T, ∀ n : ℕ, 0 < n →
      ∀ blocks : Fin r → SignBlock N, SignBlocksDisjoint blocks → SgmcMult D blocks →
      ∀ u : Fin r → ℝ, (∀ e, u e ∈ Icc 0 (signH D.row N)) →
        (∫⁻ Z in sgmcSet D κ δ₀ blocks s, ENNReal.ofReal
            (sgmcT blocks Z * sgmcV D n blocks s u Z * sgmcP D κ m blocks s Z)
              ∂productLaw (D.F N) s N) ≤
          ENNReal.ofReal (K * (N : ℝ) ^ η * (signRstar D.row N ^ (2 + (D.row.d : ℝ)) *
            (signBPrime D.row N / signH D.row N)) ^ r * signM D.row N ^ signTripleCount blocks) := by
  obtain ⟨ν, c₀, hνfin, hc₀, hν, hμ⟩ := he
  haveI := hνfin
  obtain ⟨θ, hθ, harith⟩ := sgmc3_arith D.row D.hrow
  have hr1 : (0 : ℝ) < 8 * ((r : ℝ) + 1) := by positivity
  have hq0 : 0 < η / (8 * ((r : ℝ) + 1)) := div_pos hη hr1
  obtain ⟨η', hη'def⟩ : ∃ η' : ℝ, η' = min θ (η / (8 * ((r : ℝ) + 1))) := ⟨_, rfl⟩
  have hη'pos : 0 < η' := hη'def ▸ lt_min hθ hq0
  have hη'le : η' ≤ η / (8 * ((r : ℝ) + 1)) := hη'def ▸ min_le_right _ _
  have hη'θ : η' ≤ θ := hη'def ▸ min_le_left _ _
  obtain ⟨δ, hδ, _hδη, A4, hA4, hforest⟩ := sgt_forest D ν c₀ hc₀ hν hμ hη'pos
  obtain ⟨C4, hC4, hseed⟩ := sgmc3_seed_cost D r A4 hA4
  refine ⟨η', hη'pos, ?_⟩
  intro κ hκ m
  obtain ⟨hκ0, hκη⟩ := hκ
  have hκθ : κ ≤ θ := hκη.trans hη'θ
  obtain ⟨K₀, C, hCne, hprice⟩ := sgmc3_price r m
  obtain ⟨m', hm'⟩ : ∃ m' : ℕ, m' = K₀ + 2 * r := ⟨_, rfl⟩
  obtain ⟨Kc, hKc⟩ : ∃ Kc : ℝ, Kc = 2 * (4 : ℝ) ^ (3 * (m' + 1)) * A4.toReal := ⟨_, rfl⟩
  have hKc0 : 0 ≤ Kc := by
    rw [hKc]
    exact mul_nonneg (by positivity) ENNReal.toReal_nonneg
  have hm'K : K₀ + 2 * r ≤ m' := le_of_eq hm'.symm
  refine ⟨δ, hδ, C.toReal * (4 : ℝ) ^ (3 * (m' + 1) * (2 * r)) * C4, ?_, ?_⟩
  · exact mul_nonneg (mul_nonneg ENNReal.toReal_nonneg (by positivity)) hC4
  intro δ₀ hδ₀
  have hδ₀le : δ₀ ≤ δ := hδ₀.2
  filter_upwards [hforest m', harith κ ⟨hκ0, hκθ⟩ η' ⟨hη'pos, hη'θ⟩ Kc hKc0,
    eventually_ge_atTop 1] with N hF hH hN
  intro s hs n hn blocks hd hM u hu
  have hN0 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  obtain ⟨hc0, hNc, hβ0, hβ1, hcβ⟩ := hH
  have hsub : sgmcSet D κ δ₀ blocks s ⊆ cut_tri_good_marks D s N δ :=
    fun Z hZ => sgmc3f_marks_mono D s hN hδ₀le hZ.1
  have hS' : MeasurableSet (cut_tri_good_marks D s N δ) :=
    sgt4c_marks_measurable D (cut_path_trial D) s hs N δ
  have hT : ∀ (ι : Type) [Fintype ι] (F : CutForest (N := N) ι m') (κ' : ι → SgtKind),
      (∀ a t S, κ' a = SgtKind.potential t S → t ∈ Icc 0 (signH D.row N) ∧ Measurable S) →
      (∫⁻ Z in cut_tri_good_marks D s N δ,
          ∏ a, sgtVal D n N s (F.child a) (F.parent (F.child a)) Z (κ' a)
            ∂productLaw (D.F N) s N) ≤
        (4 : ℝ≥0∞) ^ ((m' + 1) * 3 * Fintype.card ι) *
          ∏ a, (A4 * ENNReal.ofReal ((N : ℝ) ^ η') * sgtCost D.row N (κ' a)) := by
    intro ι _ F κ' hκ'
    exact hF s hs n hn ι F κ' hκ'
  have hT' : ∀ T' : Finset (Sym2 (Fin N)), T'.card ≤ K₀ → (∀ e ∈ T', ¬ e.IsDiag) →
      Disjoint T' (sgmc3_seed blocks) →
      (SimpleGraph.fromEdgeSet ((T' ∪ sgmc3_seed blocks : Finset (Sym2 (Fin N))) :
        Set (Sym2 (Fin N)))).IsAcyclic →
      (∫⁻ Z, (sgmcSet D κ δ₀ blocks s).indicator
          (fun Z => ENNReal.ofReal (sgmcT blocks Z * sgmcV D n blocks s u Z)) Z *
          ∏ e ∈ T', ENNReal.ofReal (sgmLink D N s κ Z e) ∂productLaw (D.F N) s N) ≤
        ((4 : ℝ≥0∞) ^ (3 * (m' + 1) * (sgmc3_seed blocks).card) *
          ∏ x ∈ sgmc3_seed blocks,
            (A4 * ENNReal.ofReal ((N : ℝ) ^ η') * sgtCost D.row N (sgmc3_kind D blocks u x))) *
        ENNReal.ofReal (Kc * (N : ℝ) ^ κ * (N : ℝ) ^ η' *
          (G.linkD D.row N * signH D.row N ^ 2 / N)) ^ T'.card := by
    intro T' hcard hdiag hdis hac
    have hcount := sgmc3_count_hyp D N hN s n blocks hM hd u hu κ δ₀ δ m' K₀ hm'K A4 hA4 η'
      hsub hS' hT T' hcard hdiag hdis hac
    have hX : 2 * (N : ℝ) ^ κ * (4 : ℝ) ^ (3 * (m' + 1)) * A4.toReal * (N : ℝ) ^ η' *
        (G.linkD D.row N * signH D.row N ^ 2 / N) =
        Kc * (N : ℝ) ^ κ * (N : ℝ) ^ η' * (G.linkD D.row N * signH D.row N ^ 2 / N) := by
      rw [hKc]
      ring
    rw [hX] at hcount
    exact hcount
  have hbound := hprice D hN n hs blocks hd hM u κ δ₀
    ((4 : ℝ≥0∞) ^ (3 * (m' + 1) * (sgmc3_seed blocks).card) *
      ∏ x ∈ sgmc3_seed blocks, (A4 * ENNReal.ofReal ((N : ℝ) ^ η') *
        sgtCost D.row N (sgmc3_kind D blocks u x)))
    (Kc * (N : ℝ) ^ κ * (N : ℝ) ^ η' * (G.linkD D.row N * signH D.row N ^ 2 / N))
    hc0 hNc hβ1 hcβ hT'
  have hpow4 : (4 : ℝ≥0∞) ^ (3 * (m' + 1) * (sgmc3_seed blocks).card) ≤
      ENNReal.ofReal ((4 : ℝ) ^ (3 * (m' + 1) * (2 * r))) := by
    rw [sgmc3f_four_pow]
    apply ENNReal.ofReal_le_ofReal
    apply pow_le_pow_right₀ (by norm_num)
    exact Nat.mul_le_mul_left _ (sgmc3_seed_card blocks)
  have hseedN := hseed η' hη'pos.le N hN blocks hd hM.1 u
  have hA_le : (4 : ℝ≥0∞) ^ (3 * (m' + 1) * (sgmc3_seed blocks).card) *
      ∏ x ∈ sgmc3_seed blocks, (A4 * ENNReal.ofReal ((N : ℝ) ^ η') *
        sgtCost D.row N (sgmc3_kind D blocks u x)) ≤
      ENNReal.ofReal ((4 : ℝ) ^ (3 * (m' + 1) * (2 * r))) *
        ENNReal.ofReal (C4 * (N : ℝ) ^ (2 * (r : ℝ) * η') *
          (signRstar D.row N ^ (2 + (D.row.d : ℝ))) ^ r *
            signM D.row N ^ signTripleCount blocks) := by
    gcongr
  have hR0 : 0 ≤ signRstar D.row N ^ (2 + (D.row.d : ℝ)) :=
    Real.rpow_nonneg (lengthScale_nonneg _ hN) _
  have hM0 : 0 ≤ signM D.row N := by
    unfold signM signm signB
    exact mul_nonneg (lengthScale_nonneg _ hN) (sq_nonneg _)
  have hq0 : 0 ≤ signBPrime D.row N / signH D.row N :=
    div_nonneg (lengthScale_nonneg _ hN) (lengthScale_nonneg _ hN)
  have hX0 : 0 ≤ C4 * (N : ℝ) ^ (2 * (r : ℝ) * η') *
      (signRstar D.row N ^ (2 + (D.row.d : ℝ))) ^ r * signM D.row N ^ signTripleCount blocks :=
    mul_nonneg (mul_nonneg (mul_nonneg hC4 (Real.rpow_nonneg hNpos.le _)) (pow_nonneg hR0 r))
      (pow_nonneg hM0 _)
  have hQ0 : (0 : ℝ) ≤ (4 : ℝ) ^ (3 * (m' + 1) * (2 * r)) := by positivity
  have hCt : (0 : ℝ) ≤ C.toReal := ENNReal.toReal_nonneg
  have hexp := sgmc3f_exponent r hη hκη hη'le hκ0.le
  refine le_trans hbound ?_
  refine le_trans (b := C * (ENNReal.ofReal ((4 : ℝ) ^ (3 * (m' + 1) * (2 * r))) *
      ENNReal.ofReal (C4 * (N : ℝ) ^ (2 * (r : ℝ) * η') *
        (signRstar D.row N ^ (2 + (D.row.d : ℝ))) ^ r * signM D.row N ^ signTripleCount blocks)) *
      ENNReal.ofReal ((N : ℝ) ^ κ * (signBPrime D.row N / signH D.row N)) ^ r) ?_ ?_
  · gcongr
  · calc C * (ENNReal.ofReal ((4 : ℝ) ^ (3 * (m' + 1) * (2 * r))) *
          ENNReal.ofReal (C4 * (N : ℝ) ^ (2 * (r : ℝ) * η') *
            (signRstar D.row N ^ (2 + (D.row.d : ℝ))) ^ r * signM D.row N ^ signTripleCount blocks)) *
        ENNReal.ofReal ((N : ℝ) ^ κ * (signBPrime D.row N / signH D.row N)) ^ r
        = ENNReal.ofReal C.toReal * (ENNReal.ofReal ((4 : ℝ) ^ (3 * (m' + 1) * (2 * r))) *
          ENNReal.ofReal (C4 * (N : ℝ) ^ (2 * (r : ℝ) * η') *
            (signRstar D.row N ^ (2 + (D.row.d : ℝ))) ^ r * signM D.row N ^ signTripleCount blocks)) *
          ENNReal.ofReal ((N : ℝ) ^ κ * (signBPrime D.row N / signH D.row N)) ^ r := by
          rw [ENNReal.ofReal_toReal hCne]
      _ = ENNReal.ofReal (C.toReal * (4 : ℝ) ^ (3 * (m' + 1) * (2 * r)) *
            (C4 * (N : ℝ) ^ (2 * (r : ℝ) * η') *
              (signRstar D.row N ^ (2 + (D.row.d : ℝ))) ^ r * signM D.row N ^ signTripleCount blocks) *
            ((N : ℝ) ^ κ * (signBPrime D.row N / signH D.row N)) ^ r) := by
          rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hCt hQ0) hX0),
            ENNReal.ofReal_mul (mul_nonneg hCt hQ0), ENNReal.ofReal_mul hCt,
            ENNReal.ofReal_pow hβ0]
          ring
      _ ≤ ENNReal.ofReal (C.toReal * (4 : ℝ) ^ (3 * (m' + 1) * (2 * r)) * C4 * (N : ℝ) ^ η *
            (signRstar D.row N ^ (2 + (D.row.d : ℝ)) * (signBPrime D.row N / signH D.row N)) ^ r *
              signM D.row N ^ signTripleCount blocks) := by
          apply ENNReal.ofReal_le_ofReal
          exact sgmc3f_real C.toReal C4 ((4 : ℝ) ^ (3 * (m' + 1) * (2 * r))) (N : ℝ) κ η' η
            (signBPrime D.row N / signH D.row N) (signRstar D.row N ^ (2 + (D.row.d : ℝ)))
            (signM D.row N) r (signTripleCount blocks) hN0 hκ0.le hexp hCt hQ0 hC4 hq0 hR0 hM0

end RieszChaos.ProofsB
