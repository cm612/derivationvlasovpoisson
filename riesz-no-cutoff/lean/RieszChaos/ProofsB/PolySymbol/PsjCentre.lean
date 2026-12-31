module

public import RieszChaos.ProofsB.PolySymbol.PsjCentreAux

/-! # The cost of centring with the profile instead of the mixture -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory RieszChaos.Proofs
open scoped ENNReal

set_option maxHeartbeats 800000 in
/-- The one-body terms of the two centrings differ by the weight `N⁻²` of the envelope times a
polynomial in the brackets, and there are `N` of them. -/
theorem psj_centre (D : CutTrial) (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    {a : ℝ → Phase → Pos} (ha : UniformPolynomialSymbolBounds D.T a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N → ∀ t ∈ profileTimeInterval D.T,
      let L := fun Z : Config N =>
        pairKernelAverage (separatelyCentredKernel (vlasovMeasure D.g t) (symbolKernel 2 a t)) Z -
        pairKernelAverage (separatelyCentredKernel (vlasovMeasure (D.F N) t)
          (symbolKernel 2 a t)) Z
      Integrable L (productLaw D.g t N) ∧ configL1Norm D.g t L ≤ C := by
  obtain ⟨k, M₀, S, hM₀, -, hsw⟩ := cut_discard_symbol_weight ha
  obtain ⟨Arow, hArow0, hrow⟩ := psj_centre_row D hm k
  obtain ⟨Cm, hCm0, hmom⟩ := cut_asm_mix_bracket_moment D hm k
  obtain ⟨G, hGpos, hGsm, -, -, -, -, -, hF⟩ := hm.mixture
  have hM : (0:ℝ) ≤ 2 * M₀ := by linarith
  have hKc0 : 0 ≤ 2 * M₀ * Arow := mul_nonneg hM hArow0
  refine ⟨16 * (2 * M₀ * Arow) * Cm, mul_nonneg (mul_nonneg (by norm_num) hKc0) hCm0, ?_⟩
  intro N hN t ht
  dsimp only
  have hs : ∀ s ∈ profileTimeInterval D.T, Measurable (a s) := fun s hs' =>
    (ha.smooth s hs').continuous.measurable
  have hSym : ∀ s ∈ profileTimeInterval D.T, ∀ z w : Phase,
      ‖a s z - a s w‖ ≤ 2 * M₀ * japaneseBracket z ^ k * japaneseBracket w ^ k :=
    fun s hs' z w => (hsw s hs' z w).2.1
  have hQm : Measurable (Function.uncurry (symbolKernel 2 a t)) :=
    psj_centre_symbol_meas (hs t ht)
  haveI : IsProbabilityMeasure (vlasovMeasure D.g t) := psj_centre_prob D hm ht
  have hgm : Measurable (D.g t) := (hm.schwartz.contDiff t ht).continuous.measurable
  have hg0 : ∀ z, 0 ≤ D.g t z := hm.nonnegative t ht
  have hFNm : Measurable (D.F N t) := D.meas N hN t ht
  have hF1m : Measurable (D.F 1 t) := D.meas 1 le_rfl t ht
  have hWm : Measurable (fun x : Phase => japaneseBracket x ^ k) := by
    apply Continuous.measurable
    unfold japaneseBracket phaseNormSq
    fun_prop
  have hWnn : ∀ x : Phase, 0 ≤ japaneseBracket x ^ k := fun x =>
    pow_nonneg (japaneseBracket_pos x).le k
  have hQz : ∀ z : Phase, Measurable (fun x : Phase => symbolKernel 2 a t z x) := fun z =>
    Measurable.of_uncurry_left hQm
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = min (1/2:ℝ) ((N:ℝ)^(-2:ℝ)) := ⟨_, rfl⟩
  have hη0 : 0 ≤ η := by
    rw [hηdef]; exact le_min (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg N) _)
  have hη1 : η ≤ 1/2 := by rw [hηdef]; exact min_le_left _ _
  have hη2 : η ≤ (N:ℝ)^(-2:ℝ) := by rw [hηdef]; exact min_le_right _ _
  have hFN : ∀ z, D.F N t z = (1-η)*D.g t z + η*G (D.flow.Φ 0 t z) := fun z => by
    rw [hηdef]; exact hF N t z ht
  have hF1 : ∀ z, D.F 1 t z = (1/2)*D.g t z + (1/2)*G (D.flow.Φ 0 t z) := fun z => by
    have h : D.F 1 t z = (1 - min (1/2:ℝ) (((1:ℕ):ℝ)^(-2:ℝ))) * D.g t z
        + min (1/2:ℝ) (((1:ℕ):ℝ)^(-2:ℝ)) * G (D.flow.Φ 0 t z) := hF 1 t z ht
    have h1 : min (1/2:ℝ) (((1:ℕ):ℝ)^(-2:ℝ)) = 1/2 := by norm_num
    rw [h, h1]; ring
  have hpt : ∀ z, |D.g t z| ≤ 2 * D.F 1 t z ∧ 0 ≤ D.F N t z ∧ D.F N t z ≤ 2 * D.F 1 t z ∧
      0 ≤ D.F 1 t z ∧ |D.g t z - D.F N t z| ≤ 2 * η * D.F 1 t z := fun z =>
    psj_centre_pt (hg0 z) (hGpos _).le hη0 hη1 (hFN z) (hF1 z)
  have hgmu : ∀ φ : Phase → ℝ, ∫ z, φ z ∂(vlasovMeasure D.g t) = ∫ z, D.g t z * φ z :=
    fun φ => psj_centre_dens (D.g t) hgm hg0 φ
  have hFNmu : ∀ φ : Phase → ℝ, ∫ z, φ z ∂(vlasovMeasure (D.F N) t) =
      ∫ z, D.F N t z * φ z :=
    fun φ => psj_centre_dens (D.F N t) hFNm (fun z => (hpt z).2.1) φ
  have hF1mu : ∀ φ : Phase → ℝ, ∫ z, φ z ∂(vlasovMeasure (D.F 1) t) =
      ∫ z, D.F 1 t z * φ z :=
    fun φ => psj_centre_dens (D.F 1 t) hF1m (fun z => (hpt z).2.2.2.1) φ
  -- row bounds in volume form
  have hK1 : ∀ z, ∫ x, D.F 1 t x * |symbolKernel 2 a t z x| ≤
      2 * M₀ * Arow * japaneseBracket z ^ k := fun z => by
    have h := (hrow 1 le_rfl a (2 * M₀) hM hs hSym t ht z).2
    rwa [hF1mu (fun w => |symbolKernel 2 a t z w|)] at h
  have hK1int : ∀ z, Integrable (fun x => D.F 1 t x * |symbolKernel 2 a t z x|) := fun z =>
    (psj_centre_dens_int (D.F 1 t) hF1m (fun z => (hpt z).2.2.2.1)
      (fun x => |symbolKernel 2 a t z x|)).1 (hrow 1 le_rfl a (2 * M₀) hM hs hSym t ht z).1.abs
  have hmulg : ∀ z, Integrable (fun x => D.g t x * symbolKernel 2 a t z x) := fun z =>
    psj_centre_mul_int hgm (hQz z) (hK1int z) (fun x => (hpt x).1)
  have hmulF : ∀ z, Integrable (fun x => D.F N t x * symbolKernel 2 a t z x) := fun z =>
    psj_centre_mul_int hFNm (hQz z) (hK1int z) (fun x => by
      rw [abs_of_nonneg (hpt x).2.1]; exact (hpt x).2.2.1
      )
  -- the two volume integrals against the density of the mixture
  obtain ⟨Ag, hAg⟩ : ∃ Ag : Phase → ℝ, ∀ z, Ag z = ∫ x, D.g t x * symbolKernel 2 a t z x :=
    ⟨fun z => ∫ x, D.g t x * symbolKernel 2 a t z x, fun z => rfl⟩
  obtain ⟨AN, hAN⟩ : ∃ AN : Phase → ℝ, ∀ z, AN z = ∫ x, D.F N t x * symbolKernel 2 a t z x :=
    ⟨fun z => ∫ x, D.F N t x * symbolKernel 2 a t z x, fun z => rfl⟩
  have hAgeq : ∀ z, ∫ x, symbolKernel 2 a t z x ∂(vlasovMeasure D.g t) = Ag z := fun z => by
    rw [hgmu (fun x => symbolKernel 2 a t z x), hAg z]
  have hANeq : ∀ z, ∫ x, symbolKernel 2 a t z x ∂(vlasovMeasure (D.F N) t) = AN z :=
    fun z => by rw [hFNmu (fun x => symbolKernel 2 a t z x), hAN z]
  have hAgm : Measurable Ag := by
    have e : Ag = fun z => ∫ x, D.g t x * symbolKernel 2 a t z x := funext hAg
    rw [e]
    exact psj_centre_meas_int hQm hgm
  have hANm : Measurable AN := by
    have e : AN = fun z => ∫ x, D.F N t x * symbolKernel 2 a t z x := funext hAN
    rw [e]
    exact psj_centre_meas_int hQm hFNm
  have hFW : Integrable (fun x : Phase => D.F 1 t x * japaneseBracket x ^ k) :=
    (psj_centre_dens_int (D.F 1 t) hF1m (fun z => (hpt z).2.2.2.1)
      (fun x => japaneseBracket x ^ k)).1 (hmom 1 le_rfl t ht).1
  have hFWle : ∫ x : Phase, D.F 1 t x * japaneseBracket x ^ k ≤ Cm := by
    have h := (hmom 1 le_rfl t ht).2
    rwa [hF1mu (fun x => japaneseBracket x ^ k)] at h
  -- pointwise bounds on the two integrals
  have hAgb : ∀ z, |Ag z| ≤ 2 * (2 * M₀ * Arow) * japaneseBracket z ^ k := fun z => by
    rw [hAg z]
    refine (psj_centre_bound (f := fun x => D.g t x) (c := 2) (hK1int z)
      (fun x => (hpt x).1)).trans ?_
    linarith [hK1 z]
  have hANb : ∀ z, |AN z| ≤ 2 * (2 * M₀ * Arow) * japaneseBracket z ^ k := fun z => by
    rw [hAN z]
    have h := psj_centre_bound (f := fun x => D.F N t x) (c := 2) (hK1int z) (fun x => by
      rw [abs_of_nonneg (hpt x).2.1]; exact (hpt x).2.2.1)
    refine h.trans ?_
    linarith [hK1 z]
  have hdb : ∀ z, |Ag z - AN z| ≤ 2 * η * (2 * M₀ * Arow) * japaneseBracket z ^ k := fun z => by
    have e : Ag z - AN z = ∫ x, (D.g t x - D.F N t x) * symbolKernel 2 a t z x := by
      rw [hAg z, hAN z, ← integral_sub (hmulg z) (hmulF z)]
      congr 1
      funext x
      ring
    rw [e]
    have h2 : 2 * η * ∫ x, D.F 1 t x * |symbolKernel 2 a t z x| ≤
        2 * η * (2 * M₀ * Arow * japaneseBracket z ^ k) :=
      mul_le_mul_of_nonneg_left (hK1 z) (by linarith)
    exact (psj_centre_bound (f := fun x => D.g t x - D.F N t x) (c := 2 * η) (hK1int z)
      (fun x => (hpt x).2.2.2.2)).trans (h2.trans_eq (by ring))
  -- integrability of the products with the integrals
  have hFAg : Integrable (fun x => D.F 1 t x * |Ag x|) := by
    refine psj_centre_int_bound (hF1m.mul hAgm.abs)
      (hFW.const_mul (2 * (2 * M₀ * Arow))) (fun x => ?_)
    rw [abs_of_nonneg (mul_nonneg (hpt x).2.2.2.1 (abs_nonneg _))]
    calc D.F 1 t x * |Ag x| ≤ D.F 1 t x * (2 * (2 * M₀ * Arow) * japaneseBracket x ^ k) :=
          mul_le_mul_of_nonneg_left (hAgb x) (hpt x).2.2.2.1
      _ = 2 * (2 * M₀ * Arow) * (D.F 1 t x * japaneseBracket x ^ k) := by ring
  have hFANn : Integrable (fun x => D.F 1 t x * |AN x|) := by
    refine psj_centre_int_bound (hF1m.mul hANm.abs)
      (hFW.const_mul (2 * (2 * M₀ * Arow))) (fun x => ?_)
    rw [abs_of_nonneg (mul_nonneg (hpt x).2.2.2.1 (abs_nonneg _))]
    calc D.F 1 t x * |AN x| ≤ D.F 1 t x * (2 * (2 * M₀ * Arow) * japaneseBracket x ^ k) :=
          mul_le_mul_of_nonneg_left (hANb x) (hpt x).2.2.2.1
      _ = 2 * (2 * M₀ * Arow) * (D.F 1 t x * japaneseBracket x ^ k) := by ring
  have hgAg : Integrable (fun x => D.g t x * Ag x) :=
    psj_centre_mul_int hgm hAgm hFAg (fun x => (hpt x).1)
  have hFAN : Integrable (fun x => D.F N t x * AN x) :=
    psj_centre_mul_int hFNm hANm hFANn (fun x => by
      rw [abs_of_nonneg (hpt x).2.1]; exact (hpt x).2.2.1)
  -- the one-body constant of each centring
  have hcg : ∫ w, (∫ w', symbolKernel 2 a t w w' ∂(vlasovMeasure D.g t)) ∂(vlasovMeasure D.g t) =
      ∫ x, D.g t x * Ag x := by
    rw [hgmu (fun w => ∫ w', symbolKernel 2 a t w w' ∂(vlasovMeasure D.g t))]
    congr 1
    funext x
    rw [hAgeq x]
  have hcN : ∫ w, (∫ w', symbolKernel 2 a t w w' ∂(vlasovMeasure (D.F N) t))
      ∂(vlasovMeasure (D.F N) t) = ∫ x, D.F N t x * AN x := by
    rw [hFNmu (fun w => ∫ w', symbolKernel 2 a t w w' ∂(vlasovMeasure (D.F N) t))]
    congr 1
    funext x
    rw [hANeq x]
  have hPμ : ∀ z w, separatelyCentredKernel (vlasovMeasure D.g t) (symbolKernel 2 a t) z w =
      symbolKernel 2 a t z w - Ag z - Ag w + ∫ x, D.g t x * Ag x := by
    intro z w
    have hsw' : ∫ w', symbolKernel 2 a t w' w ∂(vlasovMeasure D.g t) = Ag w := by
      rw [← hAgeq w]
      congr 1
      funext w'
      exact cut_symbol_symm a t w' w
    unfold separatelyCentredKernel
    rw [hAgeq z, hsw', hcg]
  have hPν : ∀ z w, separatelyCentredKernel (vlasovMeasure (D.F N) t) (symbolKernel 2 a t) z w =
      symbolKernel 2 a t z w - AN z - AN w + ∫ x, D.F N t x * AN x := by
    intro z w
    have hsw' : ∫ w', symbolKernel 2 a t w' w ∂(vlasovMeasure (D.F N) t) = AN w := by
      rw [← hANeq w]
      congr 1
      funext w'
      exact cut_symbol_symm a t w' w
    unfold separatelyCentredKernel
    rw [hANeq z, hsw', hcN]
  have hRid : ∀ z w, separatelyCentredKernel (vlasovMeasure D.g t) (symbolKernel 2 a t) z w -
      separatelyCentredKernel (vlasovMeasure (D.F N) t) (symbolKernel 2 a t) z w =
      -((Ag z - AN z) + (Ag w - AN w)) +
        ((∫ x, D.g t x * Ag x) - ∫ x, D.F N t x * AN x) := by
    intro z w
    rw [hPμ, hPν]
    ring
  -- the constant of the centring difference is of order `η`
  have hcgcN : |(∫ x, D.g t x * Ag x) - ∫ x, D.F N t x * AN x| ≤
      8 * η * (2 * M₀ * Arow) * Cm := by
    have e : (∫ x, D.g t x * Ag x) - ∫ x, D.F N t x * AN x =
        ∫ x, ((D.g t x - D.F N t x) * Ag x + D.F N t x * (Ag x - AN x)) := by
      rw [← integral_sub hgAg hFAN]
      congr 1
      funext x
      ring
    rw [e]
    have hbint : Integrable (fun x : Phase => 8 * η * (2 * M₀ * Arow) *
        (D.F 1 t x * japaneseBracket x ^ k)) := hFW.const_mul _
    have hbd : ∀ x, |(D.g t x - D.F N t x) * Ag x + D.F N t x * (Ag x - AN x)| ≤
        8 * η * (2 * M₀ * Arow) * (D.F 1 t x * japaneseBracket x ^ k) := by
      intro x
      have hF1x := (hpt x).2.2.2.1
      have hη2' : 0 ≤ 2 * η := by linarith
      have h1 : |(D.g t x - D.F N t x) * Ag x| ≤
          4 * η * (2 * M₀ * Arow) * (D.F 1 t x * japaneseBracket x ^ k) := by
        rw [abs_mul]
        calc |D.g t x - D.F N t x| * |Ag x| ≤
              (2 * η * D.F 1 t x) * (2 * (2 * M₀ * Arow) * japaneseBracket x ^ k) :=
              mul_le_mul (hpt x).2.2.2.2 (hAgb x) (abs_nonneg _)
                (mul_nonneg hη2' hF1x)
          _ = 4 * η * (2 * M₀ * Arow) * (D.F 1 t x * japaneseBracket x ^ k) := by ring
      have h2 : |D.F N t x * (Ag x - AN x)| ≤
          4 * η * (2 * M₀ * Arow) * (D.F 1 t x * japaneseBracket x ^ k) := by
        rw [abs_mul, abs_of_nonneg (hpt x).2.1]
        calc D.F N t x * |Ag x - AN x| ≤
              (2 * D.F 1 t x) * (2 * η * (2 * M₀ * Arow) * japaneseBracket x ^ k) :=
              mul_le_mul (hpt x).2.2.1 (hdb x) (abs_nonneg _) (by linarith)
          _ = 4 * η * (2 * M₀ * Arow) * (D.F 1 t x * japaneseBracket x ^ k) := by ring
      calc |(D.g t x - D.F N t x) * Ag x + D.F N t x * (Ag x - AN x)|
          ≤ |(D.g t x - D.F N t x) * Ag x| + |D.F N t x * (Ag x - AN x)| := abs_add_le _ _
        _ ≤ 8 * η * (2 * M₀ * Arow) * (D.F 1 t x * japaneseBracket x ^ k) := by linarith
    have hint := norm_integral_le_of_norm_le hbint (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]; exact hbd x)
    rw [Real.norm_eq_abs] at hint
    have hc8 : 0 ≤ 8 * η * (2 * M₀ * Arow) := mul_nonneg (mul_nonneg (by norm_num) hη0) hKc0
    calc _ ≤ _ := hint
      _ = 8 * η * (2 * M₀ * Arow) * ∫ x : Phase, D.F 1 t x * japaneseBracket x ^ k :=
          integral_const_mul _ _
      _ ≤ 8 * η * (2 * M₀ * Arow) * Cm := mul_le_mul_of_nonneg_left hFWle hc8
  -- the difference of the two centrings and its pair statistic
  have hPμm : Measurable (Function.uncurry
      (separatelyCentredKernel (vlasovMeasure D.g t) (symbolKernel 2 a t))) := by
    have e : Function.uncurry (separatelyCentredKernel (vlasovMeasure D.g t)
        (symbolKernel 2 a t)) = fun p : Phase × Phase =>
        symbolKernel 2 a t p.1 p.2 - Ag p.1 - Ag p.2 + ∫ x, D.g t x * Ag x :=
      funext fun p => hPμ p.1 p.2
    rw [e]
    exact ((hQm.sub (hAgm.comp measurable_fst)).sub (hAgm.comp measurable_snd)).add measurable_const
  have hPνm : Measurable (Function.uncurry
      (separatelyCentredKernel (vlasovMeasure (D.F N) t) (symbolKernel 2 a t))) := by
    have e : Function.uncurry (separatelyCentredKernel (vlasovMeasure (D.F N) t)
        (symbolKernel 2 a t)) = fun p : Phase × Phase =>
        symbolKernel 2 a t p.1 p.2 - AN p.1 - AN p.2 + ∫ x, D.F N t x * AN x :=
      funext fun p => hPν p.1 p.2
    rw [e]
    exact ((hQm.sub (hANm.comp measurable_fst)).sub (hANm.comp measurable_snd)).add measurable_const
  have hLm := (psj_centre_pair_meas (N := N) hPμm).sub (psj_centre_pair_meas (N := N) hPνm)
  have hc1 : 0 ≤ 2 * η * (2 * M₀ * Arow) := mul_nonneg (mul_nonneg (by norm_num) hη0) hKc0
  have hgW : Integrable (fun x : Phase => D.g t x * japaneseBracket x ^ k) :=
    psj_centre_int_bound (hgm.mul hWm) (hFW.const_mul 2) (fun x => by
      rw [abs_mul, abs_of_nonneg (hWnn x)]
      calc |D.g t x| * japaneseBracket x ^ k ≤ 2 * D.F 1 t x * japaneseBracket x ^ k :=
            mul_le_mul_of_nonneg_right (hpt x).1 (hWnn x)
        _ = 2 * (D.F 1 t x * japaneseBracket x ^ k) := by ring)
  have hWmuI : Integrable (fun x : Phase => japaneseBracket x ^ k) (vlasovMeasure D.g t) :=
    (psj_centre_dens_int (D.g t) hgm hg0 _).2 hgW
  have hmint : Integrable (fun z : Phase => 2 * η * (2 * M₀ * Arow) * japaneseBracket z ^ k)
      (vlasovMeasure D.g t) := hWmuI.const_mul _
  have hWmuB : ∫ x : Phase, japaneseBracket x ^ k ∂(vlasovMeasure D.g t) ≤ 2 * Cm := by
    rw [hgmu (fun x => japaneseBracket x ^ k)]
    calc ∫ x, D.g t x * japaneseBracket x ^ k ≤ ∫ x, 2 * (D.F 1 t x * japaneseBracket x ^ k) :=
          integral_mono hgW (hFW.const_mul 2) (fun x => by
            calc D.g t x * japaneseBracket x ^ k ≤ |D.g t x| * japaneseBracket x ^ k :=
                  mul_le_mul_of_nonneg_right (le_abs_self _) (hWnn x)
              _ ≤ 2 * D.F 1 t x * japaneseBracket x ^ k :=
                  mul_le_mul_of_nonneg_right (hpt x).1 (hWnn x)
              _ = 2 * (D.F 1 t x * japaneseBracket x ^ k) := by ring)
      _ = 2 * ∫ x, D.F 1 t x * japaneseBracket x ^ k := integral_const_mul _ _
      _ ≤ 2 * Cm := mul_le_mul_of_nonneg_left hFWle (by norm_num)
  have hImle : ∫ x : Phase, 2 * η * (2 * M₀ * Arow) * japaneseBracket x ^ k
      ∂(vlasovMeasure D.g t) ≤ 4 * η * (2 * M₀ * Arow) * Cm := by
    rw [integral_const_mul]
    calc 2 * η * (2 * M₀ * Arow) * ∫ x, japaneseBracket x ^ k ∂(vlasovMeasure D.g t)
        ≤ 2 * η * (2 * M₀ * Arow) * (2 * Cm) := mul_le_mul_of_nonneg_left hWmuB hc1
      _ = 4 * η * (2 * M₀ * Arow) * Cm := by ring
  have hm0 : ∀ z : Phase, 0 ≤ 2 * η * (2 * M₀ * Arow) * japaneseBracket z ^ k :=
    fun z => mul_nonneg hc1 (hWnn z)
  have hE : 0 ≤ 8 * η * (2 * M₀ * Arow) * Cm :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hη0) hKc0) hCm0
  have hRbd : ∀ z w, |separatelyCentredKernel (vlasovMeasure D.g t) (symbolKernel 2 a t) z w -
      separatelyCentredKernel (vlasovMeasure (D.F N) t) (symbolKernel 2 a t) z w| ≤
      2 * η * (2 * M₀ * Arow) * japaneseBracket z ^ k +
        2 * η * (2 * M₀ * Arow) * japaneseBracket w ^ k + 8 * η * (2 * M₀ * Arow) * Cm := by
    intro z w
    rw [hRid z w]
    have h1 := abs_le.mp (hdb z)
    have h2 := abs_le.mp (hdb w)
    have h3 := abs_le.mp hcgcN
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  have hLR : ∀ Z : Config N, pairKernelAverage (separatelyCentredKernel (vlasovMeasure D.g t)
      (symbolKernel 2 a t)) Z - pairKernelAverage (separatelyCentredKernel
      (vlasovMeasure (D.F N) t) (symbolKernel 2 a t)) Z = pairKernelAverage (fun z w =>
      separatelyCentredKernel (vlasovMeasure D.g t) (symbolKernel 2 a t) z w -
      separatelyCentredKernel (vlasovMeasure (D.F N) t) (symbolKernel 2 a t) z w) Z := by
    intro Z
    unfold pairKernelAverage
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  have hLbd : ∀ Z : Config N, |pairKernelAverage (separatelyCentredKernel
      (vlasovMeasure D.g t) (symbolKernel 2 a t)) Z - pairKernelAverage
      (separatelyCentredKernel (vlasovMeasure (D.F N) t) (symbolKernel 2 a t)) Z| ≤
      2 * ∑ i, (2 * η * (2 * M₀ * Arow) * japaneseBracket (Z i) ^ k) +
        N * (8 * η * (2 * M₀ * Arow) * Cm) := fun Z => by
    rw [hLR Z]
    exact psj_centre_pair_bound hN (m := fun z => 2 * η * (2 * M₀ * Arow) * japaneseBracket z ^ k)
      (E := 8 * η * (2 * M₀ * Arow) * Cm) hm0 hE hRbd Z
  have key := psj_centre_final (vlasovMeasure D.g t) hmint hLm hLbd
  have hNη : (N:ℝ) * η ≤ 1 := by
    have hNpos : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hpow : (N:ℝ)^(-2:ℝ) = 1 / (N:ℝ)^2 := by
      rw [Real.rpow_neg hNpos.le, Real.rpow_two, one_div]
    rw [hpow] at hη2
    calc (N:ℝ) * η ≤ N * (1 / (N:ℝ)^2) := mul_le_mul_of_nonneg_left hη2 hNpos.le
      _ = 1 / N := by field_simp
      _ ≤ 1 := by rw [div_le_one hNpos]; exact_mod_cast hN
  refine ⟨key.1, key.2.trans ?_⟩
  have hK := mul_nonneg hKc0 hCm0
  calc 2 * (N:ℝ) * ∫ x, 2 * η * (2 * M₀ * Arow) * japaneseBracket x ^ k ∂(vlasovMeasure D.g t)
        + N * (8 * η * (2 * M₀ * Arow) * Cm)
      ≤ 2 * (N:ℝ) * (4 * η * (2 * M₀ * Arow) * Cm) + N * (8 * η * (2 * M₀ * Arow) * Cm) :=
        add_le_add (mul_le_mul_of_nonneg_left hImle (by positivity)) le_rfl
    _ = 16 * ((N:ℝ) * η) * ((2 * M₀ * Arow) * Cm) := by ring
    _ ≤ 16 * 1 * ((2 * M₀ * Arow) * Cm) := by
        apply mul_le_mul_of_nonneg_right _ hK
        exact mul_le_mul_of_nonneg_left hNη (by norm_num)
    _ = 16 * (2 * M₀ * Arow) * Cm := by ring

end RieszChaos.ProofsB
