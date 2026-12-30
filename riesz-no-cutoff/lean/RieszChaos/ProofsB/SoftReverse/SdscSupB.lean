module

public import RieszChaos.ProofsB.SoftReverse.SdscChain
public import RieszChaos.ProofsB.SoftReverse.SdscFinal
public import RieszChaos.ProofsB.SoftUniform.MainSharp

/-! # Item (5)/(c2): the sup of the pair statistic (prefix `sdsc_`)

`P(∃ t ∈ [0,T], δ log N < |B_N(P_{0,t})|) ≤ C'(1+ℓ)²/(δ log N)⁴`, from the fourth-moment increment bound
`sdsc_fourth_final` on the dyadic grid of level `j` (`2^j` cells, weight `w_j = (1/4)(1/(j+1)²)`), the chaining lemma
`sdsc_chain`, and Markov's inequality for the fourth moment.  Only `d ≥ N^{-2/3}` (as `1 ≤ N² d³`) is used. -/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace RieszChaos.ProofsB

open RieszChaos

lemma sdsc_pkA_contOn {N : ℕ} {s : Set ℝ} (P : ℝ → Phase → Phase → ℝ)
    (hP : ∀ x y, ContinuousOn (fun u => P u x y) s) (Z : Config N) :
    ContinuousOn (fun u => pairKernelAverage (P u) Z) s := by
  unfold pairKernelAverage
  apply ContinuousOn.mul continuousOn_const
  apply continuousOn_finsetSum
  intro i _
  apply continuousOn_finsetSum
  intro j _
  by_cases hij : i < j
  · simp only [hij, ite_true]
    exact hP _ _
  · simp only [hij, ite_false]
    exact continuousOn_const

lemma sdsc_pkA_contZ {N : ℕ} (P : Phase → Phase → ℝ) (hP : Continuous (fun p : Phase × Phase => P p.1 p.2)) :
    Continuous (fun Z : Config N => pairKernelAverage P Z) := by
  unfold pairKernelAverage
  apply Continuous.mul continuous_const
  apply continuous_finsetSum
  intro i _
  apply continuous_finsetSum
  intro j _
  by_cases hij : i < j
  · simp only [hij, ite_true]
    exact (hP.comp (f := fun Z : Config N => (Z i, Z j)) ((continuous_apply i).prodMk (continuous_apply j)) :
      Continuous fun Z : Config N => P (Z i) (Z j))
  · simp only [hij, ite_false]
    exact continuous_const

lemma sdsc_pkA_abs_le {N : ℕ} (P : Phase → Phase → ℝ) {B : ℝ} (hB0 : 0 ≤ B)
    (hP : ∀ x y, |P x y| ≤ B) (Z : Config N) : |pairKernelAverage P Z| ≤ N * B := by
  unfold pairKernelAverage
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    simp
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  rw [abs_mul, abs_of_nonneg (inv_nonneg.2 hNpos.le)]
  have hin : ∀ i : Fin N, |∑ j : Fin N, (if i < j then P (Z i) (Z j) else 0)| ≤ N * B := by
    intro i
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j : Fin N, |(if i < j then P (Z i) (Z j) else 0)| ≤ ∑ _j : Fin N, B :=
          Finset.sum_le_sum fun j _ => by
            by_cases h : i < j
            · simp only [h, ite_true]
              exact hP _ _
            · simp only [h, ite_false, abs_zero]
              exact hB0
      _ = N * B := by simp
  have hS : |∑ i : Fin N, ∑ j : Fin N, (if i < j then P (Z i) (Z j) else 0)| ≤ N * (N * B) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i : Fin N, |∑ j : Fin N, (if i < j then P (Z i) (Z j) else 0)| ≤ ∑ _i : Fin N, (N * B) :=
          Finset.sum_le_sum fun i _ => hin i
      _ = N * (N * B) := by simp
  calc (N : ℝ)⁻¹ * |∑ i : Fin N, ∑ j : Fin N, (if i < j then P (Z i) (Z j) else 0)|
      ≤ (N : ℝ)⁻¹ * (N * (N * B)) := mul_le_mul_of_nonneg_left hS (inv_nonneg.2 hNpos.le)
    _ = N * B := by field_simp

/-- Markov's inequality for the fourth moment of a bounded continuous function. -/
lemma sdsc_markov {N : ℕ} (μ : Measure (Config N)) [IsProbabilityMeasure μ]
    {F : Config N → ℝ} (hF : Continuous F) {M : ℝ} (hM : ∀ x, |F x| ≤ M) {c : ℝ} (hc : 0 < c) :
    μ {x | c < |F x|} ≤ ENNReal.ofReal ((∫ x, F x ^ 4 ∂μ) / c ^ 4) := by
  have hf_int : Integrable (fun x => F x ^ 4) μ :=
    Integrable.of_bound (hF.pow 4).aestronglyMeasurable (M ^ 4)
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hM x) 4)
  have hmk := mul_meas_ge_le_integral_of_nonneg (μ := μ) (f := fun x => F x ^ 4)
    (Filter.Eventually.of_forall fun x => by positivity) hf_int (c ^ 4)
  have hsub : {x | c < |F x|} ⊆ {x | c ^ 4 ≤ F x ^ 4} := by
    intro x hx
    simp only [Set.mem_setOf_eq] at hx ⊢
    have h1 : c ^ 4 ≤ |F x| ^ 4 := pow_le_pow_left₀ hc.le hx.le 4
    have e : F x ^ 4 = |F x| ^ 4 := by
      have h2 : F x ^ 2 = |F x| ^ 2 := (sq_abs _).symm
      calc F x ^ 4 = (F x ^ 2) ^ 2 := by ring
        _ = (|F x| ^ 2) ^ 2 := by rw [h2]
        _ = |F x| ^ 4 := by ring
    rw [e]
    exact h1
  have hreal : μ {x | c ^ 4 ≤ F x ^ 4} = ENNReal.ofReal (μ {x | c ^ 4 ≤ F x ^ 4}).toReal :=
    (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm
  have hnum : (μ {x | c ^ 4 ≤ F x ^ 4}).toReal ≤ (∫ x, F x ^ 4 ∂μ) / c ^ 4 := by
    rw [le_div_iff₀ (by positivity)]
    have : (c ^ 4) * (μ {x | c ^ 4 ≤ F x ^ 4}).toReal ≤ ∫ x, F x ^ 4 ∂μ := hmk
    linarith
  calc μ {x | c < |F x|} ≤ μ {x | c ^ 4 ≤ F x ^ 4} := measure_mono hsub
    _ = ENNReal.ofReal (μ {x | c ^ 4 ≤ F x ^ 4}).toReal := hreal
    _ ≤ ENNReal.ofReal ((∫ x, F x ^ 4 ∂μ) / c ^ 4) := ENNReal.ofReal_le_ofReal hnum

/-- The weights `w_j = (1/4)(1/(j+1)²)`: summable with sum `π²/24 ≤ 1`. -/
lemma sdsc_W_hasSum : HasSum (fun j : ℕ => (1 / 4 : ℝ) * (1 / ((j : ℝ) + 1) ^ 2)) (1 / 4 * (Real.pi ^ 2 / 6)) := by
  have hz : HasSum (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) (Real.pi ^ 2 / 6) := hasSum_zeta_two
  have h1 := (hasSum_nat_add_iff' (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) 1).mpr hz
  have h0 : ∑ i ∈ Finset.range 1, (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) i = 0 := by simp
  rw [h0, sub_zero] at h1
  have e : (fun j : ℕ => (1 / 4 : ℝ) * (1 / ((j : ℝ) + 1) ^ 2))
      = fun j : ℕ => (1 / 4 : ℝ) * ((fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) (j + 1)) := by
    funext j
    push_cast
    ring
  rw [e]
  exact h1.mul_left (1 / 4)

/-- The summable majorant `h_j = 256 (j+1)⁸ / 2^j`. -/
lemma sdsc_h_summable : Summable (fun j : ℕ => 256 * ((j : ℝ) + 1) ^ 8 / 2 ^ j) := by
  have hg := summable_pow_mul_geometric_of_norm_lt_one 8 (r := (1 / 2 : ℝ)) (by norm_num)
  have hsh := (summable_nat_add_iff 1).mpr hg
  refine (hsh.mul_left 512).congr (fun j => ?_)
  push_cast
  simp only [one_div, inv_pow, pow_succ]
  field_simp
  ring

/-- **Item (c2), sup of the pair statistic.** -/
theorem sdsc_supB (C C₁ : ℝ) (hC₁ : 0 ≤ C₁) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (d T : ℝ) (χ : ℝ → ℝ) (g : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase)
      (h : SdyData C d T χ g Φ) (O : SdyOps C₁ d T (vlasovMeasure g 0) (sdyW χ d g Φ)) (N : ℕ),
      2 ≤ N → 1 ≤ (N : ℝ) ^ 2 * d ^ 3 → ∀ δ : ℝ, 0 < δ →
      (initialProductLaw (g 0) N
          {Z : Config N | ∃ t ∈ softTimeInterval T,
              δ * Real.log N < |pairKernelAverage (O.P 0 t) Z|}).toReal
        ≤ C' * (1 + Real.log (1 / d)) ^ 2 / (δ * Real.log N) ^ 4 := by
  obtain ⟨C₄, hC₄0, hfour⟩ := sdsc_fourth_final C C₁ hC₁
  set S : ℝ := ∑' j : ℕ, 256 * ((j : ℝ) + 1) ^ 8 / 2 ^ j with hSdef
  have hSnn : 0 ≤ S := tsum_nonneg fun j => by positivity
  refine ⟨C₄ * S, mul_nonneg hC₄0 hSnn, ?_⟩
  intro d T χ g Φ h O N hN2 hN δ hδ
  have hd : 0 < d := h.d_pos
  have hTpos : 0 < T := h.T_pos
  have h0 : (0 : ℝ) ∈ softTimeInterval T := ⟨le_rfl, hTpos.le⟩
  haveI : IsProbabilityMeasure (vlasovMeasure g 0) := h.prob 0 h0
  haveI : IsProbabilityMeasure (initialProductLaw (g 0) N) := by
    show IsProbabilityMeasure (Measure.pi fun _ : Fin N => vlasovMeasure g 0)
    infer_instance
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hlog : 0 < Real.log N := Real.log_pos hN1
  have ha : 0 < δ * Real.log N := mul_pos hδ hlog
  set a := δ * Real.log N with ha_def
  set μ := initialProductLaw (g 0) N with hμdef
  have hC₁d : 0 ≤ C₁ / d := div_nonneg hC₁ hd.le
  set X : ℝ → Config N → ℝ := fun u Z => pairKernelAverage (O.P 0 u) Z with hXdef
  have hXcont : ∀ Z : Config N, ContinuousOn (fun u => X u Z) (softTimeInterval T) := by
    intro Z
    refine sdsc_pkA_contOn (fun u x y => O.P 0 u x y) (fun x y => ?_) Z
    have hc : ContinuousOn (fun p : (ℝ × ℝ) × (Phase × Phase) => O.P p.1.1 p.1.2 p.2.1 p.2.2)
        ((softTimeInterval T ×ˢ softTimeInterval T) ×ˢ (Set.univ : Set (Phase × Phase))) := O.P_cont
    have hmap : ContinuousOn (fun u : ℝ => (((0 : ℝ), u), (x, y))) (softTimeInterval T) :=
      ((continuous_const.prodMk continuous_id).prodMk continuous_const).continuousOn
    have hmaps : MapsTo (fun u : ℝ => (((0 : ℝ), u), (x, y))) (softTimeInterval T)
        ((softTimeInterval T ×ˢ softTimeInterval T) ×ˢ (Set.univ : Set (Phase × Phase))) :=
      fun u hu => ⟨⟨h0, hu⟩, Set.mem_univ _⟩
    exact hc.comp hmap hmaps
  have hX0 : ∀ Z : Config N, X 0 Z = 0 := by
    intro Z
    have hz : O.P 0 0 = fun _ _ => 0 := funext fun x => funext fun y => O.P_diag 0 h0 x y
    show pairKernelAverage (O.P 0 0) Z = 0
    rw [hz]
    unfold pairKernelAverage
    simp
  have hXcontZ : ∀ t ∈ softTimeInterval T, Continuous (fun Z : Config N => X t Z) := fun t ht =>
    sdsc_pkA_contZ (O.P 0 t) (O.P_C1 0 h0 t ht).continuous
  have hXbd : ∀ t ∈ softTimeInterval T, ∀ Z : Config N, |X t Z| ≤ N * (C₁ / d) := fun t ht Z =>
    sdsc_pkA_abs_le (O.P 0 t) hC₁d (fun x y => O.P_sup 0 h0 t ht x y) Z
  -- weights `W j = (1/4)(1/(j+1)²)` and grid `Δ j = T/2^j`
  set W : ℕ → ℝ := fun j => (1 / 4 : ℝ) * (1 / ((j : ℝ) + 1) ^ 2) with hWdef
  have hW0 : ∀ j, 0 < W j := fun j => by simp only [hWdef]; positivity
  have hWS : Summable W := sdsc_W_hasSum.summable
  have hWsum : ∑' j, W j ≤ 1 := by
    have := sdsc_W_hasSum.tsum_eq
    simp only [hWdef]
    rw [this]
    nlinarith [Real.pi_le_four, Real.pi_pos]
  set Δ : ℕ → ℝ := fun j => T / 2 ^ j with hΔdef
  have hΔpos : ∀ j, 0 < Δ j := fun j => by simp only [hΔdef]; positivity
  set A : ℕ → Set (Config N) := fun j => ⋃ k ∈ Finset.range (2 ^ j),
    {Z | W j * a < |X (((k : ℝ) + 1) * Δ j) Z - X ((k : ℝ) * Δ j) Z|} with hAdef
  have hcover : {Z : Config N | ∃ t ∈ softTimeInterval T, a < |X t Z|} ⊆ ⋃ j, A j := by
    rintro Z ⟨t, ht, hlt⟩
    obtain ⟨j, k, hk, hlt'⟩ := sdsc_chain T hTpos (fun u => X u Z) (hX0 Z) a ha W
      (fun j => (hW0 j).le) hWS hWsum t ht (hXcont Z t ht) hlt
    exact Set.mem_iUnion.2 ⟨j, Set.mem_iUnion₂.2 ⟨k, Finset.mem_range.2 hk, hlt'⟩⟩
  -- one piece: Markov with the fourth moment bound
  have hpiece : ∀ j k : ℕ, k < 2 ^ j → μ {Z | W j * a < |X (((k : ℝ) + 1) * Δ j) Z - X ((k : ℝ) * Δ j) Z|}
      ≤ ENNReal.ofReal (C₄ * ((1 + Real.log (1 / d)) * Δ j) ^ 2 / (W j * a) ^ 4) := by
    intro j k hk
    have hk1 : k + 1 ≤ 2 ^ j := hk
    have hk1' : (k : ℝ) + 1 ≤ 2 ^ j := by exact_mod_cast hk1
    have htT : ((k : ℝ) + 1) * Δ j ≤ T := by
      calc ((k : ℝ) + 1) * Δ j ≤ 2 ^ j * Δ j := mul_le_mul_of_nonneg_right hk1' (hΔpos j).le
        _ = T := by simp only [hΔdef]; field_simp
    have hs : (k : ℝ) * Δ j ∈ softTimeInterval T :=
      ⟨mul_nonneg (Nat.cast_nonneg k) (hΔpos j).le,
        (mul_le_mul_of_nonneg_right (by linarith) (hΔpos j).le).trans htT⟩
    have ht : ((k : ℝ) + 1) * Δ j ∈ softTimeInterval T :=
      ⟨mul_nonneg (by positivity) (hΔpos j).le, htT⟩
    have hdiff : |((k : ℝ) + 1) * Δ j - (k : ℝ) * Δ j| = Δ j := by
      rw [show ((k : ℝ) + 1) * Δ j - (k : ℝ) * Δ j = Δ j by ring]
      exact abs_of_pos (hΔpos j)
    have hf := hfour d T χ g Φ h O N hN ((k : ℝ) * Δ j) hs (((k : ℝ) + 1) * Δ j) ht
    rw [hdiff] at hf
    have hcont : Continuous (fun Z : Config N => X (((k : ℝ) + 1) * Δ j) Z - X ((k : ℝ) * Δ j) Z) :=
      (hXcontZ _ ht).sub (hXcontZ _ hs)
    have hbd : ∀ Z : Config N, |X (((k : ℝ) + 1) * Δ j) Z - X ((k : ℝ) * Δ j) Z| ≤ 2 * (N * (C₁ / d)) :=
      fun Z => (abs_sub _ _).trans (by linarith [hXbd _ ht Z, hXbd _ hs Z])
    have hmk := sdsc_markov μ hcont hbd (c := W j * a) (mul_pos (hW0 j) ha)
    refine hmk.trans (ENNReal.ofReal_le_ofReal ?_)
    apply div_le_div_of_nonneg_right _ (pow_nonneg (mul_pos (hW0 j) ha).le 4)
    exact hf
  -- one level: `2^j` cells
  have hlevel : ∀ j, μ (A j) ≤ ENNReal.ofReal ((2 : ℝ) ^ j * (C₄ * ((1 + Real.log (1 / d)) * Δ j) ^ 2 / (W j * a) ^ 4)) := by
    intro j
    calc μ (A j) ≤ ∑ k ∈ Finset.range (2 ^ j),
          μ {Z | W j * a < |X (((k : ℝ) + 1) * Δ j) Z - X ((k : ℝ) * Δ j) Z|} :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ _k ∈ Finset.range (2 ^ j),
          ENNReal.ofReal (C₄ * ((1 + Real.log (1 / d)) * Δ j) ^ 2 / (W j * a) ^ 4) :=
          Finset.sum_le_sum fun k hk => hpiece j k (Finset.mem_range.1 hk)
      _ = ENNReal.ofReal ((2 : ℝ) ^ j * (C₄ * ((1 + Real.log (1 / d)) * Δ j) ^ 2 / (W j * a) ^ 4)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
          push_cast
          rfl
  -- closed form of the level constants
  have hcoeff : ∀ j : ℕ, (2 : ℝ) ^ j * (C₄ * ((1 + Real.log (1 / d)) * Δ j) ^ 2 / (W j * a) ^ 4)
      = C₄ * (1 + Real.log (1 / d)) ^ 2 * T ^ 2 / a ^ 4 * (256 * ((j : ℝ) + 1) ^ 8 / 2 ^ j) := by
    intro j
    simp only [hΔdef, hWdef]
    field_simp
    ring
  have hlevel_nn : ∀ j : ℕ, 0 ≤ (2 : ℝ) ^ j * (C₄ * ((1 + Real.log (1 / d)) * Δ j) ^ 2 / (W j * a) ^ 4) :=
    fun j => mul_nonneg (by positivity)
      (div_nonneg (mul_nonneg hC₄0 (sq_nonneg _)) (pow_nonneg (mul_pos (hW0 j) ha).le 4))
  have hlevel_sum : Summable (fun j : ℕ => (2 : ℝ) ^ j * (C₄ * ((1 + Real.log (1 / d)) * Δ j) ^ 2 / (W j * a) ^ 4)) := by
    refine ((sdsc_h_summable.mul_left (C₄ * (1 + Real.log (1 / d)) ^ 2 * T ^ 2 / a ^ 4))).congr (fun j => ?_)
    exact (hcoeff j).symm
  have hmain : μ {Z : Config N | ∃ t ∈ softTimeInterval T, a < |X t Z|}
      ≤ ENNReal.ofReal (C₄ * (1 + Real.log (1 / d)) ^ 2 * T ^ 2 / a ^ 4 * ∑' j : ℕ, 256 * ((j : ℝ) + 1) ^ 8 / 2 ^ j) := by
    calc μ {Z : Config N | ∃ t ∈ softTimeInterval T, a < |X t Z|} ≤ μ (⋃ j, A j) := measure_mono hcover
      _ ≤ ∑' j, μ (A j) := measure_iUnion_le _
      _ ≤ ∑' j, ENNReal.ofReal ((2 : ℝ) ^ j * (C₄ * ((1 + Real.log (1 / d)) * Δ j) ^ 2 / (W j * a) ^ 4)) :=
          ENNReal.tsum_le_tsum hlevel
      _ = ENNReal.ofReal (∑' j, (2 : ℝ) ^ j * (C₄ * ((1 + Real.log (1 / d)) * Δ j) ^ 2 / (W j * a) ^ 4)) :=
          (ENNReal.ofReal_tsum_of_nonneg hlevel_nn hlevel_sum).symm
      _ = ENNReal.ofReal (C₄ * (1 + Real.log (1 / d)) ^ 2 * T ^ 2 / a ^ 4 * ∑' j : ℕ, 256 * ((j : ℝ) + 1) ^ 8 / 2 ^ j) := by
          rw [tsum_congr hcoeff, tsum_mul_left]
  -- the final constant: `T² ≤ 1`
  have hSnn' : 0 ≤ ∑' j : ℕ, 256 * ((j : ℝ) + 1) ^ 8 / 2 ^ j := hSnn
  have hT2 : T ^ 2 ≤ 1 := by nlinarith [h.C_one, h.T_pos, h.T_small]
  have hV0 : 0 ≤ C₄ * (∑' j : ℕ, 256 * ((j : ℝ) + 1) ^ 8 / 2 ^ j) * (1 + Real.log (1 / d)) ^ 2 / a ^ 4 :=
    div_nonneg (mul_nonneg (mul_nonneg hC₄0 hSnn') (sq_nonneg _)) (by positivity)
  refine ENNReal.toReal_le_of_le_ofReal hV0 (hmain.trans (ENNReal.ofReal_le_ofReal ?_))
  have key : C₄ * (1 + Real.log (1 / d)) ^ 2 * T ^ 2 / a ^ 4 * (∑' j : ℕ, 256 * ((j : ℝ) + 1) ^ 8 / 2 ^ j)
      = (C₄ * (∑' j : ℕ, 256 * ((j : ℝ) + 1) ^ 8 / 2 ^ j) * (1 + Real.log (1 / d)) ^ 2 / a ^ 4) * T ^ 2 := by
    ring
  rw [key]
  exact mul_le_of_le_one_right hV0 hT2

end RieszChaos.ProofsB
