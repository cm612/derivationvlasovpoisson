module

public import RieszChaos.ProofsB.CutTransport.FinA4

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.FinA

open RieszChaos
open RieszChaos.ProofsB
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S11
open RieszChaos.ProofsB.CutAssembly
open RieszChaos.ProofsB.GfsSplit
open RieszChaos.ProofsB.CutM1

/-- A map with `‖f z - f w‖ ≤ L ‖z - w‖` (`L ≥ 0`) has fderiv of norm at most `L`. -/
theorem fia_fderiv_norm_le (f : Phase → Pos) (L : ℝ) (hL : 0 ≤ L)
    (h : ∀ z w : Phase, ‖f z - f w‖ ≤ L * ‖z - w‖) (z : Phase) :
    ‖fderiv ℝ f z‖ ≤ L := by
  have hlip : LipschitzWith (Real.toNNReal L) f := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hL]
    exact h x y
  have := norm_fderiv_le_of_lipschitz ℝ hlip (x₀ := z)
  rwa [Real.coe_toNNReal _ hL] at this

/-- The growth structure of the cut slice `gfsSlice Aph δ` (exponent `0`, power
`N^(δ K)` with `K = k0 + k1` from the uniform polynomial bounds of `Aph`). -/
theorem fia_slice_growth (D : CutTrial) {Aph : ℝ → Phase → Pos}
    (hA : UniformPolynomialSymbolBounds D.T Aph) {δ : ℝ} (hδ : 0 < δ) :
    Nonempty (RieszChaos.ProofsB.CutBIII.CutSymbolGrowth D.T (gfsSlice Aph δ)) := by
  obtain ⟨k0, C0, hC0, hb0⟩ := hA.bound 0
  obtain ⟨k1, C1, hC1, hb1⟩ := hA.bound 1
  obtain ⟨M, hM⟩ := gfs_bump_lip
  set K : ℕ := k0 + k1 with hKdef
  have hk0 : k0 ≤ K := by omega
  have hk1 : k1 ≤ K := by omega
  have hM0 : (0 : ℝ) ≤ (M : ℝ) := NNReal.coe_nonneg M
  have hMC : (0 : ℝ) ≤ (M : ℝ) * C0 := mul_nonneg hM0 hC0
  have hX0 : (0 : ℝ) ≤ C0 + C1 + (M : ℝ) * C0 := by linarith
  have h3K : (0 : ℝ) ≤ 3 ^ K := by positivity
  refine ⟨{ exp := 0, differentiable := ?_, bound := ?_ }⟩
  · intro N _ t ht
    have hsm : ContDiff ℝ (⊤ : ℕ∞) (fun z => gfs_cut ((N : ℝ) ^ δ) z • Aph t z) :=
      (gfs_cut_contDiff _).smul (hA.smooth t ht)
    exact hsm.differentiable (by simp)
  · refine ⟨(C0 + C1 + (M : ℝ) * C0) * 3 ^ K, δ * (K : ℝ), mul_nonneg hX0 h3K, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with N hN
    intro t ht z
    have hN' : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := by linarith
    have hR1 : (1 : ℝ) ≤ (N : ℝ) ^ δ := Real.one_le_rpow hN' hδ.le
    have hRK : ((N : ℝ) ^ δ) ^ K = (N : ℝ) ^ (δ * (K : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN0]
    have hpow3 : (3 * (N : ℝ) ^ δ) ^ K = 3 ^ K * (N : ℝ) ^ (δ * (K : ℝ)) := by
      rw [mul_pow, hRK]
    have hXN : (0 : ℝ) ≤ (N : ℝ) ^ (δ * (K : ℝ)) := Real.rpow_nonneg hN0 _
    have hb0' : ∀ w : Phase, ‖Aph t w‖ ≤ C0 * japaneseBracket w ^ k0 := by
      intro w
      have := hb0 t ht w
      rwa [norm_iteratedFDeriv_zero] at this
    have hb1' : ∀ w : Phase, ‖fderiv ℝ (Aph t) w‖ ≤ C1 * japaneseBracket w ^ k1 := by
      intro w
      have := hb1 t ht w
      rwa [norm_iteratedFDeriv_one] at this
    have hAd : Differentiable ℝ (Aph t) := (hA.smooth t ht).differentiable (by simp)
    obtain ⟨hval, hlip⟩ := gfs_sym_bounds hM hAd hC0 hC1 hb0' hb1' hk0 hk1 hR1
    have hC0le : C0 ≤ C0 + C1 + (M : ℝ) * C0 := by linarith
    have hCle : C1 + (M : ℝ) * C0 ≤ C0 + C1 + (M : ℝ) * C0 := by linarith
    have hval_b : C0 * (3 * (N : ℝ) ^ δ) ^ K ≤
        (C0 + C1 + (M : ℝ) * C0) * 3 ^ K * (N : ℝ) ^ (δ * (K : ℝ)) := by
      rw [hpow3]
      have h1 : C0 * (3 ^ K * (N : ℝ) ^ (δ * (K : ℝ))) = (C0 * 3 ^ K) * (N : ℝ) ^ (δ * (K : ℝ)) := by
        ring
      rw [h1]
      refine mul_le_mul_of_nonneg_right ?_ hXN
      have h2 : C0 * 3 ^ K ≤ (C0 + C1 + (M : ℝ) * C0) * 3 ^ K :=
        mul_le_mul_of_nonneg_right hC0le h3K
      have h3 : (C0 + C1 + (M : ℝ) * C0) * 3 ^ K = (C0 + C1 + (M : ℝ) * C0) * 3 ^ K := rfl
      linarith
    have hL0 : (0 : ℝ) ≤ (C1 + (M : ℝ) * C0) * (3 * (N : ℝ) ^ δ) ^ K :=
      mul_nonneg (add_nonneg hC1 hMC) (pow_nonneg (by positivity) _)
    have hder_b : (C1 + (M : ℝ) * C0) * (3 * (N : ℝ) ^ δ) ^ K ≤
        (C0 + C1 + (M : ℝ) * C0) * 3 ^ K * (N : ℝ) ^ (δ * (K : ℝ)) := by
      rw [hpow3]
      have h1 : (C1 + (M : ℝ) * C0) * (3 ^ K * (N : ℝ) ^ (δ * (K : ℝ))) =
          ((C1 + (M : ℝ) * C0) * 3 ^ K) * (N : ℝ) ^ (δ * (K : ℝ)) := by ring
      rw [h1]
      refine mul_le_mul_of_nonneg_right ?_ hXN
      have h2 : (C1 + (M : ℝ) * C0) * 3 ^ K ≤ (C0 + C1 + (M : ℝ) * C0) * 3 ^ K :=
        mul_le_mul_of_nonneg_right hCle h3K
      exact h2
    simp only [pow_zero, mul_one]
    refine ⟨(hval z).trans hval_b, ?_⟩
    exact (fia_fderiv_norm_le (gfsSlice Aph δ N t) _ hL0 (fun x y => hlip x y) z).trans hder_b

/-- Item A4 (SD of the cut slice). -/
theorem fia_slice_sd (D : CutTrial) {Aph : ℝ → Phase → Pos}
    (hA : UniformPolynomialSymbolBounds D.T Aph) {δ : ℝ} (hδ : 0 < δ) :
    FiaSD D (gfsSlice Aph δ) := by
  refine ⟨fia_slice_growth D hA hδ, fun N _ => ?_⟩
  have hcl : Continuous (fun t : ℝ => flowClamp D.T t) :=
    continuous_const.max (continuous_const.min continuous_id)
  have hg : Continuous (fun q : ℝ × Phase => (flowClamp D.T q.1, q.2)) :=
    (hcl.comp continuous_fst).prodMk continuous_snd
  have hT : 0 < D.T := D.hT
  have hmaps : MapsTo (fun q : ℝ × Phase => (flowClamp D.T q.1, q.2))
      (univ : Set (ℝ × Phase)) (profileTimeInterval D.T ×ˢ (univ : Set Phase)) := by
    intro q _
    refine ⟨⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩, mem_univ _⟩
  have hAc : Continuous (fun q : ℝ × Phase => Aph (flowClamp D.T q.1) q.2) :=
    ContinuousOn.comp_continuous hA.continuous hg (fun q => hmaps (mem_univ q))
  have hcut : Continuous (fun q : ℝ × Phase => gfs_cut ((N : ℝ) ^ δ) q.2) :=
    (gfs_cut_contDiff _).continuous.comp continuous_snd
  show Continuous (fun q : ℝ × Phase => gfs_cut ((N : ℝ) ^ δ) q.2 • Aph (flowClamp D.T q.1) q.2)
  exact hcut.smul hAc

/-- Item A4 (`hInt` of `gfs_good_bound_symbol`) for the trial `D` with symbol `D.a`
and the slice `gfsSlice Aph δ`. -/
theorem fia_hInt (D : CutTrial) (n : ℕ) {Aph : ℝ → Phase → Pos}
    (hA : UniformPolynomialSymbolBounds D.T Aph) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) D.T, 1 ≤ N →
      ∀ i j : Fin N, i < j →
      IntervalIntegrable (fun u : ℝ => ∫ Z : Config N,
          gfsGoodIntegrand D (D.a N) n s i j u Z ∂(productLaw (D.F N) s N)) volume 0
          (signH D.row N) ∧
      (∀ u ∈ Icc (0 : ℝ) (signH D.row N), Integrable (fun Z : Config N =>
          gfsGoodIntegrand D (gfsSlice Aph δ N) n s i j u Z) (productLaw (D.F N) s N)) ∧
      (∀ u ∈ Icc (0 : ℝ) (signH D.row N), Integrable (fun Z : Config N =>
          gfsOffIntegrand D ((N : ℝ) ^ δ) (D.a N) n s i j u Z) (productLaw (D.F N) s N)) ∧
      IntervalIntegrable (fun u : ℝ => ∫ Z : Config N,
          gfsGoodIntegrand D (gfsSlice Aph δ N) n s i j u Z ∂(productLaw (D.F N) s N)) volume 0
          (signH D.row N) ∧
      IntervalIntegrable (fun u : ℝ => ∫ Z : Config N,
          gfsOffIntegrand D ((N : ℝ) ^ δ) (D.a N) n s i j u Z ∂(productLaw (D.F N) s N)) volume 0
          (signH D.row N) := by
  classical
  have hSDS : FiaSD D (gfsSlice Aph δ) := fia_slice_sd D hA hδ
  obtain ⟨expD, CD, KD, hCD0, hCDev⟩ := fia_cut_LT_crude_poly D D.a (fia_sd_trial D) n
  obtain ⟨expS, CS, KS, hCS0, hCSev⟩ := fia_cut_LT_crude_poly D (gfsSlice Aph δ) hSDS n
  have hIL := fia_intervalIntegrable_LT D D.a (fia_sd_trial D) n
  have hILS := fia_intervalIntegrable_LT D (gfsSlice Aph δ) hSDS n
  have hWD := m1_weighted_integrable_trial D expD
  have hWS := m1_weighted_integrable_trial D expS
  have hGm := m1_good_meas_of_trial D
  filter_upwards [hIL, hILS, hCDev, hCSev, hWD, hWS, hGm, eventually_ge_atTop 2]
    with N hILN hILSN hCDN hCSN hWDN hWSN hGmN hN2
  intro s hs _ i j hij
  have hN : 1 ≤ N := by omega
  have hij' : i ≠ j := ne_of_lt hij
  have hgm := hGmN s hs
  have hgoodM : Measurable (fun Z : Config N =>
      goodIndRow D.α D.T D.g D.χ D.row D.flow s N Z) := goodIndRow_measurable hgm
  have hgoodP : Measurable (fun p : Config N × ℝ =>
      goodIndRow D.α D.T D.g D.χ D.row D.flow s N p.1) := hgoodM.comp measurable_fst
  have hg0 : ∀ Z : Config N, ∀ u ∈ Set.Icc (0 : ℝ) (signH D.row N),
      0 ≤ goodIndRow D.α D.T D.g D.χ D.row D.flow s N Z := fun Z _ _ => goodIndRow_nonneg Z
  have hg1 : ∀ Z : Config N, ∀ u ∈ Set.Icc (0 : ℝ) (signH D.row N),
      goodIndRow D.α D.T D.g D.χ D.row D.flow s N Z ≤ 1 := fun Z _ _ =>
    (goodIndRow_mem_Icc (α := D.α) (T := D.T) (f := D.g) (χ := D.χ) (row := D.row)
      (flow := D.flow) (s := s) (N := N) Z).2
  have hWintD := hWDN s hs
  have hWintS := hWSN s hs
  have hcD : ∀ u ∈ Set.Icc (0 : ℝ) (signH D.row N), ∀ Z : Config N,
      |cut_LT D.flow (D.a N) D.χ D.row n s i j u Z| ≤
        CD * (N : ℝ) ^ KD * cutCrudeWeight expD Z * crudeH D.α Z :=
    fun u hu Z => hCDN s hs i j hij' u hu Z
  have hcS : ∀ u ∈ Set.Icc (0 : ℝ) (signH D.row N), ∀ Z : Config N,
      |cut_LT D.flow (gfsSlice Aph δ N) D.χ D.row n s i j u Z| ≤
        CS * (N : ℝ) ^ KS * cutCrudeWeight expS Z * crudeH D.α Z :=
    fun u hu Z => hCSN s hs i j hij' u hu Z
  -- the ball event and the off-part weight, jointly measurable in `(Z, u)`
  have hP1 : Measurable (fun p : Config N × ℝ =>
      predictedPath D.α D.χ D.row D.flow.Φ n s N i j i p.2 p.1) :=
    m1_measurable_predictedPath_swap D s n i j i
  have hP2 : Measurable (fun p : Config N × ℝ =>
      predictedPath D.α D.χ D.row D.flow.Φ n s N i j j p.2 p.1) :=
    m1_measurable_predictedPath_swap D s n i j j
  have hset : MeasurableSet {q : Config N × ℝ | gfsBall D ((N : ℝ) ^ δ) n s i j q.2 q.1} := by
    unfold gfsBall
    exact (measurableSet_lt hP1.norm measurable_const).inter
      (measurableSet_lt hP2.norm measurable_const)
  let gZ : Config N → ℝ → ℝ := fun Z v =>
    if gfsBall D ((N : ℝ) ^ δ) n s i j v Z then 0 else
      goodIndRow D.α D.T D.g D.χ D.row D.flow s N Z
  have hgZm : Measurable (fun p : Config N × ℝ => gZ p.1 p.2) :=
    Measurable.ite (p := fun q : Config N × ℝ => gfsBall D ((N : ℝ) ^ δ) n s i j q.2 q.1)
      hset measurable_const hgoodP
  have hg0' : ∀ Z : Config N, ∀ v ∈ Set.Icc (0 : ℝ) (signH D.row N), 0 ≤ gZ Z v := by
    intro Z v _
    simp only [gZ]
    split_ifs
    · exact le_refl _
    · exact goodIndRow_nonneg Z
  have hg1' : ∀ Z : Config N, ∀ v ∈ Set.Icc (0 : ℝ) (signH D.row N), gZ Z v ≤ 1 := by
    intro Z v _
    simp only [gZ]
    split_ifs
    · exact zero_le_one
    · exact (goodIndRow_mem_Icc (α := D.α) (T := D.T) (f := D.g) (χ := D.χ) (row := D.row)
        (flow := D.flow) (s := s) (N := N) Z).2
  have hoffeq : ∀ (u : ℝ) (Z : Config N),
      gfsOffIntegrand D ((N : ℝ) ^ δ) (D.a N) n s i j u Z =
        gZ Z u * ((1 - cutEta D.χ D.row N u * cutSwitch D.χ D.row i j Z) *
          |cut_LT D.flow (D.a N) D.χ D.row n s i j u Z|) := by
    intro u Z
    simp only [gZ, gfsOffIntegrand, gfsGoodIntegrand]
    split_ifs <;> ring
  refine ⟨(hILN s hs i j hij').1, ?_, ?_, (hILSN s hs i j hij').1, ?_⟩
  · intro u hu
    exact fia_integrable_weighted_u D (gfsSlice Aph δ) hSDS n hN hN2 hs i j hij' hCS0 hcS
      hWintS (fun Z _ => goodIndRow D.α D.T D.g D.χ D.row D.flow s N Z) hgoodP
      (fun Z _ _ => goodIndRow_nonneg Z)
      (fun Z _ _ => (goodIndRow_mem_Icc (α := D.α) (T := D.T) (f := D.g) (χ := D.χ)
        (row := D.row) (flow := D.flow) (s := s) (N := N) Z).2) u hu
  · intro u hu
    refine (fia_integrable_weighted_u D D.a (fia_sd_trial D) n hN hN2 hs i j hij' hCD0 hcD
      hWintD gZ hgZm hg0' hg1' u hu).congr (Eventually.of_forall fun Z => ?_)
    exact (hoffeq u Z).symm
  · have key : (fun u : ℝ => ∫ Z : Config N, gfsOffIntegrand D ((N : ℝ) ^ δ) (D.a N) n s i j u Z
        ∂(productLaw (D.F N) s N)) =
        (fun u : ℝ => ∫ Z : Config N, gZ Z u * ((1 - cutEta D.χ D.row N u *
          cutSwitch D.χ D.row i j Z) * |cut_LT D.flow (D.a N) D.χ D.row n s i j u Z|)
          ∂(productLaw (D.F N) s N)) :=
      funext fun u => integral_congr_ae (Eventually.of_forall fun Z => hoffeq u Z)
    rw [key]
    exact fia_intervalIntegrable_weighted D D.a (fia_sd_trial D) n hN hN2 hs i j hij' hCD0 hcD
      hWintD gZ hgZm hg0' hg1'

end RieszChaos.ProofsB.FinA
