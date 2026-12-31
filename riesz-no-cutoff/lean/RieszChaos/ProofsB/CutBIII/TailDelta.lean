module

public import RieszChaos.ProofsB.CutBIII.SymbolGrowth
public import RieszChaos.ProofsB.CutBIII.MomentCrude
public import RieszChaos.ProofsB.S11.GoodComplement.BadBoundCore
public import RieszChaos.ProofsB.S10.R1.R1LeafQ
public import RieszChaos.ProofsB.S10.AllR.S10AllRMeas
public import RieszChaos.ProofsB.S11.Fields.TinyBounds

/-!
# First moment of `predictionDelta` and field bounds for arbitrary `D`
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.CutBIII

open RieszChaos
open RieszChaos.ProofsB
open RieszChaos.ProofsB.S11
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S10.R1

lemma lintegral_le_rpow_of_lintegral_rpow_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (hmeas : Measurable f) (hnn : ∀ x, 0 ≤ f x)
    {p C : ℝ} (hp : 0 < p) (hp1 : 1 ≤ p) (hC0 : 0 ≤ C)
    (h : ∫⁻ x, ENNReal.ofReal ((f x) ^ p) ∂μ ≤ ENNReal.ofReal C) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤
      ENNReal.ofReal (C ^ (1 / p : ℝ)) := by
  let F : Ω → ℝ≥0∞ := fun x => ENNReal.ofReal ((f x) ^ p)
  let G : Ω → ℝ≥0∞ := fun _ => 1
  have hFmeas : Measurable F :=
    ((Real.continuous_rpow_const hp.le).measurable.comp hmeas).ennreal_ofReal
  have hinv0 : 0 ≤ 1 / p := by positivity
  have hq0 : 0 ≤ 1 - 1 / p := by
    have hinv1 : 1 / p ≤ 1 := by
      rw [div_le_one hp]
      exact hp1
    linarith
  have hsumexp : 1 / p + (1 - 1 / p) = 1 := by ring
  have hHolder := ENNReal.lintegral_mul_norm_pow_le (μ := μ) (f := F) (g := G)
    hFmeas.aemeasurable (measurable_const : Measurable G).aemeasurable
    (p := 1 / p) (q := 1 - 1 / p) hinv0 hq0 hsumexp
  have hLHS : (fun x => F x ^ (1 / p : ℝ) * G x ^ (1 - 1 / p : ℝ)) =
      fun x => ENNReal.ofReal (f x) := by
    funext x
    dsimp [F, G]
    rw [ENNReal.one_rpow, mul_one]
    have hfn : 0 ≤ f x := hnn x
    have hpow : ((f x) ^ p) ^ (1 / p : ℝ) = f x := by
      rw [← Real.rpow_mul hfn, mul_one_div_cancel hp.ne', Real.rpow_one]
    calc ENNReal.ofReal ((f x) ^ p) ^ (1 / p : ℝ)
        = ENNReal.ofReal (((f x) ^ p) ^ (1 / p : ℝ)) :=
          ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hfn p) hinv0
      _ = ENNReal.ofReal (f x) := by rw [hpow]
  rw [hLHS] at hHolder
  have hFint : (∫⁻ x, F x ∂μ) ^ (1 / p : ℝ) ≤
      (ENNReal.ofReal C) ^ (1 / p : ℝ) :=
    ENNReal.rpow_le_rpow h hinv0
  have hGint : ∫⁻ x : Ω, G x ∂μ = 1 := by simp [G]
  have hGpow : (∫⁻ x : Ω, G x ∂μ) ^ (1 - 1 / p : ℝ) = 1 := by
    rw [hGint, ENNReal.one_rpow]
  have hCr : (ENNReal.ofReal C) ^ (1 / p : ℝ) =
      ENNReal.ofReal (C ^ (1 / p : ℝ)) :=
    ENNReal.ofReal_rpow_of_nonneg hC0 hinv0
  calc ∫⁻ x, ENNReal.ofReal (f x) ∂μ
      ≤ (∫⁻ x, F x ∂μ) ^ (1 / p : ℝ) * (∫⁻ x, G x ∂μ) ^ (1 - 1 / p : ℝ) :=
        hHolder
    _ = (∫⁻ x, F x ∂μ) ^ (1 / p : ℝ) := by rw [hGpow, mul_one]
    _ ≤ (ENNReal.ofReal C) ^ (1 / p : ℝ) := hFint
    _ = ENNReal.ofReal (C ^ (1 / p : ℝ)) := hCr

lemma integrable_and_integral_le_of_lintegral_ofReal_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → ℝ} (hmeas : Measurable f) (hnn : ∀ x, 0 ≤ f x)
    {C : ℝ} (hC0 : 0 ≤ C)
    (hlin : ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤ ENNReal.ofReal C) :
    Integrable f μ ∧ ∫ x, f x ∂μ ≤ C := by
  have hfin : ∫⁻ x, ENNReal.ofReal (f x) ∂μ < ⊤ :=
    lt_of_le_of_lt hlin ENNReal.ofReal_lt_top
  have hint : Integrable f μ := by
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hnn)]
    exact hfin
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn)
    hmeas.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hC0 hlin

theorem cutFieldBound_of_cutTrial (D : CutTrial) :
    ∃ CE : ℝ, 0 ≤ CE ∧ ∀ t ∈ profileTimeInterval D.T, ∀ x : Pos,
      ‖rieszField D.α D.g t x‖ ≤ CE := by
  rcases D.regime with ⟨hFg, hbase, hreg1⟩ | ⟨hm, ha⟩
  · refine ⟨profileFieldBound hbase, profileFieldBound_nonneg hbase, ?_⟩
    intro t ht x
    exact norm_rieszField_le_profileFieldBound hbase ht x
  · let hf : FlatProfile D.α D.T D.g := flatProfile_of_cutMixture D.hT hm
    obtain ⟨CE, hCE0, hCE⟩ := zfl_exists_rieszFieldIter_bound D.hα hf 0
    refine ⟨CE, hCE0, fun t ht x => ?_⟩
    have h := hCE t ht x
    rwa [norm_iteratedFDeriv_zero] at h

lemma cutFieldContinuous_of_cutTrial (D : CutTrial) :
    ContinuousOn (fun p : ℝ × Pos => rieszField D.α D.g p.1 p.2)
      (profileTimeInterval D.T ×ˢ (Set.univ : Set Pos)) := by
  rcases D.regime with ⟨hFg, hbase, hreg1⟩ | ⟨hm, ha⟩
  · exact rieszField_continuousOn D.hα hbase.toC2
  · let hf : FlatProfile D.α D.T D.g := flatProfile_of_cutMixture D.hT hm
    exact RieszChaos.FlatM4.rieszField_continuousOn D.hα hf

set_option maxHeartbeats 790000 in
lemma cutKforce_L1_vlasov_of_decay (D : CutTrial) (hDecay : CutLawDecay D.T D.F)
    (hα2 : D.α ≤ 2) :
    ∃ C1 : ℝ, 0 ≤ C1 ∧ ∀ N : ℕ, 1 ≤ N → ∀ s ∈ Set.Icc (0 : ℝ) D.T,
      ∀ c : Phase,
        Integrable (fun z : Phase => Kforce D.α c z) (vlasovMeasure (D.F N) s) ∧
          (∫ z : Phase, Kforce D.α c z ∂(vlasovMeasure (D.F N) s)) ≤ C1 := by
  obtain ⟨Kr, hKr0, hKr⟩ :=
    cut_Kforce_rpow43_vlasovMeasure_le_of_decay (F := D.F) (α := D.α) (hF := hDecay) (hα := D.hα) (hα2 := hα2)
  let C1 : ℝ := Kr ^ (3 / 4 : ℝ)
  have hC10 : 0 ≤ C1 := Real.rpow_nonneg hKr0 _
  refine ⟨C1, hC10, fun N hN s hs c => ?_⟩
  have hpair : Measurable (fun z : Phase => ((c, z) : Phase × Phase)) :=
    measurable_const.prodMk measurable_id
  have hcomp := (Kforce_measurable D.α).comp hpair
  have hmeas : Measurable (fun z : Phase => Kforce D.α c z) := by
    simpa only [Function.comp_def, Prod.fst, Prod.snd] using hcomp
  haveI : IsProbabilityMeasure (vlasovMeasure (D.F N) s) :=
    hDecay.probability N hN s hs
  have hlin : ∫⁻ z : Phase, ENNReal.ofReal (Kforce D.α c z)
      ∂(vlasovMeasure (D.F N) s) ≤ ENNReal.ofReal C1 := by
    have h := lintegral_le_rpow_of_lintegral_rpow_le (μ := vlasovMeasure (D.F N) s)
      (f := fun z : Phase => Kforce D.α c z) hmeas (Kforce_nonneg D.α c)
      (p := 4 / 3) (by norm_num) (by norm_num) (C := Kr) hKr0 (hKr N hN s hs c)
    simpa [C1, show (1 : ℝ) / (4 / 3 : ℝ) = 3 / 4 by norm_num] using h
  exact integrable_and_integral_le_of_lintegral_ofReal_le hmeas
    (Kforce_nonneg D.α c) hC10 hlin

lemma cutKforce_L1_pair_of_decay (D : CutTrial) (hDecay : CutLawDecay D.T D.F)
    (hα2 : D.α ≤ 2) :
    ∃ C2 : ℝ, 0 ≤ C2 ∧ ∀ N : ℕ, 1 ≤ N → ∀ s ∈ Set.Icc (0 : ℝ) D.T,
      ∀ a b : Fin N, a ≠ b →
        Integrable (fun Z : Config N => Kforce D.α (Z a) (Z b))
            (productLaw (D.F N) s N) ∧
          (∫ Z : Config N, Kforce D.α (Z a) (Z b)
            ∂(productLaw (D.F N) s N)) ≤ C2 := by
  obtain ⟨C1, hC10, hK1⟩ := cutKforce_L1_vlasov_of_decay D hDecay hα2
  refine ⟨C1, hC10, fun N hN s hs a b hab => ?_⟩
  haveI : IsProbabilityMeasure (vlasovMeasure (D.F N) s) :=
    hDecay.probability N hN s hs
  haveI : IsProbabilityMeasure (productLaw (D.F N) s N) := by
    rw [productLaw_eq_pi]
    infer_instance
  have hfar : ∀ c : Phase,
      ∫⁻ z : Phase, KforceE D.α z c ∂(vlasovMeasure (D.F N) s) ≤
        ENNReal.ofReal C1 := by
    intro c
    have hsymm : (fun z : Phase => KforceE D.α z c) =
        fun z : Phase => KforceE D.α c z := by
      funext z
      dsimp [KforceE]
      rw [Kforce_comm]
    rw [hsymm]
    simp only [KforceE]
    have h1 := hK1 N hN s hs c
    have hnn : ∀ z : Phase, 0 ≤ Kforce D.α c z := Kforce_nonneg D.α c
    rw [← ofReal_integral_eq_lintegral_ofReal h1.1 (Eventually.of_forall hnn)]
    exact ENNReal.ofReal_le_ofReal h1.2
  have hlin := RieszChaos.ProofsB.S10.R1.productLaw_left_le
    (f := D.F N) (s := s) (N := N) (a0 := b) (a1 := a) (Ne.symm hab)
    (fun z c => KforceE D.α z c) (KforceE_measurable D.α) hfar
  have hlin' : ∫⁻ Z : Config N, ENNReal.ofReal (Kforce D.α (Z a) (Z b))
      ∂(productLaw (D.F N) s N) ≤ ENNReal.ofReal C1 := by
    simpa [KforceE] using hlin
  exact integrable_and_integral_le_of_lintegral_ofReal_le
    (measurable_config_Kforce_real D.α a b) (fun Z => Kforce_nonneg D.α _ _)
    hC10 hlin'

set_option maxHeartbeats 500000 in
theorem predictionDelta_integral_bound (D : CutTrial)
    (hDecay : CutLawDecay D.T D.F) :
    ∃ CΔ : ℝ, 0 ≤ CΔ ∧ ∀ N : ℕ, 1 ≤ N → ∀ s ∈ Set.Icc (0 : ℝ) D.T,
      ∀ i : Fin N,
        Integrable (fun Z : Config N =>
            ‖S10.predictionDelta D.α D.g s N Z i‖) (productLaw (D.F N) s N) ∧
          (∫ Z : Config N, ‖S10.predictionDelta D.α D.g s N Z i‖
            ∂(productLaw (D.F N) s N)) ≤ CΔ := by
  have hα2 : D.α ≤ 2 := alpha_le_two_of_row_d_le D.hrow D.hd
  obtain ⟨CE, hCE0, hfield⟩ := cutFieldBound_of_cutTrial D
  have hfieldCont := cutFieldContinuous_of_cutTrial D
  obtain ⟨Cpair, hCpair0, hKpair⟩ := cutKforce_L1_pair_of_decay D hDecay hα2
  let CΔ : ℝ := Cpair + CE
  have hCΔ0 : 0 ≤ CΔ := add_nonneg hCpair0 hCE0
  refine ⟨CΔ, hCΔ0, fun N hN s hs i => ?_⟩
  haveI : IsProbabilityMeasure (vlasovMeasure (D.F N) s) :=
    hDecay.probability N hN s hs
  haveI : IsProbabilityMeasure (productLaw (D.F N) s N) := by
    rw [productLaw_eq_pi]
    infer_instance
  let μ := productLaw (D.F N) s N
  let g : Config N → ℝ := fun Z =>
    (1 / (N : ℝ)) * (∑ j ∈ Finset.univ.erase i, Kforce D.α (Z i) (Z j))
  have hsum_int : Integrable (fun Z : Config N =>
      ∑ j ∈ Finset.univ.erase i, Kforce D.α (Z i) (Z j)) μ := by
    refine integrable_finsetSum _ fun j hj => ?_
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    exact (hKpair N hN s hs i j (Ne.symm hji)).1
  have hg_int : Integrable g μ := by
    have h2 := hsum_int.const_mul (1 / (N : ℝ))
    simpa [g] using h2
  have hg_le : ∫ Z : Config N, g Z ∂μ ≤ Cpair := by
    have hsumInt : (∫ Z : Config N,
        ∑ j ∈ Finset.univ.erase i, Kforce D.α (Z i) (Z j) ∂μ) =
        ∑ j ∈ Finset.univ.erase i,
          ∫ Z : Config N, Kforce D.α (Z i) (Z j) ∂μ := by
      refine integral_finsetSum _ fun j hj => ?_
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      exact (hKpair N hN s hs i j (Ne.symm hji)).1
    have hsumLe : (∑ j ∈ Finset.univ.erase i,
          ∫ Z : Config N, Kforce D.α (Z i) (Z j) ∂μ) ≤
        ((Finset.univ.erase i).card : ℝ) * Cpair := by
      calc ∑ j ∈ Finset.univ.erase i,
            ∫ Z : Config N, Kforce D.α (Z i) (Z j) ∂μ
          ≤ ∑ _j ∈ Finset.univ.erase i, Cpair := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hji : j ≠ i := (Finset.mem_erase.mp hj).1
            exact (hKpair N hN s hs i j (Ne.symm hji)).2
        _ = ((Finset.univ.erase i).card : ℝ) * Cpair := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Finset.univ.erase i).card : ℝ) ≤ (N : ℝ) := by
      have h2 : (Finset.univ.erase i).card ≤ N := by
        calc (Finset.univ.erase i).card
            ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_erase_le
          _ = N := by simp
      exact_mod_cast h2
    have hsumLe2 : (∑ j ∈ Finset.univ.erase i,
          ∫ Z : Config N, Kforce D.α (Z i) (Z j) ∂μ) ≤ (N : ℝ) * Cpair :=
      hsumLe.trans (mul_le_mul_of_nonneg_right hcard hCpair0)
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    calc ∫ Z : Config N, g Z ∂μ
        = (1 / (N : ℝ)) * (∑ j ∈ Finset.univ.erase i,
            ∫ Z : Config N, Kforce D.α (Z i) (Z j) ∂μ) := by
          dsimp [g]
          rw [integral_const_mul, hsumInt]
      _ ≤ (1 / (N : ℝ)) * ((N : ℝ) * Cpair) :=
          mul_le_mul_of_nonneg_left hsumLe2 (by positivity)
      _ = Cpair := by field_simp [hNpos.ne']
  have hnewt : ∀ Z : Config N, ‖newtonAccel D.α N Z i‖ ≤ g Z := by
    intro Z
    unfold newtonAccel
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun j _ => ?_
    rfl
  have hΔ_meas : Measurable (fun Z : Config N =>
      ‖S10.predictionDelta D.α D.g s N Z i‖) := by
    have hNacc : Measurable (fun Z : Config N => newtonAccel D.α N Z i) :=
      RieszChaos.ProofsB.S10.measurable_newtonAccel N i
    have hfield_i : Measurable (fun Z : Config N =>
        rieszField D.α D.g s (position (Z i))) := by
      have hcont_fixed : Continuous (fun z : Phase =>
          rieszField D.α D.g s (position z)) := by
        have ht : s ∈ profileTimeInterval D.T := profileTimeInterval_subset hs
        have hcomp : ContinuousOn (fun z : Phase =>
            rieszField D.α D.g s (position z)) (Set.univ : Set Phase) := by
          have hmap : ContinuousOn (fun z : Phase => (s, position z))
              (Set.univ : Set Phase) :=
            (continuousOn_const.prodMk continuous_fst.continuousOn)
          have hmaps : Set.MapsTo (fun z : Phase => (s, position z))
              (Set.univ : Set Phase) (profileTimeInterval D.T ×ˢ (Set.univ : Set Pos)) := by
            intro z _
            exact ⟨ht, Set.mem_univ _⟩
          simpa [Function.comp_def] using hfieldCont.comp hmap hmaps
        exact continuousOn_univ.mp hcomp
      exact hcont_fixed.measurable.comp (measurable_pi_apply i)
    have hpd : Measurable (fun Z : Config N => S10.predictionDelta D.α D.g s N Z i) :=
      hNacc.sub hfield_i
    exact hpd.norm
  have hpoint : ∀ Z : Config N,
      ‖S10.predictionDelta D.α D.g s N Z i‖ ≤ g Z + CE := by
    intro Z
    unfold S10.predictionDelta
    have htri := norm_sub_le (newtonAccel D.α N Z i)
      (rieszField D.α D.g s (position (Z i)))
    have hE : ‖rieszField D.α D.g s (position (Z i))‖ ≤ CE :=
      hfield s (profileTimeInterval_subset hs) (position (Z i))
    have hgn := hnewt Z
    calc ‖newtonAccel D.α N Z i - rieszField D.α D.g s (position (Z i))‖
        ≤ ‖newtonAccel D.α N Z i‖ + ‖rieszField D.α D.g s (position (Z i))‖ := htri
      _ ≤ g Z + CE := add_le_add hgn hE
  have hgadd_int : Integrable (fun Z : Config N => g Z + CE) μ :=
    hg_int.add (integrable_const CE)
  have hΔ_int : Integrable (fun Z : Config N =>
      ‖S10.predictionDelta D.α D.g s N Z i‖) μ :=
    hgadd_int.mono' hΔ_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun Z => by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact hpoint Z)
  have hΔ_le : ∫ Z : Config N, ‖S10.predictionDelta D.α D.g s N Z i‖ ∂μ ≤ CΔ := by
    have hint := integral_mono hΔ_int hgadd_int hpoint
    have hdg : ∫ Z : Config N, (g Z + CE) ∂μ = (∫ Z, g Z ∂μ) + CE := by
      rw [integral_add hg_int (integrable_const CE)]
      rw [integral_const]
      simp
    calc ∫ Z : Config N, ‖S10.predictionDelta D.α D.g s N Z i‖ ∂μ
        ≤ ∫ Z : Config N, (g Z + CE) ∂μ := hint
      _ = (∫ Z, g Z ∂μ) + CE := hdg
      _ ≤ Cpair + CE := by linarith
      _ = CΔ := rfl
  exact ⟨hΔ_int, hΔ_le⟩

end RieszChaos.ProofsB.CutBIII
