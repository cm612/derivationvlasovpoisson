module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.S9.A4VlasovFrame
public import RieszChaos.ProofsB.Cut.PathTrial
public import RieszChaos.Proofs.VlasovFrame
public import RieszChaos.ProofsB.S3.MixAdapters.MixSummary
public import RieszChaos.ProofsB.S3.GoodRowUniform
public import RieszChaos.ProofsB.S3.MixGoodConstMain
public import RieszChaos.ProofsB.TwoLaw.TwoLawBaseProfile

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal

namespace RieszChaos.ProofsB.TwoLaw

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
open RieszChaos.ProofsB.MixAdapters

/-! ### Good-row congruence: the good event only reads the flow on the profile interval -/

lemma gp_flow_agree {α T : ℝ} {g : ℝ → Phase → ℝ} (hs : SgcPath α T g)
    (Φ Ψ : ℝ → ℝ → Phase → Phase) (hΦ : IsVlasovCharacteristicFamily α T g Φ)
    (hΨ : IsVlasovCharacteristicFamily α T g Ψ) {t s : ℝ}
    (ht : t ∈ profileTimeInterval T) (hs' : s ∈ profileTimeInterval T) (z : Phase) :
    Φ t s z = Ψ t s z := by
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hs.hT]⟩
  have hf := gp_char_forward hs hΦ hΨ t ht
  have hb := gp_char_backward hs hΦ hΨ s hs'
  rw [← hΦ.composition t ht 0 h0 s hs' z, ← hΨ.composition t ht 0 h0 s hs' z, hf, hb]

lemma gp_signH_bounds {row : ScalesRow} (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N) :
    0 ≤ signH row N ∧ signH row N ≤ 1 := by
  have hh : (0 : ℝ) ≤ (row.h : ℝ) := by
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  unfold signH lengthScale
  exact ⟨Real.rpow_nonneg (by positivity) _, Real.rpow_le_one_of_one_le_of_nonpos hN' (by linarith)⟩

lemma gp_offset_eq {α T : ℝ} {g : ℝ → Phase → ℝ} (hs : SgcPath α T g)
    {flow₁ flow₂ : IndependentVlasovFlow α T g} {s H : ℝ} (hs' : s ∈ Icc (0 : ℝ) T)
    (hH1 : H ≤ 1) :
    ∀ u ∈ Icc (0 : ℝ) H, ∀ z : Phase, flow₁.Φ (s + u) s z = flow₂.Φ (s + u) s z := by
  intro u hu z
  have hsP : s ∈ profileTimeInterval T := ⟨hs'.1, by linarith [hs'.2]⟩
  have hs2 : s + u ∈ profileTimeInterval T :=
    ⟨by linarith [hs'.1, hu.1], by linarith [hs'.2, hu.2]⟩
  exact gp_flow_agree hs flow₁.Φ flow₂.Φ flow₁.characteristic flow₂.characteristic hs2 hsP z

lemma gp_rowGood_congr {C α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow₁ flow₂ : IndependentVlasovFlow α T f} {s : ℝ} {N : ℕ}
    (hΦ : ∀ u ∈ Icc (0 : ℝ) (signH row N), ∀ z : Phase, flow₁.Φ (s + u) s z = flow₂.Φ (s + u) s z)
    (hH0 : 0 ≤ signH row N) (j : Fin 2) (i j₁ j₂ : Fin N) (Z : Config N) :
    PredictionRowGoodAt C α T f χ row flow₁ s N j i j₁ j₂ Z ↔
      PredictionRowGoodAt C α T f χ row flow₂ s N j i j₁ j₂ Z := by
  have hHS : predictionHSum row N (predictionRadii row N j) flow₁.Φ s i j₁ j₂ Z =
      predictionHSum row N (predictionRadii row N j) flow₂.Φ s i j₁ j₂ Z := by
    unfold predictionHSum
    refine Finset.sum_congr rfl fun l _ => ?_
    unfold predictionH
    congr 1
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le hH0] at hu
    simp only [predictionMAt, independentRel, hΦ u hu]
  have hF : ∀ u ∈ Icc (0 : ℝ) (signH row N),
      predictionForceProcess α T χ f row flow₁ s N (predictionRadii row N j) i j₁ j₂ u Z =
      predictionForceProcess α T χ f row flow₂ s N (predictionRadii row N j) i j₁ j₂ u Z := by
    intro u hu
    unfold predictionForceProcess
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [Set.uIcc_of_le hu.1] at hr
    have hr' : r ∈ Icc (0 : ℝ) (signH row N) := ⟨hr.1, le_trans hr.2 hu.2⟩
    unfold predictionForceIntegrand
    split_ifs with hP
    · simp only [predictionForceSum, independentRel, independentPath, hΦ r hr']
    · rfl
  simp only [PredictionRowGoodAt]
  constructor
  · intro h u hu
    have h' := h u hu
    rw [hHS, hF u hu] at h'
    exact h'
  · intro h u hu
    have h' := h u hu
    rw [← hHS, ← hF u hu] at h'
    exact h'

lemma gp_goodRow_congr {C α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow₁ flow₂ : IndependentVlasovFlow α T f} {s : ℝ} {N : ℕ} {Z : Config N}
    (hΦ : ∀ u ∈ Icc (0 : ℝ) (signH row N), ∀ z : Phase, flow₁.Φ (s + u) s z = flow₂.Φ (s + u) s z)
    (hH0 : 0 ≤ signH row N) :
    PredictionGoodRow C α T f χ row flow₁ s N Z ↔ PredictionGoodRow C α T f χ row flow₂ s N Z :=
  ⟨fun h j i j₁ j₂ => (gp_rowGood_congr hΦ hH0 j i j₁ j₂ Z).1 (h j i j₁ j₂),
   fun h j i j₁ j₂ => (gp_rowGood_congr hΦ hH0 j i j₁ j₂ Z).2 (h j i j₁ j₂)⟩

/-- The mixture good-row bound for an arbitrary framed flow of the same profile. -/
theorem gp_mix_good_row (D : CutTrial) (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    {χ : ℝ → ℝ} {flow : IndependentVlasovFlow D.α D.T D.g} {row : ScalesRow}
    (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) ≤ 2 - D.α) (hχ : SmoothCutoff χ) (A : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) D.T,
      (productLaw (if N = 0 then D.g else D.F N) s N).real
        {Z : Config N | ¬ PredictionGoodRow 1 D.α D.T D.g χ row flow s N Z}
        ≤ (N : ℝ) ^ (-A) := by
  have key := mix_good_const { D with χ := χ, row := row, hrow := hrow, hd := hd, hχ := hχ } 1
    one_pos (max A 1) (lt_of_lt_of_le one_pos (le_max_right _ _))
  filter_upwards [key, eventually_ge_atTop 1] with N hk hN1
  intro s hs
  have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hcongr : ∀ Z : Config N, PredictionGoodRow 1 D.α D.T D.g χ row flow s N Z ↔
      PredictionGoodRow 1 D.α D.T D.g χ row D.flow s N Z := fun Z =>
    gp_goodRow_congr (gp_offset_eq (cut_path_trial D) hs (gp_signH_bounds hrow hN1).2)
      (gp_signH_bounds hrow hN1).1
  have hset : {Z : Config N | ¬ PredictionGoodRow 1 D.α D.T D.g χ row flow s N Z} =
      {Z : Config N | ¬ PredictionGoodRow 1 D.α D.T D.g χ row D.flow s N Z} :=
    Set.ext fun Z => not_congr (hcongr Z)
  rw [if_neg (by omega : N ≠ 0), hset]
  exact (hk s hs).trans (Real.rpow_le_rpow_of_exponent_le hN1' (by linarith [le_max_left A 1]))

/-- A `CutTrial` in the mixture regime gives the sampling-law pack with `lawN 0 = g` and `lawN N = F N`. -/
theorem gpack_of_mixture (D : CutTrial) (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) :
    ∃ lawD, GPack D.α D.T D.g (fun N => if N = 0 then D.g else D.F N) lawD := by
  obtain ⟨G, hpos, hcd, hint, hmass, hsch, _, _, hFeq⟩ := hm.mixture
  have hF' : ∀ N t z, t ∈ profileTimeInterval D.T →
      D.F N t z = (1 - mixWeight N) * D.g t z + mixWeight N * G (D.flow.Φ 0 t z) :=
    fun N t z ht => by simpa [mixWeight] using hFeq N t z ht
  have hMLB : MixLawBounds D.α D.T D.g D.flow.Φ D.F G :=
    mixLawBounds_of_cutMixture D hm hpos hcd hint hmass hsch hF'
  have h0 : (0 : ℝ) ∈ profileTimeInterval D.T := ⟨le_rfl, by linarith [D.hT]⟩
  have hs : SgcPath D.α D.T D.g := cut_path_trial D
  have hc0 : ∀ t ∈ profileTimeInterval D.T, ∀ z : Phase, 0 ≤ mixComp G D.flow.Φ t z :=
    fun t _ z => (hpos _).le
  have hgc : ∀ t ∈ profileTimeInterval D.T, Continuous (D.g t) :=
    fun t ht => (hm.schwartz.contDiff t ht).continuous
  have hgn : ∀ t ∈ profileTimeInterval D.T, ∀ z : Phase, 0 ≤ D.g t z :=
    fun t ht z => hm.nonnegative t ht z
  obtain ⟨Cg, hCg0, hgd⟩ := gen_decay_schwartz hm.schwartz hgn 8
  obtain ⟨Cc, hCc0, hcd8⟩ := hMLB.comp_decay 8
  have hcd8' : ∀ t ∈ profileTimeInterval D.T, ∀ z : Phase,
      (1 + ‖z‖) ^ 8 * mixComp G D.flow.Φ t z ≤ Cc := fun t ht z => by
    have := hcd8 t ht z
    rwa [abs_of_nonneg (hc0 t ht z)] at this
  have hcc : ∀ t ∈ profileTimeInterval D.T, Continuous (mixComp G D.flow.Φ t) :=
    fun t ht => hMLB.comp_continuous t ht
  obtain ⟨Cbias, hCbias0, hbias⟩ := gp_mix_bias (T := D.T) D.hα hgc hgn hgd hCg0
    hcc hc0 hcd8' hCc0 (fun t ht => gp_prob_g D hm ht) (fun t _ => hMLB.comp_probability t)
    (fun N hN => ⟨(gp_mixWeight_bounds N hN).1, (gp_mixWeight_bounds N hN).2.2⟩)
    (fun N hN t ht z => hF' N t z ht)
  have hsm : ∀ s ∈ profileTimeInterval D.T,
      vlasovMeasure (fun t z => D.g t z + mixComp G D.flow.Φ t z) s
        = (2 : ℝ≥0∞) • vlasovMeasure (D.F 1) s := by
    intro s hs'
    have hF1 : ∀ z : Phase, D.g s z + mixComp G D.flow.Φ s z = 2 * D.F 1 s z := by
      intro z
      rw [hF' 1 s z hs']
      have hw1 : mixWeight 1 = 1 / 2 := by unfold mixWeight; norm_num
      rw [hw1]
      show D.g s z + G (D.flow.Φ 0 s z) = _
      ring
    refine Measure.ext fun A hA => ?_
    rw [smul_apply, smul_eq_mul]
    unfold vlasovMeasure
    rw [withDensity_apply _ hA, withDensity_apply _ hA,
      show (2 : ℝ≥0∞) * ∫⁻ z in A, ENNReal.ofReal (D.F 1 s z)
        = ∫⁻ z in A, 2 * ENNReal.ofReal (D.F 1 s z) from
          (lintegral_const_mul' _ _ (by simp : (2 : ℝ≥0∞) ≠ ⊤)).symm]
    refine lintegral_congr fun z => ?_
    simp only [hF1 z]
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  refine ⟨fun t z => D.g t z + mixComp G D.flow.Φ t z, ?_⟩
  refine { toGPath := gpath_of_sgc hs
           lawN_cont := ?_
           lawN_nonneg := ?_
           lawN_prob := ?_
           lawN_le := ?_
           lawD_cont := ?_
           lawD_decay := ?_
           lawN_pushes := ?_
           lawD_pushes := ?_
           bias := ?_
           good_row := ?_ }
  · intro N t ht
    split_ifs with hN
    · exact hgc t ht
    · exact hMLB.F_continuous N t ht
  · intro N t ht z
    split_ifs with hN
    · exact hgn t ht z
    · exact hMLB.F_nonneg N t ht z
  · intro N t ht
    split_ifs with hN
    · exact gp_prob_g D hm ht
    · exact hMLB.F_probability N (Nat.one_le_iff_ne_zero.mpr hN) t ht
  · intro N t ht z
    split_ifs with hN
    · exact le_add_of_nonneg_right (hc0 t ht z)
    · have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN
      obtain ⟨hw0, hw1, _⟩ := gp_mixWeight_bounds N hN1
      rw [hF' N t z ht]
      show _ ≤ D.g t z + G (D.flow.Φ 0 t z)
      have hg := hgn t ht z
      have hc := (hpos (D.flow.Φ 0 t z)).le
      nlinarith [mul_nonneg hw0 hg, mul_nonneg (show (0 : ℝ) ≤ 1 - mixWeight N by linarith) hc]
  · exact fun t ht => (hgc t ht).add (hcc t ht)
  · intro k
    obtain ⟨C1, hC1, h1⟩ := gen_decay_schwartz hm.schwartz hgn k
    obtain ⟨C2, hC2, h2⟩ := hMLB.comp_decay k
    refine ⟨C1 + C2, add_nonneg hC1 hC2, fun t ht z => ?_⟩
    have e1 := h1 t ht z
    have e2 := h2 t ht z
    rw [abs_of_nonneg (hc0 t ht z)] at e2
    show (1 + ‖z‖) ^ k * (D.g t z + mixComp G D.flow.Φ t z) ≤ _
    rw [mul_add]
    linarith
  · intro Φ hΦ N t ht
    have hfw := gp_char_forward hs hΦ D.flow.characteristic
    have hbw := gp_char_backward hs hΦ D.flow.characteristic
    split_ifs with hN
    · refine ⟨?_, ?_⟩
      · rw [hfw t ht]
        exact D.frame.pushes_measure t ht
      · rw [hbw t ht]
        exact D.frame.pushes_measure_backward t ht
    · refine ⟨?_, ?_⟩
      · rw [hfw t ht]
        exact hMLB.flow_preserves N 0 h0 t ht
      · rw [hbw t ht]
        exact hMLB.flow_preserves N t ht 0 h0
  · intro Φ hΦ t ht
    have hfw := gp_char_forward hs hΦ D.flow.characteristic
    have hbw := gp_char_backward hs hΦ D.flow.characteristic
    rw [hsm 0 h0, hsm t ht]
    refine ⟨?_, ?_⟩
    · rw [hfw t ht]
      exact gp_mp_smul_ennreal 2 (hMLB.flow_preserves 1 0 h0 t ht)
    · rw [hbw t ht]
      exact gp_mp_smul_ennreal 2 (hMLB.flow_preserves 1 t ht 0 h0)
  · refine ⟨Cbias, hCbias0, ?_⟩
    filter_upwards [hbias, Filter.eventually_ge_atTop 1] with N hb hN
    intro t ht x
    rw [if_neg (show N ≠ 0 by omega)]
    exact hb t ht x
  · intro χ flow row hrow hd _ hχ A
    exact gp_mix_good_row D hm hrow hd hχ A

end RieszChaos.ProofsB.TwoLaw
