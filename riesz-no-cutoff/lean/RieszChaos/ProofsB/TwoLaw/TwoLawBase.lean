module

public import RieszChaos.ProofsB.SignCore.SglPath
public import RieszChaos.ProofsB.DensityBounds
public import RieszChaos.ProofsB.IndBPair
public import RieszChaos.ProofsB.S10.OneRow.M1UniformDeltaMoment
public import RieszChaos.ProofsB.S7.S7Bounds
public import RieszChaos.ProofsB.S2.S2CondMCore
public import RieszChaos.ProofsB.N2Force.N2ForceVisit
public import RieszChaos.ProofsB.S3.GoodRowUniform

/-! # Two laws in the prediction estimates: the path profile and the sampling laws

`GPath α T f` is what the estimates of the predicted paths use of the profile `f` which generates the field.
`GPack α T f lawN lawD` adds the sampling laws `lawN N` and one density `lawD`, independent of `N`, which dominates
all of them. For an ordinary law all three are `f`; for the mixtures `lawN N = F N` and `lawD = g + G ∘ Φ`. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal

namespace RieszChaos.ProofsB.TwoLaw

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB

/-- The path profile, with the consequences of the uniform Schwartz bound at order two as fields. -/
structure GPath (α T : ℝ) (f : ℝ → Phase → ℝ) : Prop extends SgcPath α T f where
  contDiff_two : ∀ t ∈ profileTimeInterval T, ContDiff ℝ 2 (f t)
  rapid_decay_two : ∀ n : ℕ, n ≤ 2 → ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ t ∈ profileTimeInterval T, ∀ z : Phase, japaneseBracket z ^ k * ‖iteratedFDeriv ℝ n (f t) z‖ ≤ C

/-- The sampling laws of a path profile. -/
structure GPack (α T : ℝ) (f : ℝ → Phase → ℝ) (lawN : ℕ → ℝ → Phase → ℝ) (lawD : ℝ → Phase → ℝ) : Prop
    extends GPath α T f where
  lawN_cont : ∀ N, ∀ t ∈ profileTimeInterval T, Continuous (lawN N t)
  lawN_nonneg : ∀ N, ∀ t ∈ profileTimeInterval T, ∀ z, 0 ≤ lawN N t z
  lawN_prob : ∀ N, ∀ t ∈ profileTimeInterval T, IsProbabilityMeasure (vlasovMeasure (lawN N) t)
  lawN_le : ∀ N, ∀ t ∈ profileTimeInterval T, ∀ z, lawN N t z ≤ lawD t z
  lawD_cont : ∀ t ∈ profileTimeInterval T, Continuous (lawD t)
  lawD_decay : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ z : Phase, (1 + ‖z‖) ^ k * lawD t z ≤ C
  lawN_pushes : ∀ Φ, IsVlasovCharacteristicFamily α T f Φ → ∀ N, ∀ t ∈ profileTimeInterval T,
    MeasurePreserving (Φ t 0) (vlasovMeasure (lawN N) 0) (vlasovMeasure (lawN N) t) ∧
    MeasurePreserving (Φ 0 t) (vlasovMeasure (lawN N) t) (vlasovMeasure (lawN N) 0)
  lawD_pushes : ∀ Φ, IsVlasovCharacteristicFamily α T f Φ → ∀ t ∈ profileTimeInterval T,
    MeasurePreserving (Φ t 0) (vlasovMeasure lawD 0) (vlasovMeasure lawD t) ∧
    MeasurePreserving (Φ 0 t) (vlasovMeasure lawD t) (vlasovMeasure lawD 0)
  bias : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ t ∈ profileTimeInterval T, ∀ x : Pos,
    ‖rieszField α (lawN N) t x - rieszField α f t x‖ ≤ C * (N : ℝ) ^ (-2 : ℝ)
  /-- The good event of one scale row has a probability larger than every power allows. -/
  good_row : ∀ {χ : ℝ → ℝ} {flow : IndependentVlasovFlow α T f} {row : ScalesRow}, IsSignScaleRow row →
    (row.d : ℝ) ≤ 2 - α → IsVlasovFrame α T f flow.Φ → SmoothCutoff χ →
    ∀ D : ℝ, ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T,
      (productLaw (lawN N) s N).real {Z : Config N | ¬ PredictionGoodRow 1 α T f χ row flow s N Z} ≤ (N : ℝ) ^ (-D)

instance {α T : ℝ} {f : ℝ → Phase → ℝ} {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ} :
    CoeOut (GPack α T f lawN lawD) (GPath α T f) := ⟨GPack.toGPath⟩

theorem gpath_of_sgc {α T : ℝ} {f : ℝ → Phase → ℝ} (h : SgcPath α T f) : GPath α T f :=
  { toSgcPath := h
    contDiff_two := fun t ht => (h.schwartz.contDiff t ht).of_le (by simp)
    rapid_decay_two := fun n _ k => h.schwartz.bound n k }

section
variable {α T : ℝ} {f : ℝ → Phase → ℝ} {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}

theorem GPack.lawD_nonneg (h : GPack α T f lawN lawD) {t : ℝ} (ht : t ∈ profileTimeInterval T) (z : Phase) :
    0 ≤ lawD t z := (h.lawN_nonneg 0 t ht z).trans (h.lawN_le 0 t ht z)

/-! ### Helpers: weights and decay of the sampling density -/

lemma gp_prod_weight (x v : Pos) {p q : ℕ} (hpq : p + q ≤ 4) :
    (1 + ‖x‖ ^ 2) ^ p * (1 + ‖v‖ ^ 2) ^ q ≤ (1 + ‖((x, v) : Phase)‖) ^ 8 := by
  have hx : ‖x‖ ≤ ‖((x, v) : Phase)‖ := norm_fst_le ((x, v) : Phase)
  have hv : ‖v‖ ≤ ‖((x, v) : Phase)‖ := norm_snd_le ((x, v) : Phase)
  have hm0 : 0 ≤ ‖((x, v) : Phase)‖ := norm_nonneg _
  have h1 : 1 + ‖x‖ ^ 2 ≤ 1 + ‖((x, v) : Phase)‖ ^ 2 := by nlinarith [norm_nonneg x]
  have h2 : 1 + ‖v‖ ^ 2 ≤ 1 + ‖((x, v) : Phase)‖ ^ 2 := by nlinarith [norm_nonneg v]
  have h3 : (1 : ℝ) ≤ 1 + ‖((x, v) : Phase)‖ ^ 2 := by nlinarith [sq_nonneg ‖((x, v) : Phase)‖]
  calc (1 + ‖x‖ ^ 2) ^ p * (1 + ‖v‖ ^ 2) ^ q
      ≤ (1 + ‖((x, v) : Phase)‖ ^ 2) ^ p * (1 + ‖((x, v) : Phase)‖ ^ 2) ^ q :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) h1 p) (pow_le_pow_left₀ (by positivity) h2 q)
          (by positivity) (by positivity)
    _ = (1 + ‖((x, v) : Phase)‖ ^ 2) ^ (p + q) := by rw [pow_add]
    _ ≤ (1 + ‖((x, v) : Phase)‖ ^ 2) ^ 4 := pow_le_pow_right₀ h3 hpq
    _ ≤ ((1 + ‖((x, v) : Phase)‖) ^ 2) ^ 4 :=
        pow_le_pow_left₀ (by positivity) (by nlinarith) 4
    _ = (1 + ‖((x, v) : Phase)‖) ^ 8 := by ring

lemma gp_bound_of_weight {L C W : ℝ} (hW : 0 < W) (h : L * W ≤ C) : L ≤ C * W⁻¹ := by
  rw [← div_eq_mul_inv]
  exact (le_div_iff₀ hW).2 h

lemma gp_rpow_neg_nat {s : ℝ} (hs : 0 ≤ s) (n : ℕ) : s ^ (-(n : ℝ)) = (s ^ n)⁻¹ := by
  rw [Real.rpow_neg hs, Real.rpow_natCast]

lemma gp_lawD_weight (h : GPack α T f lawN lawD) {p q : ℕ} (hpq : p + q ≤ 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ x v : Pos,
      lawD t (x, v) * ((1 + ‖x‖ ^ 2) ^ p * (1 + ‖v‖ ^ 2) ^ q) ≤ C := by
  obtain ⟨C, hC, hD⟩ := h.lawD_decay 8
  refine ⟨C, hC, fun t ht x v => ?_⟩
  have h0 : 0 ≤ lawD t (x, v) := h.lawD_nonneg ht (x, v)
  calc lawD t (x, v) * ((1 + ‖x‖ ^ 2) ^ p * (1 + ‖v‖ ^ 2) ^ q)
      ≤ lawD t (x, v) * (1 + ‖((x, v) : Phase)‖) ^ 8 :=
        mul_le_mul_of_nonneg_left (gp_prod_weight x v hpq) h0
    _ = (1 + ‖((x, v) : Phase)‖) ^ 8 * lawD t (x, v) := mul_comm _ _
    _ ≤ C := hD t ht (x, v)

lemma gp_lawD_bound_prod (h : GPack α T f lawN lawD) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ x v : Pos,
      lawD t (x, v) ≤ C * ((1 + ‖x‖ ^ 2) ^ (-2 : ℝ) * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ)) := by
  obtain ⟨C, hC, hD⟩ := gp_lawD_weight h (p := 2) (q := 2) (by norm_num)
  refine ⟨C, hC, fun t ht x v => ?_⟩
  have e1 : (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) = ((1 + ‖x‖ ^ 2) ^ 2)⁻¹ := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, gp_rpow_neg_nat (show (0 : ℝ) ≤ 1 + ‖x‖ ^ 2 by positivity) 2]
  have e2 : (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) = ((1 + ‖v‖ ^ 2) ^ 2)⁻¹ := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, gp_rpow_neg_nat (show (0 : ℝ) ≤ 1 + ‖v‖ ^ 2 by positivity) 2]
  rw [e1, e2, ← mul_inv]
  exact gp_bound_of_weight (by positivity) (hD t ht x v)

lemma gp_lawD_v4 (h : GPack α T f lawN lawD) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ x v : Pos,
      lawD t (x, v) ≤ C * (1 + ‖v‖ ^ 2) ^ (-4 : ℝ) := by
  obtain ⟨C, hC, hD⟩ := gp_lawD_weight h (p := 0) (q := 4) (by norm_num)
  refine ⟨C, hC, fun t ht x v => ?_⟩
  have e : (1 + ‖v‖ ^ 2) ^ (-4 : ℝ) = ((1 + ‖v‖ ^ 2) ^ 4)⁻¹ := by
    rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, gp_rpow_neg_nat (show (0 : ℝ) ≤ 1 + ‖v‖ ^ 2 by positivity) 4]
  rw [e]
  apply gp_bound_of_weight (by positivity)
  have := hD t ht x v
  rw [pow_zero, one_mul] at this
  exact this

lemma gp_lawD_v2 (h : GPack α T f lawN lawD) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ x v : Pos,
      lawD t (x, v) ≤ C * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) := by
  obtain ⟨C, hC, hD⟩ := gp_lawD_weight h (p := 0) (q := 2) (by norm_num)
  refine ⟨C, hC, fun t ht x v => ?_⟩
  have e : (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) = ((1 + ‖v‖ ^ 2) ^ 2)⁻¹ := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, gp_rpow_neg_nat (show (0 : ℝ) ≤ 1 + ‖v‖ ^ 2 by positivity) 2]
  rw [e]
  apply gp_bound_of_weight (by positivity)
  have := hD t ht x v
  rw [pow_zero, one_mul] at this
  exact this

lemma gp_phase_majorant_integrable (C : ℝ) :
    Integrable (fun z : Phase => C * ((1 + ‖z.1‖ ^ 2) ^ (-2 : ℝ) * (1 + ‖z.2‖ ^ 2) ^ (-2 : ℝ)))
      (volume : Measure Phase) := by
  have hx : Integrable (fun v : Pos => (1 + ‖v‖ ^ 2) ^ (-2 : ℝ)) (volume : Measure Pos) :=
    integrable_one_add_norm_sq_rpow_neg (p := 2) (by norm_num)
  rw [Measure.volume_eq_prod]
  exact (hx.mul_prod hx).const_mul C

lemma gp_lawD_integrable_aux (h : GPack α T f lawN lawD) {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    Integrable (lawD t) (volume : Measure Phase) := by
  obtain ⟨C, hC, hb⟩ := gp_lawD_bound_prod h
  refine (gp_phase_majorant_integrable C).mono' (h.lawD_cont t ht).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (h.lawD_nonneg ht z)]
  exact hb t ht z.1 z.2

lemma gp_lawD_spatial_integrable (h : GPack α T f lawN lawD) {t : ℝ} (ht : t ∈ profileTimeInterval T)
    (x : Pos) : Integrable (fun v : Pos => lawD t (x, v)) (volume : Measure Pos) := by
  obtain ⟨C, hC, hv⟩ := gp_lawD_v4 h
  have hB : Integrable (fun v : Pos => C * (1 + ‖v‖ ^ 2) ^ (-4 : ℝ)) (volume : Measure Pos) :=
    (integrable_one_add_norm_sq_rpow_neg (p := 4) (by norm_num)).const_mul C
  refine hB.mono' ((h.lawD_cont t ht).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun v => ?_)
  show ‖lawD t (x, v)‖ ≤ _
  rw [Real.norm_of_nonneg (h.lawD_nonneg ht (x, v))]
  exact hv t ht x v

lemma gp_rho_decay (h : GPack α T f lawN lawD) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ x : Pos,
      |spatialDensity lawD t x| ≤ C * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) := by
  obtain ⟨C, hC, hb⟩ := gp_lawD_bound_prod h
  have hI0 : 0 ≤ ∫ v : Pos, (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) := integral_nonneg fun v => by positivity
  have hB : Integrable (fun v : Pos => (1 + ‖v‖ ^ 2) ^ (-2 : ℝ)) (volume : Measure Pos) :=
    integrable_one_add_norm_sq_rpow_neg (p := 2) (by norm_num)
  refine ⟨C * ∫ v : Pos, (1 + ‖v‖ ^ 2) ^ (-2 : ℝ), mul_nonneg hC hI0, fun t ht x => ?_⟩
  have hint : Integrable (fun v : Pos => lawD t (x, v)) (volume : Measure Pos) :=
    gp_lawD_spatial_integrable h ht x
  have hpt : ∀ v : Pos, lawD t (x, v) ≤
      (C * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ)) * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) := fun v => by
    calc lawD t (x, v) ≤ C * ((1 + ‖x‖ ^ 2) ^ (-2 : ℝ) * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ)) := hb t ht x v
      _ = (C * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ)) * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) := by ring
  have hmain : spatialDensity lawD t x ≤
      ∫ v : Pos, (C * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ)) * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) :=
    integral_mono hint (hB.const_mul _) hpt
  rw [integral_const_mul] at hmain
  have hnn : 0 ≤ spatialDensity lawD t x := integral_nonneg fun v => h.lawD_nonneg ht (x, v)
  rw [abs_of_nonneg hnn]
  calc spatialDensity lawD t x
      ≤ (C * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ)) * ∫ v : Pos, (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) := hmain
    _ = C * (∫ v : Pos, (1 + ‖v‖ ^ 2) ^ (-2 : ℝ)) * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) := by ring

/-- The sampling densities of a `GPack` are bounded by the Riesz-free integrability of the marginal. -/
lemma gp_rho_integrable (h : GPack α T f lawN lawD) {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    Integrable (spatialDensity lawD t) (volume : Measure Pos) := by
  obtain ⟨C, hC, hd⟩ := gp_rho_decay h
  have hA : Integrable (fun x : Pos => C * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ)) (volume : Measure Pos) :=
    (integrable_one_add_norm_sq_rpow_neg (p := 2) (by norm_num)).const_mul C
  have hmeas : StronglyMeasurable (spatialDensity lawD t) :=
    StronglyMeasurable.integral_prod_right' (ν := (volume : Measure Pos))
      (h.lawD_cont t ht).stronglyMeasurable
  refine hA.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  exact hd t ht x

/-! ### The statements -/

theorem GPack.measure_le (h : GPack α T f lawN lawD) (N : ℕ) {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    vlasovMeasure (lawN N) t ≤ vlasovMeasure lawD t := by
  unfold vlasovMeasure
  exact withDensity_mono (Filter.Eventually.of_forall fun z => ENNReal.ofReal_le_ofReal (h.lawN_le N t ht z))

theorem GPack.oneParticle_le (h : GPack α T f lawN lawD) (N : ℕ) {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    oneParticleMeasure (lawN N t) ≤ oneParticleMeasure (lawD t) := by
  unfold oneParticleMeasure
  exact withDensity_mono (Filter.Eventually.of_forall fun z => ENNReal.ofReal_le_ofReal (h.lawN_le N t ht z))

theorem GPack.lawD_integrable (h : GPack α T f lawN lawD) {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    Integrable (lawD t) (volume : Measure Phase) :=
  gp_lawD_integrable_aux h ht

theorem GPack.lawN_integrable (h : GPack α T f lawN lawD) (N : ℕ) {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    Integrable (lawN N t) (volume : Measure Phase) := by
  refine (h.lawD_integrable ht).mono' (h.lawN_cont N t ht).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (h.lawN_nonneg N t ht z)]
  exact h.lawN_le N t ht z

theorem GPack.lawD_spatial_integrable (h : GPack α T f lawN lawD) {t : ℝ} (ht : t ∈ profileTimeInterval T) (x : Pos) :
    Integrable (fun v : Pos => lawD t (x, v)) :=
  gp_lawD_spatial_integrable h ht x

theorem GPack.isFinite (h : GPack α T f lawN lawD) {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    IsFiniteMeasure (vlasovMeasure lawD t) := by
  unfold vlasovMeasure
  exact isFiniteMeasure_withDensity_ofReal (h.lawD_integrable ht).hasFiniteIntegral

theorem densityPackage_spatialDensity_nonneg_law (hf : GPack α T f lawN lawD) {t : ℝ} (ht : t ∈ profileTimeInterval T)
    (x : Pos) : 0 ≤ spatialDensity lawD t x :=
  integral_nonneg fun v => hf.lawD_nonneg ht (x, v)

theorem densityPackage_spatialDensity_decay_law (hf : GPack α T f lawN lawD) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ x : Pos,
      |spatialDensity lawD t x| ≤ C * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) :=
  gp_rho_decay hf

theorem densityPackage_spatialDensity_uniform_bound_law (hf : GPack α T f lawN lawD) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ profileTimeInterval T, ∀ x : Pos, |spatialDensity lawD t x| ≤ M := by
  obtain ⟨C, hC, hd⟩ := densityPackage_spatialDensity_decay_law hf
  refine ⟨C, hC, fun t ht x => (hd t ht x).trans ?_⟩
  have hle : (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg ‖x‖]) (by norm_num)
  calc C * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) ≤ C * 1 := mul_le_mul_of_nonneg_left hle hC
    _ = C := mul_one C

theorem exists_spatialDensity_bound_law (hf : GPack α T f lawN lawD) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ t ∈ profileTimeInterval T, ∀ x : Pos, |spatialDensity lawD t x| ≤ R :=
  densityPackage_spatialDensity_uniform_bound_law hf

theorem density_value_bound_of_baseProfile_law (hbase : GPack α T f lawN lawD) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ profileTimeInterval T, ∀ z : Phase, lawD t z ≤ M := by
  obtain ⟨C, hC, hD⟩ := hbase.lawD_decay 0
  refine ⟨C, hC, fun t ht z => ?_⟩
  have := hD t ht z
  rwa [pow_zero, one_mul] at this

theorem exists_profile_velocity_majorant_law (hf : GPack α T f lawN lawD) :
    ∃ Cdec : ℝ, 0 ≤ Cdec ∧ ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      lawD t z ≤ Cdec * (1 + ‖velocity z‖ ^ 2) ^ (-2 : ℝ) := by
  obtain ⟨C, hC, hv⟩ := gp_lawD_v2 hf
  refine ⟨C, hC, fun t ht z => ?_⟩
  exact hv t ht z.1 z.2

theorem pr_decay_value_law (h : GPack α T f lawN lawD) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      ‖lawD t z‖ ≤ C * japaneseBracket z ^ (-(8 : ℝ)) := by
  obtain ⟨C0, hC0, hD⟩ := h.lawD_decay 8
  refine ⟨256 * C0, by positivity, fun t ht z => ?_⟩
  have hm0 : 0 ≤ ‖z‖ := norm_nonneg z
  have h1 : ‖z.1‖ ≤ ‖z‖ := norm_fst_le z
  have h2 : ‖z.2‖ ≤ ‖z‖ := norm_snd_le z
  have hbpos : 0 < japaneseBracket z := by
    unfold japaneseBracket
    exact Real.sqrt_pos.2 (by unfold phaseNormSq; positivity)
  have hbr : japaneseBracket z ≤ 2 * (1 + ‖z‖) := by
    unfold japaneseBracket phaseNormSq
    have hz1 : ‖z.1‖ ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hz2 : ‖z.2‖ ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    have hsq : 1 + (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) ≤ (2 * (1 + ‖z‖)) ^ 2 := by nlinarith
    calc Real.sqrt (1 + (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)) ≤ Real.sqrt ((2 * (1 + ‖z‖)) ^ 2) :=
          Real.sqrt_le_sqrt hsq
      _ = 2 * (1 + ‖z‖) := Real.sqrt_sq (by positivity)
  have hz8 : japaneseBracket z ^ 8 ≤ 256 * (1 + ‖z‖) ^ 8 := by
    calc japaneseBracket z ^ 8 ≤ (2 * (1 + ‖z‖)) ^ 8 := pow_le_pow_left₀ hbpos.le hbr 8
      _ = 256 * (1 + ‖z‖) ^ 8 := by ring
  have hD' : lawD t z * (1 + ‖z‖) ^ 8 ≤ C0 := by
    rw [mul_comm]
    exact hD t ht z
  have key : lawD t z * japaneseBracket z ^ 8 ≤ 256 * C0 := by
    calc lawD t z * japaneseBracket z ^ 8 ≤ lawD t z * (256 * (1 + ‖z‖) ^ 8) :=
          mul_le_mul_of_nonneg_left hz8 (h.lawD_nonneg ht z)
      _ = 256 * (lawD t z * (1 + ‖z‖) ^ 8) := by ring
      _ ≤ 256 * C0 := mul_le_mul_of_nonneg_left hD' (by norm_num)
  rw [Real.norm_of_nonneg (h.lawD_nonneg ht z), show (-(8 : ℝ)) = -((8 : ℕ) : ℝ) by norm_num,
    gp_rpow_neg_nat hbpos.le 8]
  exact gp_bound_of_weight (pow_pos hbpos 8) key

theorem pr_density_measurable_law (h : GPack α T f lawN lawD) {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    Measurable (fun z : Phase => ENNReal.ofReal (lawD t z)) :=
  (h.lawD_cont t ht).measurable.ennreal_ofReal

theorem pr_density_measurable_lawN (h : GPack α T f lawN lawD) (N : ℕ) {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    Measurable (fun z : Phase => ENNReal.ofReal (lawN N t z)) :=
  (h.lawN_cont N t ht).measurable.ennreal_ofReal

theorem indb_fs_measurable_law (hbase : GPack α T f lawN lawD) {s : ℝ} (hs : s ∈ profileTimeInterval T) :
    Measurable (fun z : Phase => ENNReal.ofReal (lawD s z)) := pr_density_measurable_law hbase hs

theorem pr_mass_one_law (h : GPack α T f lawN lawD) (N : ℕ) :
    ∀ t ∈ profileTimeInterval T, ∫ z : Phase, lawN N t z = 1 := by
  intro t ht
  have hprob := h.lawN_prob N t ht
  have hI := h.lawN_integrable N ht
  have hnn : 0 ≤ᵐ[(volume : Measure Phase)] lawN N t :=
    Filter.Eventually.of_forall fun z => h.lawN_nonneg N t ht z
  have h1 : vlasovMeasure (lawN N) t Set.univ = ENNReal.ofReal (∫ z : Phase, lawN N t z) := by
    unfold vlasovMeasure
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ofReal_integral_eq_lintegral_ofReal hI hnn]
  have h2 : ENNReal.ofReal (∫ z : Phase, lawN N t z) = 1 := by
    rw [← h1, hprob.measure_univ]
  exact ENNReal.ofReal_eq_one.mp h2

theorem pr_riesz_integrable_law (hα : IsRieszExponent α) (h : GPack α T f lawN lawD)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (x : Pos) :
    Integrable (fun z : Phase => lawD t z • rieszKernel α (x - z.1)) (volume : Measure Phase) := by
  classical
  have hF : Measurable (fun z : Phase => lawD t z • rieszKernel α (x - z.1)) :=
    (h.lawD_cont t ht).measurable.smul
      ((pr_rieszKernel_measurable α).comp (measurable_const.sub measurable_fst))
  obtain ⟨M, hM0, hM⟩ := densityPackage_spatialDensity_uniform_bound_law h
  obtain ⟨C, hC0, hball⟩ := RieszChaos.N2.integral_ball_rieszKernel_norm_le (α := α) (by linarith [hα.1]) hα.2
  have hρm : StronglyMeasurable (spatialDensity lawD t) :=
    StronglyMeasurable.integral_prod_right' (ν := (volume : Measure Pos))
      (h.lawD_cont t ht).stronglyMeasurable
  have hρint : Integrable (spatialDensity lawD t) (volume : Measure Pos) := gp_rho_integrable h ht
  have hind : Integrable (Set.indicator (Metric.ball x 1) (fun y : Pos => ‖rieszKernel α (x - y)‖))
      (volume : Measure Pos) :=
    (integrable_indicator_iff measurableSet_ball).2 (hball x).1
  have hG : Integrable (fun y : Pos => M * Set.indicator (Metric.ball x 1)
      (fun y : Pos => ‖rieszKernel α (x - y)‖) y + spatialDensity lawD t y) (volume : Measure Pos) :=
    (hind.const_mul M).add hρint
  have hpt : ∀ y : Pos, ‖spatialDensity lawD t y * ‖rieszKernel α (x - y)‖‖ ≤
      M * Set.indicator (Metric.ball x 1) (fun y : Pos => ‖rieszKernel α (x - y)‖) y
        + spatialDensity lawD t y := by
    intro y
    have hρ0 : 0 ≤ spatialDensity lawD t y := densityPackage_spatialDensity_nonneg_law h ht y
    have hρM : spatialDensity lawD t y ≤ M := le_trans (le_abs_self _) (hM t ht y)
    rw [Real.norm_of_nonneg (mul_nonneg hρ0 (norm_nonneg _))]
    by_cases hy : y ∈ Metric.ball x 1
    · rw [Set.indicator_of_mem hy]
      have := mul_le_mul_of_nonneg_right hρM (norm_nonneg (rieszKernel α (x - y)))
      linarith
    · rw [Set.indicator_apply, if_neg hy]
      rw [Metric.mem_ball, dist_eq_norm, not_lt, norm_sub_rev] at hy
      have hne : x - y ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at hy
        linarith
      have hK1 : ‖rieszKernel α (x - y)‖ ≤ 1 := by
        rw [norm_rieszKernel α hne]
        exact Real.rpow_le_one_of_one_le_of_nonpos hy (by linarith [hα.1])
      have := mul_le_mul_of_nonneg_left hK1 hρ0
      linarith [mul_one (spatialDensity lawD t y)]
  have hgood : Integrable (fun y : Pos => spatialDensity lawD t y * ‖rieszKernel α (x - y)‖)
      (volume : Measure Pos) := by
    refine Integrable.mono' hG ?_ (Filter.Eventually.of_forall hpt)
    exact (hρm.measurable.mul
      (((pr_rieszKernel_measurable α).comp (measurable_const.sub measurable_id)).norm)).aestronglyMeasurable
  have hn : ∀ (y v : Pos), ‖lawD t (y, v) • rieszKernel α (x - y)‖
      = lawD t (y, v) * ‖rieszKernel α (x - y)‖ := fun y v => by
    rw [norm_smul, Real.norm_of_nonneg (h.lawD_nonneg ht (y, v))]
  rw [Measure.volume_eq_prod, integrable_prod_iff hF.aestronglyMeasurable]
  refine ⟨Filter.Eventually.of_forall fun y => ?_, ?_⟩
  · exact (h.lawD_spatial_integrable ht y).smul_const (rieszKernel α (x - y))
  · refine hgood.congr (Filter.Eventually.of_forall fun y => ?_)
    change spatialDensity lawD t y * ‖rieszKernel α (x - y)‖
      = ∫ v : Pos, ‖lawD t (y, v) • rieszKernel α (x - y)‖
    simp_rw [hn y]
    rw [integral_mul_const]
    rfl

theorem indb_spatial_lintegral_le_uniform_law (hbase : GPack α T f lawN lawD)
    (hd : (Module.finrank ℝ Pos : ℝ) < 4) :
    ∃ M : ENNReal, M ≠ ⊤ ∧ ∀ t ∈ profileTimeInterval T, ∀ x : Pos,
      ∫⁻ v : Pos, ENNReal.ofReal (lawD t (x, v)) ≤ M := by
  obtain ⟨C, hC, hb⟩ := gp_lawD_v2 hbase
  have hI : Integrable (fun v : Pos => C * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ)) (volume : Measure Pos) :=
    (integrable_one_add_norm_sq_rpow_neg (p := 2) (by norm_num)).const_mul C
  refine ⟨∫⁻ v : Pos, ENNReal.ofReal (C * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ)), hI.lintegral_lt_top.ne,
    fun t ht x => ?_⟩
  exact lintegral_mono fun v => ENNReal.ofReal_le_ofReal (hb t ht x v)

theorem indb_spatial_lintegral_le_law (hbase : GPack α T f lawN lawD)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (hd : (Module.finrank ℝ Pos : ℝ) < 4) :
    ∃ M : ENNReal, M ≠ ⊤ ∧ ∀ x : Pos, ∫⁻ v : Pos, ENNReal.ofReal (lawD t (x, v)) ≤ M := by
  obtain ⟨M, hM, h⟩ := indb_spatial_lintegral_le_uniform_law hbase hd
  exact ⟨M, hM, h t ht⟩

theorem s2_f_integrable_law (hbase : GPack α T f lawN lawD) {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    Integrable (lawD t) (volume : Measure Phase) := hbase.lawD_integrable ht

theorem s2_f_velocity_bound_law (hbase : GPack α T f lawN lawD) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ x v : Pos,
      ‖lawD t (x, v)‖ ≤ C * (1 + ‖v‖ ^ 2) ^ (-4 : ℝ) := by
  obtain ⟨C, hC, hv⟩ := gp_lawD_v4 hbase
  refine ⟨C, hC, fun t ht x v => ?_⟩
  rw [Real.norm_of_nonneg (hbase.lawD_nonneg ht (x, v))]
  exact hv t ht x v

theorem prediction_good_probability_row_uniform_law {χ : ℝ → ℝ} {flow : IndependentVlasovFlow α T f} {row : ScalesRow}
    (_hα : IsRieszExponent α) (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) ≤ 2 - α)
    (hbase : GPack α T f lawN lawD) (hframe : IsVlasovFrame α T f flow.Φ) (hχ : SmoothCutoff χ) :
    ∀ D : ℝ, ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T,
      (productLaw (lawN N) s N).real {Z : Config N | ¬ PredictionGoodRow 1 α T f χ row flow s N Z} ≤ (N : ℝ) ^ (-D) :=
  hbase.good_row hrow hd hframe hχ

/-- A nonnegative function integrable for the dominating density is integrable for every sampling law, with a smaller integral. -/
theorem GPack.integral_lawN_le (h : GPack α T f lawN lawD) (N : ℕ) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) {g : Phase → ℝ} (hg0 : ∀ z, 0 ≤ g z)
    (hg : Integrable g (oneParticleMeasure (lawD t))) :
    Integrable g (oneParticleMeasure (lawN N t)) ∧
      ∫ z, g z ∂oneParticleMeasure (lawN N t) ≤ ∫ z, g z ∂oneParticleMeasure (lawD t) :=
  ⟨hg.mono_measure (h.oneParticle_le N ht),
    integral_mono_measure (h.oneParticle_le N ht) (Filter.Eventually.of_forall hg0) hg⟩

/-- The lower integral of a nonnegative function against the sampling law is at most the one
against `lawD t`. -/
theorem GPack.lintegral_lawN_le (h : GPack α T f lawN lawD) (N : ℕ) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) (g : Phase → ℝ≥0∞) :
    ∫⁻ z, g z ∂oneParticleMeasure (lawN N t) ≤ ∫⁻ z, g z ∂oneParticleMeasure (lawD t) :=
  lintegral_mono' (h.oneParticle_le N ht) le_rfl

end

end RieszChaos.ProofsB.TwoLaw
