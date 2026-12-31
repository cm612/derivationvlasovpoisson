module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.S9.A4VlasovFrame
public import RieszChaos.ProofsB.Cut.PathTrial
public import RieszChaos.Proofs.VlasovFrame
public import RieszChaos.ProofsB.S3.MixAdapters.MixSummary
public import RieszChaos.ProofsB.S3.GoodRowUniform

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal

namespace RieszChaos.ProofsB.TwoLaw

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
open RieszChaos.ProofsB.MixAdapters

/-- A base profile gives the sampling-law pack with `lawN N = f` and `lawD = f`. -/
theorem gpack_of_base {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α) (h : BaseProfile α T f) :
    GPack α T f (fun _ => f) f := by
  obtain ⟨Ψ, hΨ⟩ := RieszChaos.Proofs.exists_vlasovFrame_proof h.toC2 hα
  have hpush : ∀ {Φ : ℝ → ℝ → Phase → Phase}, IsVlasovCharacteristicFamily α T f Φ →
      (∀ t ∈ profileTimeInterval T, Φ t 0 = Ψ t 0) ∧ (∀ t ∈ profileTimeInterval T, Φ 0 t = Ψ 0 t) :=
    fun {Φ} hΦ =>
      ⟨fun t ht => characteristic_forward_eq (α := α) (T := T) h hΦ hΨ.characteristics t ht,
       fun t ht => characteristic_backward_eq (α := α) (T := T) h hΦ hΨ.characteristics t ht⟩
  have hdec : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      (1 + ‖z‖) ^ k * f t z ≤ C := by
    intro k
    obtain ⟨C, hC, hb⟩ := h.schwartz.bound 0 k
    refine ⟨2 ^ k * C, by positivity, fun t ht z => ?_⟩
    have hf0 : 0 ≤ f t z := (h.positive t ht z).le
    have hJ : 1 + ‖z‖ ≤ 2 * japaneseBracket z := by
      have h1 : ‖z‖ ≤ ‖z.1‖ + ‖z.2‖ := by
        rw [Prod.norm_def]
        exact max_le (by linarith [norm_nonneg z.2]) (by linarith [norm_nonneg z.1])
      have hS : ((1 + ‖z‖) / 2) ^ 2 ≤ 1 + (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) := by
        nlinarith [mul_nonneg (sub_nonneg.2 h1) (show (0 : ℝ) ≤ 2 + ‖z‖ + ‖z.1‖ + ‖z.2‖ by positivity),
          sq_nonneg (‖z.1‖ - ‖z.2‖), sq_nonneg (‖z.1‖ - 1), sq_nonneg (‖z.2‖ - 1), norm_nonneg z]
      have h2 := Real.sqrt_le_sqrt hS
      rw [Real.sqrt_sq (show (0 : ℝ) ≤ (1 + ‖z‖) / 2 by positivity)] at h2
      unfold japaneseBracket phaseNormSq
      linarith
    have hb3 : japaneseBracket z ^ k * f t z ≤ C := by
      have := hb t ht z
      rwa [norm_iteratedFDeriv_zero, Real.norm_of_nonneg hf0] at this
    calc (1 + ‖z‖) ^ k * f t z ≤ (2 * japaneseBracket z) ^ k * f t z :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hJ k) hf0
      _ = 2 ^ k * (japaneseBracket z ^ k * f t z) := by ring
      _ ≤ 2 ^ k * C := mul_le_mul_of_nonneg_left hb3 (by positivity)
  have hmeas : ∀ Φ : ℝ → ℝ → Phase → Phase, IsVlasovCharacteristicFamily α T f Φ →
      ∀ t ∈ profileTimeInterval T, MeasurePreserving (Φ t 0) (vlasovMeasure f 0) (vlasovMeasure f t) ∧
        MeasurePreserving (Φ 0 t) (vlasovMeasure f t) (vlasovMeasure f 0) := by
    intro Φ hΦ t ht
    refine ⟨?_, ?_⟩
    · rw [(hpush hΦ).1 t ht]
      exact hΨ.pushes_measure t ht
    · rw [(hpush hΦ).2 t ht]
      exact hΨ.pushes_measure_backward t ht
  exact
    { toGPath := gpath_of_sgc (sgl_path_of_base h)
      lawN_cont := fun _ t ht => (h.schwartz.contDiff t ht).continuous
      lawN_nonneg := fun _ t ht z => (h.positive t ht z).le
      lawN_prob := fun _ t ht => C2Profile.isProbabilityMeasure_vlasovMeasure h.toC2 hΨ ht
      lawN_le := fun _ _ _ _ => le_rfl
      lawD_cont := fun t ht => (h.schwartz.contDiff t ht).continuous
      lawD_decay := hdec
      lawN_pushes := fun Φ hΦ _ t ht => hmeas Φ hΦ t ht
      lawD_pushes := fun Φ hΦ t ht => hmeas Φ hΦ t ht
      bias := ⟨0, le_rfl, Filter.Eventually.of_forall fun _ t _ x => by simp⟩
      good_row := fun hrow hd hframe hχ =>
        prediction_good_probability_row_uniform hα hrow hd h hframe hχ }


/-- A uniform Lipschitz-on-`univ` bound for the Riesz Vlasov field on the
profile time interval, from the bounded-Lipschitz field of a `SgcPath`
(copy of `exists_vlasovField_lipschitzOn_univ`). -/
lemma gp_lip_sgc {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : SgcPath α T f) :
    ∃ K : NNReal, ∀ t ∈ profileTimeInterval T,
      LipschitzOnWith K (vlasovField α f t) (univ : Set Phase) := by
  obtain ⟨L, hL0, hL⟩ := hbase.field_boundedLipschitz.lipschitz
  let K : NNReal := ⟨max 1 (2 * L), le_max_of_le_left zero_le_one⟩
  refine ⟨K, ?_⟩
  intro t ht
  have hK : (K : ℝ) = max 1 (2 * L) := rfl
  refine (LipschitzWith.of_dist_le_mul (fun z z' => ?_)).lipschitzOnWith
  rw [hK, dist_eq_norm, dist_eq_norm]
  exact RieszChaos.Proofs.rk_vlasovField_lipschitz hL0
    (fun a b => hL t ht a b) z z'

/-- On the forward side, the characteristic ODE has a unique solution from
initial time `0`. -/
lemma gp_char_forward {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : SgcPath α T f)
    {Φ Ψ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    (hΨ : IsVlasovCharacteristicFamily α T f Ψ) :
    ∀ t ∈ profileTimeInterval T, Φ t 0 = Ψ t 0 := by
  obtain ⟨K, hK⟩ := gp_lip_sgc (α := α) (T := T) hbase
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hbase.hT]⟩
  intro t ht
  funext z
  have hcont : ∀ {γ : ℝ → ℝ → Phase → Phase},
      IsVlasovCharacteristicFamily α T f γ →
      ContinuousOn (fun r : ℝ => γ r 0 z) (profileTimeInterval T) := by
    intro γ hγ
    have hmap : ContinuousOn (fun r : ℝ => ((r, z) : ℝ × Phase)) (profileTimeInterval T) :=
      continuousOn_id.prodMk continuousOn_const
    have hmaps : ∀ r ∈ profileTimeInterval T,
        (r, z) ∈ (profileTimeInterval T) ×ˢ (univ : Set Phase) :=
      fun r hr => ⟨hr, mem_univ _⟩
    exact hγ.contDiffOn.continuousOn.comp hmap hmaps
  have hder : ∀ {γ : ℝ → ℝ → Phase → Phase},
      IsVlasovCharacteristicFamily α T f γ →
      ∀ r ∈ Ico (0 : ℝ) (T + 1),
        HasDerivWithinAt (fun τ : ℝ => γ τ 0 z)
          (vlasovField α f r (γ r 0 z)) (Ici r) r := by
    intro γ hγ r hr
    have hrS : r ∈ profileTimeInterval T := ⟨hr.1, hr.2.le⟩
    have h := hγ.deriv r hrS 0 h0 z
    refine h.mono_of_mem_nhdsWithin ?_
    refine Filter.mem_of_superset (Icc_mem_nhdsGE hr.2) ?_
    intro y hy
    exact ⟨le_trans hr.1 hy.1, hy.2⟩
  have huniq := ODE_solution_unique_of_mem_Icc_right
    (v := fun r => vlasovField α f r)
    (s := fun _ => (univ : Set Phase))
    (K := K) (f := fun r : ℝ => Φ r 0 z) (g := fun r : ℝ => Ψ r 0 z)
    (a := (0 : ℝ)) (b := T + 1)
    (fun r hr => hK r ⟨hr.1, hr.2.le⟩)
    (hcont hΦ |>.mono (by simp [profileTimeInterval]))
    (fun r hr => hder hΦ r hr)
    (fun _ _ => mem_univ _)
    (hcont hΨ |>.mono (by simp [profileTimeInterval]))
    (fun r hr => hder hΨ r hr)
    (fun _ _ => mem_univ _)
    (by simp [hΦ.identity 0 h0 z, hΨ.identity 0 h0 z])
  exact huniq ⟨ht.1, ht.2⟩

/-- On the backward side, the characteristic ODE has a unique solution from
terminal time `t` back to initial time `0`. -/
lemma gp_char_backward {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : SgcPath α T f)
    {Φ Ψ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    (hΨ : IsVlasovCharacteristicFamily α T f Ψ) :
    ∀ t ∈ profileTimeInterval T, Φ 0 t = Ψ 0 t := by
  obtain ⟨K, hK⟩ := gp_lip_sgc (α := α) (T := T) hbase
  intro t ht
  funext z
  rcases eq_or_lt_of_le ht.1 with ht0 | htpos
  · subst ht0
    have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hbase.hT]⟩
    simp [hΦ.identity 0 h0 z, hΨ.identity 0 h0 z]
  have hcont : ∀ {γ : ℝ → ℝ → Phase → Phase},
      IsVlasovCharacteristicFamily α T f γ →
      ContinuousOn (fun r : ℝ => γ r t z) (Icc (0 : ℝ) t) := by
    intro γ hγ r hr
    have hrS : r ∈ profileTimeInterval T := ⟨hr.1, le_trans hr.2 ht.2⟩
    exact (hγ.deriv r hrS t ht z).continuousWithinAt.mono
      (fun y hy => ⟨hy.1, le_trans hy.2 ht.2⟩)
  have hder : ∀ {γ : ℝ → ℝ → Phase → Phase},
      IsVlasovCharacteristicFamily α T f γ →
      ∀ r ∈ Ioc (0 : ℝ) t,
        HasDerivWithinAt (fun τ : ℝ => γ τ t z)
          (vlasovField α f r (γ r t z)) (Iic r) r := by
    intro γ hγ r hr
    have hrS : r ∈ profileTimeInterval T := ⟨hr.1.le, le_trans hr.2 ht.2⟩
    have h := hγ.deriv r hrS t ht z
    refine h.mono_of_mem_nhdsWithin ?_
    refine Filter.mem_of_superset (Icc_mem_nhdsLE hr.1) ?_
    intro y hy
    exact ⟨hy.1, le_trans hy.2 (le_trans hr.2 ht.2)⟩
  have huniq := ODE_solution_unique_of_mem_Icc_left
    (v := fun r => vlasovField α f r)
    (s := fun _ => (univ : Set Phase))
    (K := K) (f := fun r : ℝ => Φ r t z) (g := fun r : ℝ => Ψ r t z)
    (a := (0 : ℝ)) (b := t)
    (fun r hr => hK r ⟨hr.1.le, le_trans hr.2 ht.2⟩)
    (hcont hΦ)
    (fun r hr => hder hΦ r hr)
    (fun _ _ => mem_univ _)
    (hcont hΨ)
    (fun r hr => hder hΨ r hr)
    (fun _ _ => mem_univ _)
    (by simp [hΦ.identity t ht z, hΨ.identity t ht z])
  exact huniq ⟨le_rfl, ht.1⟩


/-! ### Generic density facts for a nonnegative, continuous family with weight-8 decay -/

lemma gp_mixWeight_bounds (N : ℕ) (hN : 1 ≤ N) :
    0 ≤ mixWeight N ∧ mixWeight N ≤ 1 / 2 ∧ mixWeight N ≤ (N : ℝ) ^ (-2 : ℝ) := by
  unfold mixWeight
  refine ⟨le_min (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg N) _), min_le_left _ _,
    min_le_right _ _⟩

lemma gp_prob_g (D : CutTrial) (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) {t : ℝ}
    (ht : t ∈ profileTimeInterval D.T) : IsProbabilityMeasure (vlasovMeasure D.g t) := by
  have h0 : (0 : ℝ) ∈ profileTimeInterval D.T := ⟨le_rfl, by linarith [D.hT]⟩
  have hI := hm.classical.integrable 0 h0
  have hnn : 0 ≤ᵐ[(volume : Measure Phase)] D.g 0 :=
    Filter.Eventually.of_forall fun z => hm.nonnegative 0 h0 z
  have hp0 : IsProbabilityMeasure (vlasovMeasure D.g 0) := by
    refine ⟨?_⟩
    unfold vlasovMeasure
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hI hnn, hm.mass, ENNReal.ofReal_one]
  exact D.frame.isProbabilityMeasure_vlasovMeasure hp0 ht

lemma gp_mp_smul_ennreal {f : Phase → Phase} {μ ν : Measure Phase} (c : ℝ≥0∞)
    (hf : MeasurePreserving f μ ν) : MeasurePreserving f (c • μ) (c • ν) :=
  hf.smul_measure c

lemma gen_decay_schwartz {T : ℝ} {h : ℝ → Phase → ℝ} (hS : UniformSchwartz T h)
    (hnn : ∀ t ∈ profileTimeInterval T, ∀ z : Phase, 0 ≤ h t z) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ z : Phase, (1 + ‖z‖) ^ k * h t z ≤ C := by
  obtain ⟨C, hC, hb⟩ := hS.bound 0 k
  refine ⟨2 ^ k * C, by positivity, fun t ht z => ?_⟩
  have hf0 : 0 ≤ h t z := hnn t ht z
  have hJ : 1 + ‖z‖ ≤ 2 * japaneseBracket z := by
    have h1 : ‖z‖ ≤ ‖z.1‖ + ‖z.2‖ := by
      rw [Prod.norm_def]
      exact max_le (by linarith [norm_nonneg z.2]) (by linarith [norm_nonneg z.1])
    have hS' : ((1 + ‖z‖) / 2) ^ 2 ≤ 1 + (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) := by
      nlinarith [mul_nonneg (sub_nonneg.2 h1) (show (0 : ℝ) ≤ 2 + ‖z‖ + ‖z.1‖ + ‖z.2‖ by positivity),
        sq_nonneg (‖z.1‖ - ‖z.2‖), sq_nonneg (‖z.1‖ - 1), sq_nonneg (‖z.2‖ - 1), norm_nonneg z]
    have h2 := Real.sqrt_le_sqrt hS'
    rw [Real.sqrt_sq (show (0 : ℝ) ≤ (1 + ‖z‖) / 2 by positivity)] at h2
    unfold japaneseBracket phaseNormSq
    linarith
  have hb3 : japaneseBracket z ^ k * h t z ≤ C := by
    have := hb t ht z
    rwa [norm_iteratedFDeriv_zero, Real.norm_of_nonneg hf0] at this
  calc (1 + ‖z‖) ^ k * h t z ≤ (2 * japaneseBracket z) ^ k * h t z :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hJ k) hf0
    _ = 2 ^ k * (japaneseBracket z ^ k * h t z) := by ring
    _ ≤ 2 ^ k * C := mul_le_mul_of_nonneg_left hb3 (by positivity)

section gen

variable {T : ℝ}

lemma gen_weight {h : ℝ → Phase → ℝ} {C0 : ℝ}
    (hnn : ∀ t ∈ profileTimeInterval T, ∀ z : Phase, 0 ≤ h t z)
    (hd : ∀ t ∈ profileTimeInterval T, ∀ z : Phase, (1 + ‖z‖) ^ 8 * h t z ≤ C0) {p q : ℕ}
    (hpq : p + q ≤ 4) {t : ℝ} (ht : t ∈ profileTimeInterval T) (x v : Pos) :
    h t (x, v) * ((1 + ‖x‖ ^ 2) ^ p * (1 + ‖v‖ ^ 2) ^ q) ≤ C0 :=
  calc h t (x, v) * ((1 + ‖x‖ ^ 2) ^ p * (1 + ‖v‖ ^ 2) ^ q)
      ≤ h t (x, v) * (1 + ‖((x, v) : Phase)‖) ^ 8 :=
        mul_le_mul_of_nonneg_left (gp_prod_weight x v hpq) (hnn t ht _)
    _ = (1 + ‖((x, v) : Phase)‖) ^ 8 * h t (x, v) := mul_comm _ _
    _ ≤ C0 := hd t ht (x, v)

lemma gen_v2 {h : ℝ → Phase → ℝ} {C0 : ℝ}
    (hnn : ∀ t ∈ profileTimeInterval T, ∀ z : Phase, 0 ≤ h t z)
    (hd : ∀ t ∈ profileTimeInterval T, ∀ z : Phase, (1 + ‖z‖) ^ 8 * h t z ≤ C0)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (x v : Pos) :
    h t (x, v) ≤ C0 * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) := by
  have e : (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) = ((1 + ‖v‖ ^ 2) ^ 2)⁻¹ := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
      gp_rpow_neg_nat (show (0 : ℝ) ≤ 1 + ‖v‖ ^ 2 by positivity) 2]
  rw [e]
  apply gp_bound_of_weight (by positivity)
  have := gen_weight hnn hd (p := 0) (q := 2) (by norm_num) ht x v
  rw [pow_zero, one_mul] at this
  exact this

lemma gen_prod {h : ℝ → Phase → ℝ} {C0 : ℝ}
    (hnn : ∀ t ∈ profileTimeInterval T, ∀ z : Phase, 0 ≤ h t z)
    (hd : ∀ t ∈ profileTimeInterval T, ∀ z : Phase, (1 + ‖z‖) ^ 8 * h t z ≤ C0)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (x v : Pos) :
    h t (x, v) ≤ C0 * ((1 + ‖x‖ ^ 2) ^ (-2 : ℝ) * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ)) := by
  have e1 : (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) = ((1 + ‖x‖ ^ 2) ^ 2)⁻¹ := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
      gp_rpow_neg_nat (show (0 : ℝ) ≤ 1 + ‖x‖ ^ 2 by positivity) 2]
  have e2 : (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) = ((1 + ‖v‖ ^ 2) ^ 2)⁻¹ := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
      gp_rpow_neg_nat (show (0 : ℝ) ≤ 1 + ‖v‖ ^ 2 by positivity) 2]
  rw [e1, e2, ← mul_inv]
  apply gp_bound_of_weight (by positivity)
  exact gen_weight hnn hd (p := 2) (q := 2) (by norm_num) ht x v

lemma gen_phase_int {h : ℝ → Phase → ℝ} {C0 : ℝ}
    (hcont : ∀ t ∈ profileTimeInterval T, Continuous (h t))
    (hnn : ∀ t ∈ profileTimeInterval T, ∀ z : Phase, 0 ≤ h t z)
    (hd : ∀ t ∈ profileTimeInterval T, ∀ z : Phase, (1 + ‖z‖) ^ 8 * h t z ≤ C0)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    Integrable (h t) (volume : Measure Phase) := by
  refine (gp_phase_majorant_integrable C0).mono' (hcont t ht).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (hnn t ht z)]
  exact gen_prod hnn hd ht z.1 z.2

lemma gen_slice_int {h : ℝ → Phase → ℝ} {C0 : ℝ}
    (hcont : ∀ t ∈ profileTimeInterval T, Continuous (h t))
    (hnn : ∀ t ∈ profileTimeInterval T, ∀ z : Phase, 0 ≤ h t z)
    (hd : ∀ t ∈ profileTimeInterval T, ∀ z : Phase, (1 + ‖z‖) ^ 8 * h t z ≤ C0)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (x : Pos) :
    Integrable (fun v : Pos => h t (x, v)) (volume : Measure Pos) := by
  have hI : Integrable (fun v : Pos => C0 * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ)) (volume : Measure Pos) :=
    (integrable_one_add_norm_sq_rpow_neg (p := 2) (by norm_num)).const_mul C0
  refine hI.mono' ((hcont t ht).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun v => ?_)
  show ‖h t (x, v)‖ ≤ _
  rw [Real.norm_of_nonneg (hnn t ht (x, v))]
  exact gen_v2 hnn hd ht x v

lemma gen_rho_int {h : ℝ → Phase → ℝ} {C0 : ℝ}
    (hcont : ∀ t ∈ profileTimeInterval T, Continuous (h t))
    (hnn : ∀ t ∈ profileTimeInterval T, ∀ z : Phase, 0 ≤ h t z)
    (hd : ∀ t ∈ profileTimeInterval T, ∀ z : Phase, (1 + ‖z‖) ^ 8 * h t z ≤ C0)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    Integrable (spatialDensity h t) (volume : Measure Pos) := by
  have hI := gen_phase_int hcont hnn hd ht
  rw [Measure.volume_eq_prod] at hI
  exact hI.integral_prod_left

lemma gen_rho_meas {h : ℝ → Phase → ℝ}
    (hcont : ∀ t ∈ profileTimeInterval T, Continuous (h t)) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) :
    StronglyMeasurable (spatialDensity h t) :=
  StronglyMeasurable.integral_prod_right' (ν := (volume : Measure Pos))
    (hcont t ht).stronglyMeasurable

lemma gen_rho_nonneg {h : ℝ → Phase → ℝ}
    (hnn : ∀ t ∈ profileTimeInterval T, ∀ z : Phase, 0 ≤ h t z) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) (x : Pos) : 0 ≤ spatialDensity h t x :=
  integral_nonneg fun v => hnn t ht (x, v)

lemma gen_rho_bdd {h : ℝ → Phase → ℝ} {C0 : ℝ}
    (hcont : ∀ t ∈ profileTimeInterval T, Continuous (h t))
    (hnn : ∀ t ∈ profileTimeInterval T, ∀ z : Phase, 0 ≤ h t z)
    (hd : ∀ t ∈ profileTimeInterval T, ∀ z : Phase, (1 + ‖z‖) ^ 8 * h t z ≤ C0) (hC0 : 0 ≤ C0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ profileTimeInterval T, ∀ x : Pos, |spatialDensity h t x| ≤ M := by
  have hB : Integrable (fun v : Pos => (1 + ‖v‖ ^ 2) ^ (-2 : ℝ)) (volume : Measure Pos) :=
    integrable_one_add_norm_sq_rpow_neg (p := 2) (by norm_num)
  refine ⟨C0 * ∫ v : Pos, (1 + ‖v‖ ^ 2) ^ (-2 : ℝ),
    mul_nonneg hC0 (integral_nonneg fun v => by positivity), fun t ht x => ?_⟩
  rw [abs_of_nonneg (gen_rho_nonneg hnn ht x)]
  show ∫ v : Pos, h t (x, v) ≤ _
  calc ∫ v : Pos, h t (x, v)
      ≤ ∫ v : Pos, C0 * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) :=
        integral_mono (gen_slice_int hcont hnn hd ht x) (hB.const_mul C0)
          (fun v => gen_v2 hnn hd ht x v)
    _ = C0 * ∫ v : Pos, (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) := by rw [integral_const_mul]

lemma gen_mass {h : ℝ → Phase → ℝ} {C0 : ℝ}
    (hcont : ∀ t ∈ profileTimeInterval T, Continuous (h t))
    (hnn : ∀ t ∈ profileTimeInterval T, ∀ z : Phase, 0 ≤ h t z)
    (hd : ∀ t ∈ profileTimeInterval T, ∀ z : Phase, (1 + ‖z‖) ^ 8 * h t z ≤ C0)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (hprob : IsProbabilityMeasure (vlasovMeasure h t)) :
    ∫ x : Pos, spatialDensity h t x = 1 := by
  have hI := gen_phase_int hcont hnn hd ht
  have hnn' : 0 ≤ᵐ[(volume : Measure Phase)] h t :=
    Filter.Eventually.of_forall fun z => hnn t ht z
  have h1 : vlasovMeasure h t Set.univ = ENNReal.ofReal (∫ z : Phase, h t z) := by
    unfold vlasovMeasure
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ofReal_integral_eq_lintegral_ofReal hI hnn']
  have h2 : ENNReal.ofReal (∫ z : Phase, h t z) = 1 := by
    rw [← h1, hprob.measure_univ]
  have h3 : ∫ z : Phase, h t z = 1 := ENNReal.ofReal_eq_one.mp h2
  have hIp : Integrable (h t) ((volume : Measure Pos).prod (volume : Measure Pos)) := by
    rw [← Measure.volume_eq_prod]
    exact hI
  calc ∫ x : Pos, spatialDensity h t x
      = ∫ z : Phase, h t z ∂((volume : Measure Pos).prod (volume : Measure Pos)) :=
        (integral_prod (h t) hIp).symm
    _ = ∫ z : Phase, h t z := by rw [← Measure.volume_eq_prod]
    _ = 1 := h3

lemma gen_riesz {α : ℝ} (hα0 : 0 < α) (hα3 : α < 3) :
    ∃ Cb : ℝ, 0 ≤ Cb ∧ ∀ (ρ : Pos → ℝ) (M : ℝ), StronglyMeasurable ρ → Integrable ρ →
      (∀ y, |ρ y| ≤ M) → ∀ x : Pos,
        Integrable (fun y : Pos => ρ y • rieszKernel α (x - y)) (volume : Measure Pos) ∧
        ‖∫ y : Pos, ρ y • rieszKernel α (x - y)‖ ≤ M * Cb + ∫ y : Pos, |ρ y| := by
  classical
  obtain ⟨Cb, hCb0, hball⟩ := RieszChaos.N2.integral_ball_rieszKernel_norm_le hα0 hα3
  refine ⟨Cb, hCb0, fun ρ M hρm hρi hM x => ?_⟩
  have hM0 : 0 ≤ M := (abs_nonneg (ρ 0)).trans (hM 0)
  have hind_int : Integrable (Set.indicator (Metric.ball x 1)
      (fun y : Pos => ‖rieszKernel α (x - y)‖)) (volume : Measure Pos) :=
    (integrable_indicator_iff measurableSet_ball).2 (hball x).1
  have hK : AEStronglyMeasurable (fun y : Pos => rieszKernel α (x - y)) (volume : Measure Pos) :=
    ((pr_rieszKernel_measurable α).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
  have hbound : ∀ y : Pos, ‖ρ y • rieszKernel α (x - y)‖ ≤
      M * Set.indicator (Metric.ball x 1) (fun y : Pos => ‖rieszKernel α (x - y)‖) y + |ρ y| := by
    intro y
    rw [norm_smul, Real.norm_eq_abs]
    by_cases hy : y ∈ Metric.ball x 1
    · rw [Set.indicator_of_mem hy]
      have := mul_le_mul_of_nonneg_right (hM y) (norm_nonneg (rieszKernel α (x - y)))
      have h0 : 0 ≤ |ρ y| := abs_nonneg _
      linarith
    · rw [Set.indicator_apply, if_neg hy]
      rw [Metric.mem_ball, dist_eq_norm, not_lt, norm_sub_rev] at hy
      have hne : x - y ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at hy
        linarith
      have hK1 : ‖rieszKernel α (x - y)‖ ≤ 1 := by
        rw [norm_rieszKernel α hne]
        exact Real.rpow_le_one_of_one_le_of_nonpos hy (by linarith)
      have := mul_le_mul_of_nonneg_left hK1 (abs_nonneg (ρ y))
      linarith [mul_one (|ρ y|)]
  have hgood : Integrable (fun y : Pos => M * Set.indicator (Metric.ball x 1)
      (fun y : Pos => ‖rieszKernel α (x - y)‖) y + |ρ y|) (volume : Measure Pos) :=
    (hind_int.const_mul M).add hρi.abs
  have hmeas : AEStronglyMeasurable (fun y : Pos => ρ y • rieszKernel α (x - y))
      (volume : Measure Pos) :=
    hρm.aestronglyMeasurable.smul hK
  have hint : Integrable (fun y : Pos => ρ y • rieszKernel α (x - y)) (volume : Measure Pos) :=
    Integrable.mono' hgood hmeas (Filter.Eventually.of_forall hbound)
  refine ⟨hint, ?_⟩
  have hIind : ∫ y : Pos, Set.indicator (Metric.ball x 1)
      (fun y : Pos => ‖rieszKernel α (x - y)‖) y ≤ Cb := by
    rw [integral_indicator measurableSet_ball]
    exact (hball x).2
  calc ‖∫ y : Pos, ρ y • rieszKernel α (x - y)‖
      ≤ ∫ y : Pos, ‖ρ y • rieszKernel α (x - y)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y : Pos, (M * Set.indicator (Metric.ball x 1)
          (fun y : Pos => ‖rieszKernel α (x - y)‖) y + |ρ y|) :=
        integral_mono hint.norm hgood hbound
    _ = M * (∫ y : Pos, Set.indicator (Metric.ball x 1)
          (fun y : Pos => ‖rieszKernel α (x - y)‖) y) + ∫ y : Pos, |ρ y| := by
        rw [integral_add (hind_int.const_mul M) hρi.abs]
        simp only [integral_const_mul]
    _ ≤ M * Cb + ∫ y : Pos, |ρ y| := by
        have := mul_le_mul_of_nonneg_left hIind hM0
        linarith

end gen

/-- The bias of the mixture field: `rieszField` of `F N` differs from that of `g` by `O(N^{-2})`. -/
theorem gp_mix_bias {α T : ℝ} (hα : IsRieszExponent α) {g c : ℝ → Phase → ℝ}
    {F : ℕ → ℝ → Phase → ℝ} {Cg Cc : ℝ} {w : ℕ → ℝ}
    (hgc : ∀ t ∈ profileTimeInterval T, Continuous (g t))
    (hgn : ∀ t ∈ profileTimeInterval T, ∀ z : Phase, 0 ≤ g t z)
    (hgd : ∀ t ∈ profileTimeInterval T, ∀ z : Phase, (1 + ‖z‖) ^ 8 * g t z ≤ Cg) (hCg : 0 ≤ Cg)
    (hcc : ∀ t ∈ profileTimeInterval T, Continuous (c t))
    (hcn : ∀ t ∈ profileTimeInterval T, ∀ z : Phase, 0 ≤ c t z)
    (hcd : ∀ t ∈ profileTimeInterval T, ∀ z : Phase, (1 + ‖z‖) ^ 8 * c t z ≤ Cc) (hCc : 0 ≤ Cc)
    (hgm : ∀ t ∈ profileTimeInterval T, IsProbabilityMeasure (vlasovMeasure g t))
    (hcm : ∀ t ∈ profileTimeInterval T, IsProbabilityMeasure (vlasovMeasure c t))
    (hw : ∀ N : ℕ, 1 ≤ N → 0 ≤ w N ∧ w N ≤ (N : ℝ) ^ (-2 : ℝ))
    (hF : ∀ N : ℕ, 1 ≤ N → ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      F N t z = (1 - w N) * g t z + w N * c t z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ t ∈ profileTimeInterval T, ∀ x : Pos,
      ‖rieszField α (F N) t x - rieszField α g t x‖ ≤ C * (N : ℝ) ^ (-2 : ℝ) := by
  obtain ⟨Cb, hCb0, hriesz⟩ := gen_riesz (α := α) (by linarith [hα.1]) hα.2
  obtain ⟨Mg, hMg0, hMg⟩ := gen_rho_bdd hgc hgn hgd hCg
  obtain ⟨Mc, hMc0, hMc⟩ := gen_rho_bdd hcc hcn hcd hCc
  have hBc0 : 0 ≤ (Mc * Cb + 1) + (Mg * Cb + 1) := by
    have := mul_nonneg hMc0 hCb0
    have := mul_nonneg hMg0 hCb0
    linarith
  refine ⟨(Mc * Cb + 1) + (Mg * Cb + 1), hBc0, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  intro t ht x
  have hη := hw N hN
  have hρF : ∀ y : Pos, spatialDensity (F N) t y
      = (1 - w N) * spatialDensity g t y + w N * spatialDensity c t y := by
    intro y
    have e : (fun v : Pos => F N t (y, v))
        = fun v : Pos => (1 - w N) * g t (y, v) + w N * c t (y, v) :=
      funext fun v => hF N hN t ht (y, v)
    unfold spatialDensity
    rw [e, integral_add ((gen_slice_int hgc hgn hgd ht y).const_mul _)
      ((gen_slice_int hcc hcn hcd ht y).const_mul _), integral_const_mul, integral_const_mul]
  obtain ⟨hgint, hgb⟩ := hriesz (spatialDensity g t) Mg (gen_rho_meas hgc ht)
    (gen_rho_int hgc hgn hgd ht) (fun y => hMg t ht y) x
  obtain ⟨hcint, hcb⟩ := hriesz (spatialDensity c t) Mc (gen_rho_meas hcc ht)
    (gen_rho_int hcc hcn hcd ht) (fun y => hMc t ht y) x
  have hgL : ∫ y : Pos, |spatialDensity g t y| = 1 := by
    rw [show (fun y : Pos => |spatialDensity g t y|) = spatialDensity g t from
      funext fun y => abs_of_nonneg (gen_rho_nonneg hgn ht y)]
    exact gen_mass hgc hgn hgd ht (hgm t ht)
  have hcL : ∫ y : Pos, |spatialDensity c t y| = 1 := by
    rw [show (fun y : Pos => |spatialDensity c t y|) = spatialDensity c t from
      funext fun y => abs_of_nonneg (gen_rho_nonneg hcn ht y)]
    exact gen_mass hcc hcn hcd ht (hcm t ht)
  rw [hgL] at hgb
  rw [hcL] at hcb
  have hsplit : rieszField α (F N) t x = (1 - w N) • (∫ y : Pos, spatialDensity g t y • rieszKernel α (x - y))
      + w N • (∫ y : Pos, spatialDensity c t y • rieszKernel α (x - y)) := by
    unfold rieszField
    have e : ∀ y : Pos, spatialDensity (F N) t y • rieszKernel α (x - y)
        = (1 - w N) • (spatialDensity g t y • rieszKernel α (x - y))
          + w N • (spatialDensity c t y • rieszKernel α (x - y)) := fun y => by
      rw [hρF y, add_smul, mul_smul, mul_smul]
    simp_rw [e]
    have i1 : Integrable (fun y : Pos => (1 - w N) • (spatialDensity g t y • rieszKernel α (x - y)))
        (volume : Measure Pos) := hgint.smul (1 - w N)
    have i2 : Integrable (fun y : Pos => w N • (spatialDensity c t y • rieszKernel α (x - y)))
        (volume : Measure Pos) := hcint.smul (w N)
    rw [integral_add i1 i2, integral_smul, integral_smul]
  have hgunf : rieszField α g t x = ∫ y : Pos, spatialDensity g t y • rieszKernel α (x - y) := rfl
  rw [hgunf, hsplit]
  set Ig := ∫ y : Pos, spatialDensity g t y • rieszKernel α (x - y) with hIg
  set Ic := ∫ y : Pos, spatialDensity c t y • rieszKernel α (x - y) with hIc
  have key : (1 - w N) • Ig + w N • Ic - Ig = w N • (Ic - Ig) := by
    rw [smul_sub, sub_smul, one_smul]
    abel
  have hdiff : ‖Ic - Ig‖ ≤ (Mc * Cb + 1) + (Mg * Cb + 1) := by
    have := norm_sub_le Ic Ig
    linarith
  rw [key, norm_smul, Real.norm_of_nonneg hη.1]
  calc w N * ‖Ic - Ig‖ ≤ w N * ((Mc * Cb + 1) + (Mg * Cb + 1)) :=
        mul_le_mul_of_nonneg_left hdiff hη.1
    _ ≤ (N : ℝ) ^ (-2 : ℝ) * ((Mc * Cb + 1) + (Mg * Cb + 1)) :=
        mul_le_mul_of_nonneg_right hη.2 hBc0
    _ = ((Mc * Cb + 1) + (Mg * Cb + 1)) * (N : ℝ) ^ (-2 : ℝ) := mul_comm _ _

end RieszChaos.ProofsB.TwoLaw
