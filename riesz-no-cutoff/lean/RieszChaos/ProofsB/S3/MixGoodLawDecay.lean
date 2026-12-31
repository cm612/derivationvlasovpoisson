module

public import RieszChaos.ProofsB.S3.MixGoodLawDefs

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal

namespace RieszChaos.ProofsB.MixAdapters

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB

/-! ## Decay of the second mixture component and of the mixture law -/

/-- The transported component `h_t = G ∘ Φ_{0,t}` is continuous. -/
lemma mixComp_continuous {α T : ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {G : Phase → ℝ}
    (hchar : IsVlasovCharacteristicFamily α T g Φ) (hGcont : Continuous G)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    Continuous (fun z : Phase => mixComp G Φ t z) :=
  hGcont.comp (RieszChaos.continuous_flow_fixed_right hchar ht)

/-- The transported component `h_t = G ∘ Φ_{0,t}` is measurable. -/
lemma mixComp_measurable {α T : ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {G : Phase → ℝ}
    (hchar : IsVlasovCharacteristicFamily α T g Φ) (hGcont : Continuous G)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    Measurable (fun z : Phase => mixComp G Φ t z) :=
  (mixComp_continuous hchar hGcont ht).measurable

/-- A dense smooth function satisfying `(1+‖z‖)^k |G z| ≤ C_k` transports to
a rapidly decaying family `h_t = G ∘ Φ_{0,t}` whenever `Φ_{t,0}` has linear
growth. -/
lemma mixComp_rapid_decay {α T : ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {G : Phase → ℝ}
    (hT : 0 < T) (hchar : IsVlasovCharacteristicFamily α T g Φ)
    (hGdec : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ w : Phase,
      (1 + ‖w‖) ^ k * |G w| ≤ C)
    (hfgrow : ∃ Cf : ℝ, 0 ≤ Cf ∧ ∀ t ∈ profileTimeInterval T, ∀ w : Phase,
      ‖Φ t 0 w‖ ≤ Cf * (1 + ‖w‖)) :
    ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      (1 + ‖z‖) ^ k * |mixComp G Φ t z| ≤ C := by
  obtain ⟨Cf, hCf0, hCf⟩ := hfgrow
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hT]⟩
  intro k
  obtain ⟨Ck, hCk0, hCk⟩ := hGdec k
  refine ⟨(1 + Cf) ^ k * Ck, by positivity, ?_⟩
  intro t ht z
  -- `z = Φ t 0 (Φ 0 t z)`, so forward growth bounds `1 + ‖z‖`.
  have hinv : Φ t 0 (Φ 0 t z) = z := by
    have hcomp := hchar.composition t ht 0 h0 t ht z
    rw [hcomp, hchar.identity t ht z]
  have hz : 1 + ‖z‖ ≤ (1 + Cf) * (1 + ‖Φ 0 t z‖) := by
    have hg := hCf t ht (Φ 0 t z)
    rw [hinv] at hg
    have hle : 1 ≤ 1 + ‖Φ 0 t z‖ := by linarith [norm_nonneg (Φ 0 t z)]
    calc 1 + ‖z‖ ≤ 1 + Cf * (1 + ‖Φ 0 t z‖) := by linarith
      _ ≤ (1 + Cf) * (1 + ‖Φ 0 t z‖) := by
          have : 1 ≤ 1 * (1 + ‖Φ 0 t z‖) := by simpa using hle
          nlinarith [hCf0, norm_nonneg (Φ 0 t z)]
  have hpow : (1 + ‖z‖) ^ k ≤ (1 + Cf) ^ k * (1 + ‖Φ 0 t z‖) ^ k := by
    have := pow_le_pow_left₀ (by positivity) hz k
    calc (1 + ‖z‖) ^ k ≤ ((1 + Cf) * (1 + ‖Φ 0 t z‖)) ^ k := this
      _ = (1 + Cf) ^ k * (1 + ‖Φ 0 t z‖) ^ k := by rw [mul_pow]
  have hnn : 0 ≤ (1 + ‖Φ 0 t z‖) ^ k := by positivity
  calc (1 + ‖z‖) ^ k * |mixComp G Φ t z|
      ≤ ((1 + Cf) ^ k * (1 + ‖Φ 0 t z‖) ^ k) * |G (Φ 0 t z)| :=
        mul_le_mul_of_nonneg_right hpow (abs_nonneg _)
    _ = (1 + Cf) ^ k * ((1 + ‖Φ 0 t z‖) ^ k * |G (Φ 0 t z)|) := by ring
    _ ≤ (1 + Cf) ^ k * Ck := by
        gcongr
        exact hCk (Φ 0 t z)

/-- The rapid-decay field `G` of `CutMixture` gives the weighted envelope of
`G` in `(1+‖z‖)`. -/
lemma cutMixture_G_decay {T : ℝ} {G : Phase → ℝ}
    (hG : ∀ n k : ℕ, ∃ C : ℝ, ∀ z : Phase,
      (1 + ‖z‖) ^ k * ‖iteratedFDeriv ℝ n G z‖ ≤ C) :
    ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Phase,
      (1 + ‖z‖) ^ k * |G z| ≤ C := by
  intro k
  obtain ⟨C, hC⟩ := hG 0 k
  refine ⟨max C 0, le_max_right _ _, fun z => ?_⟩
  have h := hC z
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
  exact le_trans h (le_max_left _ _)

/-- Weighted decay of a flat profile `g` in the weight `(1+‖z‖)`. -/
lemma flat_profile_weighted_decay {α T : ℝ} {g : ℝ → Phase → ℝ}
    (hflat : FlatProfile α T g) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      (1 + ‖z‖) ^ k * g t z ≤ C := by
  obtain ⟨C, hC0, hC⟩ := hflat.schwartz.bound 0 k
  refine ⟨(2 : ℝ) ^ k * C, mul_nonneg (by positivity) hC0, ?_⟩
  intro t ht z
  have hnn := hflat.nonnegative t ht z
  have hb := hC t ht z
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_of_nonneg hnn] at hb
  have hbase : 1 + ‖z‖ ≤ 2 * japaneseBracket z := by
    have := RieszChaos.Proofs.pr_jb_ge z
    linarith
  have hpow : (1 + ‖z‖) ^ k ≤ (2 * japaneseBracket z) ^ k :=
    pow_le_pow_left₀ (by positivity) hbase k
  calc (1 + ‖z‖) ^ k * g t z ≤ (2 * japaneseBracket z) ^ k * g t z :=
        mul_le_mul_of_nonneg_right hpow hnn
    _ = (2 : ℝ) ^ k * (japaneseBracket z ^ k * g t z) := by ring
    _ ≤ (2 : ℝ) ^ k * C := by gcongr

/-- Nonnegativity of the mixture density `F N t`. -/
lemma mixture_F_nonneg {T : ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {F : ℕ → ℝ → Phase → ℝ} {G : Phase → ℝ}
    (hnonneg : ∀ t ∈ profileTimeInterval T, ∀ z : Phase, 0 ≤ g t z)
    (hGpos : ∀ z : Phase, 0 ≤ G z)
    (hF : ∀ (N : ℕ) (t : ℝ) (z : Phase), t ∈ profileTimeInterval T →
      F N t z = (1 - mixWeight N) * g t z + mixWeight N * mixComp G Φ t z)
    (N : ℕ) {t : ℝ} (ht : t ∈ profileTimeInterval T) (z : Phase) :
    0 ≤ F N t z := by
  rw [hF N t z ht]
  exact add_nonneg (mul_nonneg (one_sub_mixWeight_nonneg N) (hnonneg t ht z))
    (mul_nonneg (mixWeight_nonneg N) (hGpos (Φ 0 t z)))

/-- Weighted decay of the mixture law `F N` uniform in `N ≥ 1`. -/
lemma mixture_F_decay {α T : ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {F : ℕ → ℝ → Phase → ℝ} {G : Phase → ℝ}
    (hflat : FlatProfile α T g)
    (hchar : IsVlasovCharacteristicFamily α T g Φ)
    (hGdec : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ w : Phase,
      (1 + ‖w‖) ^ k * |G w| ≤ C)
    (hfgrow : ∃ Cf : ℝ, 0 ≤ Cf ∧ ∀ t ∈ profileTimeInterval T, ∀ w : Phase,
      ‖Φ t 0 w‖ ≤ Cf * (1 + ‖w‖))
    (hnonneg : ∀ t ∈ profileTimeInterval T, ∀ z : Phase, 0 ≤ g t z)
    (hGpos : ∀ z : Phase, 0 ≤ G z)
    (hF : ∀ (N : ℕ) (t : ℝ) (z : Phase), t ∈ profileTimeInterval T →
      F N t z = (1 - mixWeight N) * g t z + mixWeight N * mixComp G Φ t z) :
    ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
      ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
        (1 + ‖z‖) ^ k * |F N t z| ≤ C := by
  intro k
  obtain ⟨Ch, hCh0, hCh⟩ := mixComp_rapid_decay hflat.hT hchar hGdec hfgrow k
  obtain ⟨Cg, hCg0, hCg⟩ := flat_profile_weighted_decay hflat k
  refine ⟨Cg + Ch, by positivity, ?_⟩
  intro N hN t ht z
  have hgg := hCg t ht z
  have hhh := hCh t ht z
  have hη0 : 0 ≤ mixWeight N := mixWeight_nonneg N
  have hη1 : mixWeight N ≤ 1 := (mixWeight_lt_one N).le
  have h1η0 : 0 ≤ 1 - mixWeight N := one_sub_mixWeight_nonneg N
  have h1η1 : 1 - mixWeight N ≤ 1 := by linarith
  have hFnonneg : 0 ≤ F N t z := by
    rw [hF N t z ht]
    exact add_nonneg (mul_nonneg h1η0 (hnonneg t ht z))
      (mul_nonneg hη0 (hGpos (Φ 0 t z)))
  rw [abs_of_nonneg hFnonneg, hF N t z ht, mul_add]
  have hterm1 : (1 + ‖z‖) ^ k * ((1 - mixWeight N) * g t z) ≤ Cg := by
    have h := mul_le_mul h1η1 hgg (mul_nonneg (by positivity) (hnonneg t ht z))
      (by norm_num : (0 : ℝ) ≤ 1)
    calc (1 + ‖z‖) ^ k * ((1 - mixWeight N) * g t z)
        = (1 - mixWeight N) * ((1 + ‖z‖) ^ k * g t z) := by ring
      _ ≤ 1 * Cg := h
      _ = Cg := one_mul Cg
  have hterm2 : (1 + ‖z‖) ^ k * (mixWeight N * mixComp G Φ t z) ≤ Ch := by
    have hcomp_abs : mixComp G Φ t z ≤ |mixComp G Φ t z| := le_abs_self _
    have h1 : (1 + ‖z‖) ^ k * mixComp G Φ t z ≤ (1 + ‖z‖) ^ k * |mixComp G Φ t z| :=
      mul_le_mul_of_nonneg_left hcomp_abs (by positivity)
    have h2 : (1 + ‖z‖) ^ k * |mixComp G Φ t z| ≤ Ch := hhh
    have h3 : (1 + ‖z‖) ^ k * (mixWeight N * mixComp G Φ t z)
        = mixWeight N * ((1 + ‖z‖) ^ k * mixComp G Φ t z) := by ring
    rw [h3]
    have h4 : (1 + ‖z‖) ^ k * mixComp G Φ t z ≤ Ch := le_trans h1 h2
    calc mixWeight N * ((1 + ‖z‖) ^ k * mixComp G Φ t z)
        ≤ mixWeight N * Ch := mul_le_mul_of_nonneg_left h4 hη0
      _ ≤ 1 * Ch := mul_le_mul_of_nonneg_right hη1 hCh0
      _ = Ch := one_mul _
  linarith

/-- Decay of `F N` in the Japanese-bracket weight. -/
lemma mixture_F_jb_decay {α T : ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {F : ℕ → ℝ → Phase → ℝ} {G : Phase → ℝ}
    (hflat : FlatProfile α T g)
    (hchar : IsVlasovCharacteristicFamily α T g Φ)
    (hGdec : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ w : Phase,
      (1 + ‖w‖) ^ k * |G w| ≤ C)
    (hfgrow : ∃ Cf : ℝ, 0 ≤ Cf ∧ ∀ t ∈ profileTimeInterval T, ∀ w : Phase,
      ‖Φ t 0 w‖ ≤ Cf * (1 + ‖w‖))
    (hnonneg : ∀ t ∈ profileTimeInterval T, ∀ z : Phase, 0 ≤ g t z)
    (hGpos : ∀ z : Phase, 0 ≤ G z)
    (hF : ∀ (N : ℕ) (t : ℝ) (z : Phase), t ∈ profileTimeInterval T →
      F N t z = (1 - mixWeight N) * g t z + mixWeight N * mixComp G Φ t z) :
    ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
      ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
        japaneseBracket z ^ k * F N t z ≤ C := by
  intro k
  obtain ⟨C, hC0, hC⟩ := mixture_F_decay hflat hchar hGdec hfgrow hnonneg hGpos hF k
  refine ⟨(2 : ℝ) ^ k * C, mul_nonneg (by positivity) hC0, ?_⟩
  intro N hN t ht z
  have h := hC N hN t ht z
  have hnn : 0 ≤ F N t z := by
    rw [hF N t z ht]
    exact add_nonneg (mul_nonneg (one_sub_mixWeight_nonneg N) (hnonneg t ht z))
      (mul_nonneg (mixWeight_nonneg N) (hGpos (Φ 0 t z)))
  rw [abs_of_nonneg hnn] at h
  have hle : japaneseBracket z ≤ 2 * (1 + ‖z‖) := by
    rw [japaneseBracket, Real.sqrt_le_iff]
    constructor
    · positivity
    · have hsq : phaseNormSq z ≤ 2 * ‖z‖ ^ 2 :=
        RieszChaos.I1.phaseNormSq_le_two_norm_sq z
      have hz := norm_nonneg z
      nlinarith [sq_nonneg (‖z‖)]
  have hjb0 : 0 ≤ japaneseBracket z := (japaneseBracket_pos z).le
  have hpow : japaneseBracket z ^ k ≤ (2 * (1 + ‖z‖)) ^ k :=
    pow_le_pow_left₀ hjb0 hle k
  calc japaneseBracket z ^ k * F N t z
      ≤ (2 * (1 + ‖z‖)) ^ k * F N t z := mul_le_mul_of_nonneg_right hpow hnn
    _ = (2 : ℝ) ^ k * ((1 + ‖z‖) ^ k * F N t z) := by rw [mul_pow]; ring
    _ ≤ (2 : ℝ) ^ k * C := by
        exact mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k)

/-! ## Bounded spatial density -/

/-- The density `F N t` is measurable. -/
lemma mixture_F_measurable {α T : ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {F : ℕ → ℝ → Phase → ℝ} {G : Phase → ℝ}
    (hflat : FlatProfile α T g)
    (hchar : IsVlasovCharacteristicFamily α T g Φ) (hGcont : Continuous G)
    (hF : ∀ (N : ℕ) (t : ℝ) (z : Phase), t ∈ profileTimeInterval T →
      F N t z = (1 - mixWeight N) * g t z + mixWeight N * mixComp G Φ t z)
    (N : ℕ) {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    Measurable (F N t) := by
  have hgt : Measurable (g t) := (hflat.schwartz.contDiff t ht).continuous.measurable
  have hht : Measurable (fun z : Phase => mixComp G Φ t z) :=
    mixComp_measurable hchar hGcont ht
  have hfun : F N t = fun z => (1 - mixWeight N) * g t z +
      mixWeight N * mixComp G Φ t z := by
    funext z
    exact hF N t z ht
  rw [hfun]
  exact (measurable_const.mul hgt).add (measurable_const.mul hht)

/-- Integrability of `(1+‖z‖)^{-8}` on phase space. -/
lemma one_add_norm_phase_integrable_neg_eight :
    Integrable (fun z : Phase => (1 + ‖z‖) ^ (-(8 : ℝ))) (volume : Measure Phase) := by
  have hfin : (Module.finrank ℝ Phase : ℝ) < 8 := by
    have : Module.finrank ℝ Phase = 6 := by simp [Module.finrank_prod]
    rw [this]; norm_num
  have : (volume : Measure Phase).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  exact integrable_one_add_norm (μ := (volume : Measure Phase)) hfin

/-- Uniform boundedness of the spatial density of the mixture law. -/
lemma mixture_F_spatialDensity_bound {α T : ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {F : ℕ → ℝ → Phase → ℝ} {G : Phase → ℝ}
    (hflat : FlatProfile α T g)
    (hchar : IsVlasovCharacteristicFamily α T g Φ)
    (hGdec : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ w : Phase,
      (1 + ‖w‖) ^ k * |G w| ≤ C)
    (hGcont : Continuous G)
    (hfgrow : ∃ Cf : ℝ, 0 ≤ Cf ∧ ∀ t ∈ profileTimeInterval T, ∀ w : Phase,
      ‖Φ t 0 w‖ ≤ Cf * (1 + ‖w‖))
    (hnonneg : ∀ t ∈ profileTimeInterval T, ∀ z : Phase, 0 ≤ g t z)
    (hGpos : ∀ z : Phase, 0 ≤ G z)
    (hF : ∀ (N : ℕ) (t : ℝ) (z : Phase), t ∈ profileTimeInterval T →
      F N t z = (1 - mixWeight N) * g t z + mixWeight N * mixComp G Φ t z) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ N : ℕ, 1 ≤ N →
      ∀ t ∈ profileTimeInterval T, ∀ x : Pos,
        |spatialDensity (F N) t x| ≤ M := by
  obtain ⟨C, hC0, hC⟩ := mixture_F_decay hflat hchar hGdec hfgrow hnonneg hGpos hF 8
  let I : ℝ := ∫ v : Pos, (1 + ‖v‖) ^ (-(8 : ℝ)) ∂(volume : Measure Pos)
  have hIint : Integrable (fun v : Pos => (1 + ‖v‖) ^ (-(8 : ℝ))) (volume : Measure Pos) := by
    have hfin : (Module.finrank ℝ Pos : ℝ) < 8 := by
      have : Module.finrank ℝ Pos = 3 := by simp
      rw [this]; norm_num
    exact integrable_one_add_norm (μ := (volume : Measure Pos)) hfin
  have hI0 : 0 ≤ I := integral_nonneg fun v => Real.rpow_nonneg (by positivity) _
  refine ⟨C * I, mul_nonneg hC0 hI0, ?_⟩
  intro N hN t ht x
  have hmeas : Measurable (fun v : Pos => F N t (x, v)) :=
    (mixture_F_measurable hflat hchar hGcont hF N ht).comp
      (measurable_const.prodMk measurable_id)
  have hdec : ∀ v : Pos, F N t (x, v) ≤ C * (1 + ‖v‖) ^ (-(8 : ℝ)) := by
    intro v
    have h := hC N hN t ht (x, v)
    rw [abs_of_nonneg (mixture_F_nonneg hnonneg hGpos hF N ht (x, v))] at h
    have hle : (1 + ‖v‖) ≤ (1 + ‖((x, v) : Phase)‖) := by
      have hv : ‖v‖ ≤ ‖((x, v) : Phase)‖ := by
        rw [Prod.norm_def]; exact le_max_right _ _
      linarith
    have hposv : 0 < 1 + ‖v‖ := by positivity
    have hposz : 0 < 1 + ‖((x, v) : Phase)‖ := by positivity
    have hpow : ((1 + ‖((x, v) : Phase)‖) ^ 8)⁻¹ ≤ ((1 + ‖v‖) ^ 8)⁻¹ := by
      have := pow_le_pow_left₀ (by positivity) hle 8
      exact inv_anti₀ (pow_pos hposv 8) this
    have hdiv : F N t (x, v) ≤ C / (1 + ‖((x, v) : Phase)‖) ^ 8 := by
      rw [le_div_iff₀ (pow_pos hposz 8)]
      simpa [mul_comm] using h
    calc F N t (x, v) ≤ C / (1 + ‖((x, v) : Phase)‖) ^ 8 := hdiv
      _ = C * ((1 + ‖((x, v) : Phase)‖) ^ 8)⁻¹ := by rw [div_eq_mul_inv]
      _ ≤ C * ((1 + ‖v‖) ^ 8)⁻¹ := by gcongr
      _ = C * (1 + ‖v‖) ^ (-(8 : ℝ)) := by
          rw [show (-(8 : ℝ)) = -((8 : ℕ) : ℝ) by norm_num,
            RieszChaos.Proofs.pr_rpow_neg_nat hposv 8]
  have hint : Integrable (fun v : Pos => F N t (x, v)) (volume : Measure Pos) := by
    have hmaj : Integrable (fun v : Pos => C * (1 + ‖v‖) ^ (-(8 : ℝ))) (volume : Measure Pos) :=
      hIint.const_mul C
    refine hmaj.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards with v
    rw [Real.norm_eq_abs, abs_of_nonneg (mixture_F_nonneg hnonneg hGpos hF N ht (x, v))]
    exact hdec v
  have hnorm : |spatialDensity (F N) t x| ≤ ∫ v : Pos, F N t (x, v) := by
    unfold spatialDensity
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    apply integral_congr_ae
    filter_upwards with v
    rw [Real.norm_eq_abs, abs_of_nonneg (mixture_F_nonneg hnonneg hGpos hF N ht (x, v))]
  calc |spatialDensity (F N) t x| ≤ ∫ v : Pos, F N t (x, v) := hnorm
    _ ≤ ∫ v : Pos, C * (1 + ‖v‖) ^ (-(8 : ℝ)) := by
        apply integral_mono hint (hIint.const_mul C)
        exact hdec
    _ = C * I := by rw [integral_const_mul]

/-! ## Phase moments -/

/-- All polynomial moments of the mixture law are bounded uniformly in `N`. -/
lemma mixture_F_moment_bound {α T : ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {F : ℕ → ℝ → Phase → ℝ} {G : Phase → ℝ}
    (hflat : FlatProfile α T g)
    (hchar : IsVlasovCharacteristicFamily α T g Φ)
    (hGdec : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ w : Phase,
      (1 + ‖w‖) ^ k * |G w| ≤ C)
    (hGcont : Continuous G)
    (hfgrow : ∃ Cf : ℝ, 0 ≤ Cf ∧ ∀ t ∈ profileTimeInterval T, ∀ w : Phase,
      ‖Φ t 0 w‖ ≤ Cf * (1 + ‖w‖))
    (hnonneg : ∀ t ∈ profileTimeInterval T, ∀ z : Phase, 0 ≤ g t z)
    (hGpos : ∀ z : Phase, 0 ≤ G z)
    (hF : ∀ (N : ℕ) (t : ℝ) (z : Phase), t ∈ profileTimeInterval T →
      F N t z = (1 - mixWeight N) * g t z + mixWeight N * mixComp G Φ t z)
    (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
      ∀ t ∈ profileTimeInterval T,
        ∫ z : Phase, (1 + ‖z‖) ^ k * F N t z ∂(volume : Measure Phase) ≤ C := by
  obtain ⟨C0, hC00, hC0⟩ :=
    mixture_F_decay hflat hchar hGdec hfgrow hnonneg hGpos hF (k + 8)
  let I : ℝ := ∫ z : Phase, (1 + ‖z‖) ^ (-(8 : ℝ)) ∂(volume : Measure Phase)
  have hIint := one_add_norm_phase_integrable_neg_eight
  have hI0 : 0 ≤ I := integral_nonneg fun z => Real.rpow_nonneg (by positivity) _
  refine ⟨C0 * I, mul_nonneg hC00 hI0, ?_⟩
  intro N hN t ht
  have hmeas : Measurable (fun z : Phase => (1 + ‖z‖) ^ k * F N t z) :=
    ((continuous_const.add continuous_norm).pow k).measurable.mul
      (mixture_F_measurable hflat hchar hGcont hF N ht)
  have hdec : ∀ z : Phase, (1 + ‖z‖) ^ k * F N t z ≤
      C0 * (1 + ‖z‖) ^ (-(8 : ℝ)) := by
    intro z
    have h := hC0 N hN t ht z
    have hnn := mixture_F_nonneg hnonneg hGpos hF N ht z
    have hFabs : |F N t z| = F N t z := abs_of_nonneg hnn
    rw [hFabs] at h
    have hposz : 0 < 1 + ‖z‖ := by positivity
    have h1 : (1 + ‖z‖) ^ k * F N t z ≤ C0 / (1 + ‖z‖) ^ 8 := by
      rw [le_div_iff₀ (pow_pos hposz 8)]
      have heq : ((1 + ‖z‖) ^ k * F N t z) * (1 + ‖z‖) ^ 8 =
          (1 + ‖z‖) ^ (k + 8) * F N t z := by
        rw [pow_add]; ring
      rw [heq]
      simpa [mul_comm] using h
    calc (1 + ‖z‖) ^ k * F N t z ≤ C0 / (1 + ‖z‖) ^ 8 := h1
      _ = C0 * ((1 + ‖z‖) ^ 8)⁻¹ := by rw [div_eq_mul_inv]
      _ = C0 * (1 + ‖z‖) ^ (-(8 : ℝ)) := by
          rw [show (-(8 : ℝ)) = -((8 : ℕ) : ℝ) by norm_num,
            RieszChaos.Proofs.pr_rpow_neg_nat hposz 8]
  have hint : Integrable (fun z : Phase => (1 + ‖z‖) ^ k * F N t z) (volume : Measure Phase) := by
    refine (hIint.const_mul C0).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity)
      (mixture_F_nonneg hnonneg hGpos hF N ht z))]
    exact hdec z
  calc ∫ z : Phase, (1 + ‖z‖) ^ k * F N t z ∂(volume : Measure Phase)
      ≤ ∫ z : Phase, C0 * (1 + ‖z‖) ^ (-(8 : ℝ)) ∂(volume : Measure Phase) := by
        apply integral_mono hint (hIint.const_mul C0)
        intro z
        exact hdec z
    _ = C0 * I := by rw [integral_const_mul]

end RieszChaos.ProofsB.MixAdapters
