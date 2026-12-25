module
public import RepulsiveChaos.Stress.Rest.PairLevel
public import RepulsiveChaos.Stress.Chord.Gap
public import RepulsiveChaos.Stress.Rest.Enumeration
@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos.StressRest
open MeasureTheory Set Filter Topology
open Classical
open scoped ENNReal
noncomputable def ciSum {n d : ℕ} (a : StressPaths n) (P : CoordinateProj d) (H τ : ℝ) (c : FrameTests d) (i j : Fin n) : ℝ :=
  ∑ b ∈ c.frames, correctionIntegrand a P H τ c b i j

theorem locA_smooth {d : ℕ} (P : CoordinateProj d) (b : Frame) :
    ContDiff ℝ (⊤ : ℕ∞) (locA P b) := by
  have h : (fun v : Pos => spaceTimeVector 1 (projection P (v-frameVec b))) =
      fun v : Pos => StressChord.chordProjST P (v-frameVec b) + spaceTimeVector 1 0 := by
    funext v
    rw [StressChord.chordProjST_apply,StressChord.chord_spaceTimeVector_add]
    simp only [one_smul]
  have hh : ContDiff ℝ (⊤ : ℕ∞) (fun v : Pos => spaceTimeVector 1 (projection P (v-frameVec b))) := by
    rw [h]
    exact (((StressChord.chordProjST P).contDiff.comp (contDiff_id.sub contDiff_const)).add contDiff_const)
  exact ((StressChord.velocityWeight_facts.1).comp (contDiff_id.sub contDiff_const)).smul hh

theorem locSecond_eq {d : ℕ} (P : CoordinateProj d) (b : Frame) (v n : Pos) :
    locSecond P b v n = fderiv ℝ (fderiv ℝ (locA P b)) v n n := by
  unfold locSecond
  rw [fderiv_clm_apply]
  · simp
  · exact ((locA_smooth P b).fderiv_right (m := 1) (by norm_num)).differentiable (by simp) v
  · exact differentiableAt_const _

theorem locSecond_cont {d : ℕ} (P : CoordinateProj d) (b : Frame) :
    Continuous (fun q : Pos × Pos => locSecond P b q.1 q.2) := by
  simp_rw [locSecond_eq]
  have h := (locA_smooth P b).fderiv_right (m := 1) (by norm_num)
  have h2 := h.continuous_fderiv (by simp)
  exact ((h2.comp continuous_fst).clm_apply continuous_snd).clm_apply continuous_snd

/-- Time-clamped chord integral is jointly continuous, with no endpoint derivatives required. -/
theorem correctionIntegrand_cont {n d : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    {H s : ℝ} (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (P : CoordinateProj d)
    (c : FrameTests d) {b : Frame} (hb : b ∈ c.frames) (hc : c.Valid) (i j : Fin n) (hij : i ≠ j) :
    ContinuousOn (fun τ => correctionIntegrand a P H τ c b i j) (Icc 0 (H*s)) := by
  obtain ⟨_,_,hH1,_⟩ := hH
  have ht : 0 ≤ H*s := mul_nonneg (zero_le_one.trans hH1) hs.1
  let K := restClamp (H*s)
  have hk : Continuous (fun q : ℝ × ℝ => K q.1) := (restClamp_cont _).comp continuous_fst
  have hkm : ∀ q : ℝ × ℝ, K q.1 ∈ Icc 0 (H*s) := fun q => restClamp_mem ht q.1
  obtain ⟨hVi,hZi,_,_⟩ := scaled_pieces ha P hH1 hs b i j
  obtain ⟨hVj,hZj,_,_⟩ := scaled_pieces ha P hH1 hs b j i
  have hN := (scaledN_cont ha hH1 hs hij).comp_continuous hk hkm
  have hVc : Continuous (fun q : ℝ × ℝ => chord q.2 (scaledV a H (K q.1) i) (scaledV a H (K q.1) j)) := by
    unfold chord
    exact ((continuous_const.sub continuous_snd).smul (hVj.comp_continuous hk hkm)).add
      (continuous_snd.smul (hVi.comp_continuous hk hkm))
  have hZc : Continuous (fun q : ℝ × ℝ => chord q.2 (frameZ a P H (K q.1) b i) (frameZ a P H (K q.1) b j)) := by
    unfold chord
    exact ((continuous_const.sub continuous_snd).smul (hZj.comp_continuous hk hkm)).add
      (continuous_snd.smul (hZi.comp_continuous hk hkm))
  have hgrad : Continuous (gradient (c.test b)) := (gradient_differentiable_of_contDiff (hc b hb).2.1).continuous
  let f : ℝ → ℝ → ℝ := fun t u =>
    inner ℝ (locSecond P b (chord u (scaledV a H (K t) i) (scaledV a H (K t) j)) (scaledN a H (K t) i j))
      (gradient (c.test b) (chord u (frameZ a P H (K t) b i) (frameZ a P H (K t) b j)))
  have hf : Continuous f.uncurry := ((locSecond_cont P b).comp (hVc.prodMk hN)).inner (hgrad.comp hZc)
  have hInt := continuous_parametric_integral_of_continuous (μ := volume) hf (isCompact_Icc (a := (0:ℝ)) (b := 1))
  have hW : Continuous (fun t => scaledW a H (K t) i j) := by
    unfold K scaledW
    exact (hVi.comp_continuous (restClamp_cont _) (restClamp_mem ht)).sub
      (hVj.comp_continuous (restClamp_cont _) (restClamp_mem ht))
  have hC : Continuous (fun t => correctionIntegrand a P H (K t) c b i j) :=
    (StressChord.stressPsi_facts.1.continuous.comp hW).mul hInt
  refine hC.continuousOn.congr (fun t ht' => ?_)
  change correctionIntegrand a P H t c b i j = correctionIntegrand a P H (K t) c b i j
  rw [show K t = t from restClamp_eq ht']

theorem ciSum_cont {n d : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    {H s : ℝ} (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (P : CoordinateProj d)
    (c : FrameTests d) (hc : c.Valid) (i j : Fin n) (hij : i ≠ j) :
    ContinuousOn (fun τ => ciSum a P H τ c i j) (Icc 0 (H*s)) := by
  exact continuousOn_finsetSum _ (fun b hb => correctionIntegrand_cont p a ha hH hs P c hb hc i j hij)

/-- B4, exact physical pair form using the C¹ radius extension. -/
theorem pair_level_formula {n d : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a) {H s : ℝ}
    (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (P : CoordinateProj d) (c : FrameTests d) (hc : c.Valid)
    (i j : Fin n) (hij : i ≠ j) {CI Cθ : ℝ} (hCI : ∀ τ ∈ Icc 0 (H * s), |ciSum a P H τ c i j| ≤ CI)
    (hθ : ∀ r, 0 ≤ deriv stressTheta r ∧ deriv stressTheta r ≤ Cθ) :
    |(∫ τ in Icc 0 (H * s), deriv stressTheta (scaledR a H τ i j) * inner ℝ (scaledW a H τ i j) (scaledN a H τ i j) *
        ciSum a P H τ c i j) -
      ∫ ρ in Icc (1 / 2 : ℝ) 1, deriv stressTheta ρ *
        ∑' e : ℝ × ℝ, if CompleteExcursion (fun τ => scaledR a H τ i j) (H * s) ρ e then
          (ciSum a P H e.2 c i j - ciSum a P H e.1 c i j) else 0| ≤ 2 * Cθ * CI := by
  obtain ⟨g,hg,heq,hd,_⟩ := scaledR_c1_extension p a ha hH hs hij
  have ht := mul_nonneg (StressChord.speedScale_pos hH).le hs.1
  have h := generic_pair_level_formula ht hg (ciSum_cont p a ha hH hs P c hc i j hij) hCI hθ
  have he (ρ : ℝ) (e : ℝ × ℝ) : CompleteExcursion g (H*s) ρ e ↔
      CompleteExcursion (fun τ => scaledR a H τ i j) (H*s) ρ e := by
    constructor <;> intro hh <;>
      obtain ⟨h0,hlt,hT,hl,hr,hi⟩ := hh
    · refine ⟨h0,hlt,hT,?_,?_,?_⟩
      · change scaledR a H e.1 i j = ρ; rw [← heq e.1 ⟨h0,hlt.le.trans hT⟩]; exact hl
      · change scaledR a H e.2 i j = ρ; rw [← heq e.2 ⟨h0.trans hlt.le,hT⟩]; exact hr
      · intro t ht'; change scaledR a H t i j < ρ; rw [← heq t ⟨h0.trans ht'.1.le,ht'.2.le.trans hT⟩]; exact hi t ht'
    · refine ⟨h0,hlt,hT,?_,?_,?_⟩
      · rw [heq e.1 ⟨h0,hlt.le.trans hT⟩]; exact hl
      · rw [heq e.2 ⟨h0.trans hlt.le,hT⟩]; exact hr
      · intro t ht'; rw [heq t ⟨h0.trans ht'.1.le,ht'.2.le.trans hT⟩]; exact hi t ht'
  have hleft : (∫ τ in Icc 0 (H*s), deriv stressTheta (g τ)*deriv g τ*ciSum a P H τ c i j) =
      ∫ τ in Icc 0 (H*s), deriv stressTheta (scaledR a H τ i j) * inner ℝ (scaledW a H τ i j) (scaledN a H τ i j) *
        ciSum a P H τ c i j := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro t hm
    simp only [heq t hm,hd t hm,real_inner_comm]
  rw [hleft] at h
  simpa only [he] using h

end RepulsiveChaos.StressRest
