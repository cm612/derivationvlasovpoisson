module

public import VPFPChaos.Tracking.A4.A4Residuals
public import VPFPChaos.Tracking.A4.A4EnergyBridge
public import VPFPChaos.Tracking.A4.A4StartTimeCont
public import VPFPChaos.Tracking.A4.Measurability
public import VPFPChaos.Tracking.A4.A4Arithmetic
public import VPFPChaos.Tracking.A4.UniformBackward
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# A4 support: measurability part of the weighted space-time `L²` energy input

The frozen residual `trkA4_EnergyL2Input` asks for two things:

1. a.e. measurability in `s` of the weighted `L²` slice
   `s ↦ ∫ |G(s,z)|² w(z) dz` on `(0,t]`;
2. the weighted space-time bound `ν ∫₀ᵗ ∫ |G|² w ≤ C a⁻¹`.

This file proves the measurability requirement unconditionally, in both the slice
form of `trkA4_EnergyL2Input` and the joint product form of
`trkA4_EnergyL2InputTeX`.  The proof uses continuity of the reference endpoint in
`(s,z)` (uniform Lipschitz in the initial phase and continuity in the starting time),
dominated convergence in the noise, and Mathlib's measurability of the Fréchet
derivative with respect to a continuous parameter.  It also records the exact
decomposition of the two energy inputs into a proved measurability predicate and a
single scalar bound predicate, so that a later proof of the bound discharges the
residual immediately.
-/

@[expose] public section

namespace VPFPChaos.Tracking.A4

open CoulombCutoff MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open VPFPChaos.Tracking.Interface

/-- Joint continuity in `(s,z)` of the endpoint map of an A4 flow on `[0,t] × Phase`.
Uniform Lipschitz dependence on the initial phase is combined with continuity in the
starting time `s` for fixed phase. -/
lemma trkA4_end_continuous_prod {T C₀ ν : ℝ} (hT : 0 ≤ T) (hν : 0 ≤ ν) (hC₀ : 0 ≤ C₀)
    {E : ℝ → Pos → Pos}
    (hE_meas : Measurable (fun p : ℝ × Pos => E p.1 p.2))
    (hE_bdd : ∀ r ∈ Icc (0 : ℝ) T, ∀ x : Pos, ‖E r x‖ ≤ C₀)
    (hE_lip : ∀ r ∈ Icc (0 : ℝ) T, ∀ x y : Pos, ‖E r x - E r y‖ ≤ C₀ * ‖x - y‖)
    {W : Measure C(ℝ≥0, Pos)}
    {Φ : ℝ → ℝ → Phase → C(ℝ≥0, Pos) → ℝ → Phase}
    (hΦ : trkA4_Flow ν T E W Φ) (w : C(ℝ≥0, Pos)) {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    ContinuousOn (fun p : ℝ × Phase => trkA4_end Φ w p.1 t p.2)
      (Icc (0 : ℝ) t ×ˢ (univ : Set Phase)) := by
  rw [Metric.continuousOn_iff]
  intro p₀ hp₀ ε hε
  obtain ⟨s₀, z₀⟩ := p₀
  have hs₀ : s₀ ∈ Icc (0 : ℝ) t := hp₀.1
  have hcont_s : ContinuousWithinAt (fun s : ℝ => trkA4_end Φ w s t z₀) (Icc (0 : ℝ) t) s₀ :=
    (trkA4_end_continuous_start hT hν hC₀ hE_meas hE_bdd hE_lip hΦ w z₀ ht0 htT).continuousWithinAt hs₀
  rw [Metric.continuousWithinAt_iff] at hcont_s
  obtain ⟨δs, hδs_pos, hδs⟩ := hcont_s (ε / 2) (by positivity)
  let L : ℝ := Real.exp ((max 1 C₀) * T)
  have hLpos : 0 < L := Real.exp_pos _
  let δz : ℝ := ε / (2 * (L + 1))
  have hδz_pos : 0 < δz := by dsimp [δz]; positivity
  let δ : ℝ := min δs δz
  have hδpos : 0 < δ := lt_min hδs_pos hδz_pos
  refine ⟨δ, hδpos, ?_⟩
  intro p hp hdist
  obtain ⟨s, z⟩ := p
  have hs : s ∈ Icc (0 : ℝ) t := hp.1
  have hdist' : max (dist s s₀) (dist z z₀) < δ := by
    simpa [Prod.dist_eq] using hdist
  have hdist_s : dist s s₀ < δs := (le_max_left _ _).trans_lt hdist' |>.trans_le (min_le_left _ _)
  have hdist_z : dist z z₀ < δz := (le_max_right _ _).trans_lt hdist' |>.trans_le (min_le_right _ _)
  have hs_start : ‖trkA4_end Φ w s t z₀ - trkA4_end Φ w s₀ t z₀‖ < ε / 2 := by
    simpa [dist_eq_norm] using hδs hs hdist_s
  have hs_z : ‖trkA4_end Φ w s t z - trkA4_end Φ w s t z₀‖ ≤ L * ‖z - z₀‖ := by
    have h₁ := hΦ.isRefFrom s t hs.1 hs.2 htT z w
    have h₂ := hΦ.isRefFrom s t hs.1 hs.2 htT z₀ w
    have hlip := trkA4_path_lip_start hT hν hC₀ hE_meas hE_bdd hE_lip hs.1 hs.2 htT h₁ h₂
    simpa [trkA4_end, L] using hlip
  have hz_le : ‖z - z₀‖ < δz := by simpa [dist_eq_norm] using hdist_z
  have hL_inv : L * δz ≤ ε / 2 := by
    dsimp [δz]
    have hden : 0 < 2 * (L + 1) := by positivity
    rw [mul_div_assoc', div_le_iff₀ hden]
    nlinarith [hLpos]
  have hz_term : L * ‖z - z₀‖ < ε / 2 :=
    (mul_lt_mul_of_pos_left hz_le hLpos).trans_le hL_inv
  have hsplit : trkA4_end Φ w s t z - trkA4_end Φ w s₀ t z₀ =
      (trkA4_end Φ w s t z - trkA4_end Φ w s t z₀) +
        (trkA4_end Φ w s t z₀ - trkA4_end Φ w s₀ t z₀) := by abel
  rw [dist_eq_norm, hsplit]
  have hz_lt : ‖trkA4_end Φ w s t z - trkA4_end Φ w s t z₀‖ < ε / 2 :=
    lt_of_le_of_lt hs_z hz_term
  calc ‖(trkA4_end Φ w s t z - trkA4_end Φ w s t z₀) +
        (trkA4_end Φ w s t z₀ - trkA4_end Φ w s₀ t z₀)‖
      ≤ ‖trkA4_end Φ w s t z - trkA4_end Φ w s t z₀‖ +
          ‖trkA4_end Φ w s t z₀ - trkA4_end Φ w s₀ t z₀‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hz_lt hs_start
    _ = ε := by ring

/-- Joint continuity in `(s,z)` of the backward function `u` on `[0,t] × Phase`. -/
lemma trkA4_u_continuous_prod {φ : Pos → ℝ} (hφ : trkA4_Mollifier φ) {a : ℝ} (ha : 0 < a)
    {ν T C₀ : ℝ} (hT : 0 ≤ T) (hν : 0 ≤ ν) (hC₀ : 0 ≤ C₀)
    {E : ℝ → Pos → Pos}
    (hE_meas : Measurable (fun p : ℝ × Pos => E p.1 p.2))
    (hE_bdd : ∀ r ∈ Icc (0 : ℝ) T, ∀ x : Pos, ‖E r x‖ ≤ C₀)
    (hE_lip : ∀ r ∈ Icc (0 : ℝ) T, ∀ x y : Pos, ‖E r x - E r y‖ ≤ C₀ * ‖x - y‖)
    {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W)
    {Φ : ℝ → ℝ → Phase → C(ℝ≥0, Pos) → ℝ → Phase}
    (hΦ : trkA4_Flow ν T E W Φ) {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T)
    (y : Pos) (k : Fin 3) :
    ContinuousOn (fun p : ℝ × Phase => trkA4_u φ a W Φ p.1 t y k p.2)
      (Icc (0 : ℝ) t ×ˢ (univ : Set Phase)) := by
  have : IsProbabilityMeasure W := hW.isProbabilityMeasure
  obtain ⟨Cb, hCb_nn, hCb⟩ := trkA4_u_integrand_bound (φ := φ) hφ
  let S : Set (ℝ × Phase) := Icc (0 : ℝ) t ×ˢ (univ : Set Phase)
  let F : (ℝ × Phase) → C(ℝ≥0, Pos) → ℝ := fun p w =>
    trkA4_Ja φ a y ((trkA4_end Φ w p.1 t p.2).1) k
  have hF_meas : ∀ p ∈ S, AEStronglyMeasurable (F p) W := by
    intro p hp
    have hs : p.1 ∈ Icc (0 : ℝ) t := hp.1
    exact (trkA4_u_integrand_aemeasurable hφ ha hΦ hs.1 hs.2 htT y k p.2).aestronglyMeasurable
  have hF_bound : ∀ p ∈ S, ∀ᵐ w ∂W, ‖F p w‖ ≤ Cb * a ^ (-(2 : ℝ)) := by
    intro p _hp
    exact Eventually.of_forall fun w => hCb a ha W Φ p.1 t y k p.2 w
  have hbound_int : Integrable (fun _ : C(ℝ≥0, Pos) => Cb * a ^ (-(2 : ℝ))) W :=
    integrable_const _
  have hF_cont : ∀ᵐ w ∂W, ContinuousOn (fun p : ℝ × Phase => F p w) S := by
    filter_upwards with w
    have hend := trkA4_end_continuous_prod hT hν hC₀ hE_meas hE_bdd hE_lip hΦ w ht0 htT
    have hfst : ContinuousOn (fun p : ℝ × Phase => (trkA4_end Φ w p.1 t p.2).1) S :=
      continuous_fst.comp_continuousOn hend
    exact (trkA4_Ja_continuous hφ ha y k).comp_continuousOn hfst
  have hmain := continuousOn_of_dominated (μ := W) (F := F)
    (bound := fun _ => Cb * a ^ (-(2 : ℝ))) hF_meas hF_bound hbound_int hF_cont
  simpa [trkA4_u, F, trkA4_end] using hmain

/-- Measurability of `‖G(s,z)‖²` jointly in `(s,z)` on the restricted product measure
`(volume.restrict (Ioc 0 t)).prod volume`. -/
lemma trkA4_G_norm_sq_aemeasurable {φ : Pos → ℝ} (hφ : trkA4_Mollifier φ) {a : ℝ} (ha : 0 < a)
    {ν T C₀ : ℝ} (hT : 0 ≤ T) (hν : 0 ≤ ν) (hC₀ : 0 ≤ C₀)
    {E : ℝ → Pos → Pos}
    (hE_meas : Measurable (fun p : ℝ × Pos => E p.1 p.2))
    (hE_bdd : ∀ r ∈ Icc (0 : ℝ) T, ∀ x : Pos, ‖E r x‖ ≤ C₀)
    (hE_lip : ∀ r ∈ Icc (0 : ℝ) T, ∀ x y : Pos, ‖E r x - E r y‖ ≤ C₀ * ‖x - y‖)
    {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W)
    {Φ : ℝ → ℝ → Phase → C(ℝ≥0, Pos) → ℝ → Phase}
    (hΦ : trkA4_Flow ν T E W Φ) {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T)
    (y : Pos) (k : Fin 3) :
    AEMeasurable (fun p : ℝ × Phase =>
        ENNReal.ofReal (‖trkA4_G φ a W Φ p.1 t y k p.2‖ ^ 2))
      ((volume.restrict (Ioc (0 : ℝ) t)).prod volume) := by
  let cl : ℝ → ℝ := fun s => max 0 (min s t)
  have hcl_cont : Continuous cl := by fun_prop
  have hcl_mem : ∀ s : ℝ, cl s ∈ Icc (0 : ℝ) t := by
    intro s
    have h1 : 0 ≤ cl s := le_max_left _ _
    have h2 : cl s ≤ t := max_le ht0 (min_le_right _ _)
    exact ⟨h1, h2⟩
  have huc_cont : Continuous (fun q : ℝ × Phase =>
      trkA4_u φ a W Φ (cl q.1) t y k q.2) := by
    have hcont := trkA4_u_continuous_prod hφ ha hT hν hC₀ hE_meas hE_bdd hE_lip hW hΦ ht0 htT y k
    let c : ℝ × Phase → ℝ × Phase := fun q => (cl q.1, q.2)
    have hc : Continuous c := hcl_cont.comp continuous_fst |>.prodMk continuous_snd
    have hmem : ∀ q : ℝ × Phase, c q ∈ Icc (0 : ℝ) t ×ˢ (univ : Set Phase) := by
      intro q
      exact ⟨hcl_mem q.1, mem_univ _⟩
    have h := hcont.comp_continuous hc hmem
    simpa only [Function.comp_def, c, cl] using h
  let f : (ℝ × Phase) → Pos → ℝ := fun p v =>
    trkA4_u φ a W Φ (cl p.1) t y k (p.2.1, v)
  have hf_cont : Continuous f.uncurry := by
    have hmap : Continuous (fun q : (ℝ × Phase) × Pos => (q.1.1, (q.1.2.1, q.2))) := by
      fun_prop
    have hcomp : Continuous (fun q : (ℝ × Phase) × Pos =>
        (fun r : ℝ × Phase => trkA4_u φ a W Φ (cl r.1) t y k r.2)
          (q.1.1, (q.1.2.1, q.2))) :=
      huc_cont.comp hmap
    have hfun : Function.uncurry f = fun q : (ℝ × Phase) × Pos =>
        (fun r : ℝ × Phase => trkA4_u φ a W Φ (cl r.1) t y k r.2)
          (q.1.1, (q.1.2.1, q.2)) := by
      funext q; rfl
    rw [hfun]
    exact hcomp
  have hfd_meas : Measurable (fun q : (ℝ × Phase) × Pos => fderiv ℝ (f q.1) q.2) :=
    measurable_fderiv_with_param ℝ hf_cont
  have hfd_eval : Measurable (fun p : ℝ × Phase => fderiv ℝ (f p) p.2.2) := by
    have hpair : Measurable (fun p : ℝ × Phase => (p, p.2.2)) :=
      measurable_id.prodMk (continuous_snd.measurable.comp continuous_snd.measurable)
    have h := hfd_meas.comp hpair
    simpa only [Function.comp_def] using h
  have hnorm_meas : Measurable (fun p : ℝ × Phase =>
      ENNReal.ofReal (‖fderiv ℝ (f p) p.2.2‖ ^ 2)) :=
    ENNReal.measurable_ofReal.comp
      ((hfd_eval.norm.pow_const 2))
  refine hnorm_meas.aemeasurable.congr ?_
  have hae_mem : ∀ᵐ p ∂((volume.restrict (Ioc (0 : ℝ) t)).prod (volume : Measure Phase)),
      p.1 ∈ Ioc (0 : ℝ) t := by
    have hmeasure : ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) t)).prod (volume : Measure Phase)
        ((Ioc (0 : ℝ) t)ᶜ ×ˢ (univ : Set Phase)) = 0 := by
      rw [Measure.prod_prod, Measure.restrict_apply (measurableSet_Ioc.compl)]
      simp
    have hset : ((Ioc (0 : ℝ) t)ᶜ ×ˢ (univ : Set Phase)) =
        {p : ℝ × Phase | p.1 ∉ Ioc (0 : ℝ) t} := by
      ext p; simp
    rw [hset] at hmeasure
    exact (ae_iff.mpr hmeasure)
  filter_upwards [hae_mem] with p hp
  have hcl_eq : cl p.1 = p.1 := by
    dsimp [cl]
    have h0 : 0 < p.1 := hp.1
    have hle : p.1 ≤ t := hp.2
    rw [min_eq_left hle, max_eq_right h0.le]
  have hfun : (fun v : Pos => trkA4_u φ a W Φ p.1 t y k (p.2.1, v)) = f p := by
    funext v
    simp [f, hcl_eq]
  have hGnorm : ‖trkA4_G φ a W Φ p.1 t y k p.2‖ = ‖fderiv ℝ (f p) p.2.2‖ := by
    unfold trkA4_G
    rw [trkA4_norm_gradient_eq]
    rw [← hfun]
  rw [hGnorm]

/-- The measurability conjunct of `trkA4_EnergyL2Input`, as an exact proposition. -/
def trkA4_EnergyL2Measurable : Prop :=
  ∀ (T C₀ m κ : ℝ), 0 < T → 3 < m → 0 < κ →
  ∀ (φ : Pos → ℝ), trkA4_Mollifier φ →
  ∀ (lam : ℝ), 0 < lam → lam ≤ κ / 2 → lam ≤ 1 / 2 →
  ∀ (ν : ℝ), 0 < ν → ν ≤ 1 →
  ∀ (E : ℝ → Pos → Pos),
    Measurable (fun p : ℝ × Pos => E p.1 p.2) →
    (∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos, ‖E t x‖ ≤ C₀) →
    (∀ t ∈ Icc (0 : ℝ) T, ∀ x y : Pos, ‖E t x - E t y‖ ≤ C₀ * ‖x - y‖) →
  ∀ (W : Measure C(ℝ≥0, Pos)), IsWienerMeasure W →
  ∀ (N : ℕ), 2 ≤ N →
  ∀ (Φ : ℝ → ℝ → Phase → C(ℝ≥0, Pos) → ℝ → Phase),
    trkA4_Flow ν T E W Φ →
    ∀ (y : Pos) (k : Fin 3) (t : ℝ), 0 ≤ t → t ≤ T →
      AEMeasurable (fun s : ℝ =>
          ∫⁻ z : Phase,
            ENNReal.ofReal (trkA4_w m lam z) *
              ENNReal.ofReal
                (‖trkA4_G φ (trkA4_a N) W Φ s t y k z‖ ^ 2) ∂volume)
        (volume.restrict (Ioc (0 : ℝ) t))

/-- The measurability conjunct of `trkA4_EnergyL2Input` is proved unconditionally. -/
theorem trkA4_energyL2Measurable_proved : trkA4_EnergyL2Measurable := by
  intro T C₀ m κ hT hm hκ φ hφ lam hlam hlamκ hlam1 ν hν hν1 E hE_meas hE_bdd hE_lip
    W hW N hN Φ hΦ y k t ht0 htT
  have hTle : 0 ≤ T := hT.le
  have hC₀ : 0 ≤ C₀ := (norm_nonneg (E 0 0)).trans (hE_bdd 0 ⟨le_rfl, hTle⟩ 0)
  have ha : 0 < trkA4_a N := trkA4_a_pos hN
  have hG := trkA4_G_norm_sq_aemeasurable (φ := φ) hφ ha hTle hν.le hC₀
    hE_meas hE_bdd hE_lip hW hΦ ht0 htT y k
  have hw_meas : Measurable (fun z : Phase => ENNReal.ofReal (trkA4_w m lam z)) := by
    have hw : Measurable (fun z : Phase => trkA4_w m lam z) := by
      unfold trkA4_w
      fun_prop
    exact ENNReal.measurable_ofReal.comp hw
  have hjoint : AEMeasurable (fun p : ℝ × Phase =>
      ENNReal.ofReal (trkA4_w m lam p.2) *
        ENNReal.ofReal (‖trkA4_G φ (trkA4_a N) W Φ p.1 t y k p.2‖ ^ 2))
      ((volume.restrict (Ioc (0 : ℝ) t)).prod volume) :=
    (hw_meas.comp measurable_snd).aemeasurable.mul hG
  have hslice := AEMeasurable.lintegral_prod_right' hjoint
  simpa [Function.uncurry] using hslice

/-- The joint measurability conjunct of `trkA4_EnergyL2InputTeX`, as an exact
proposition. -/
def trkA4_EnergyL2TeXMeasurable : Prop :=
  ∀ (T C₀ m κ : ℝ), 0 < T → 3 < m → 0 < κ →
  ∀ (φ : Pos → ℝ), trkA4_Mollifier φ →
  ∀ (lam : ℝ), 0 < lam → lam ≤ κ / 2 → lam ≤ 1 / 2 →
  ∀ (ν : ℝ), 0 < ν → ν ≤ 1 →
  ∀ (E : ℝ → Pos → Pos),
    Measurable (fun p : ℝ × Pos => E p.1 p.2) →
    (∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos, ‖E t x‖ ≤ C₀) →
    (∀ t ∈ Icc (0 : ℝ) T, ∀ x y : Pos, ‖E t x - E t y‖ ≤ C₀ * ‖x - y‖) →
  ∀ (W : Measure C(ℝ≥0, Pos)), IsWienerMeasure W →
  ∀ (N : ℕ), 2 ≤ N →
  ∀ (Φ : ℝ → ℝ → Phase → C(ℝ≥0, Pos) → ℝ → Phase),
    trkA4_Flow ν T E W Φ →
    ∀ (y : Pos) (k : Fin 3) (t : ℝ), 0 ≤ t → t ≤ T →
      AEMeasurable (fun p : ℝ × Phase =>
          ENNReal.ofReal
            (‖trkA4_G φ (trkA4_a N) W Φ p.1 t y k p.2‖ ^ 2 *
              trkA4_w m lam p.2))
        ((volume.restrict (Ioc (0 : ℝ) t)).prod volume)

/-- The joint measurability conjunct of `trkA4_EnergyL2InputTeX` is proved
unconditionally. -/
theorem trkA4_energyL2TeXMeasurable_proved : trkA4_EnergyL2TeXMeasurable := by
  intro T C₀ m κ hT hm hκ φ hφ lam hlam hlamκ hlam1 ν hν hν1 E hE_meas hE_bdd hE_lip
    W hW N hN Φ hΦ y k t ht0 htT
  have hTle : 0 ≤ T := hT.le
  have hC₀ : 0 ≤ C₀ := (norm_nonneg (E 0 0)).trans (hE_bdd 0 ⟨le_rfl, hTle⟩ 0)
  have ha : 0 < trkA4_a N := trkA4_a_pos hN
  have hG := trkA4_G_norm_sq_aemeasurable (φ := φ) hφ ha hTle hν.le hC₀
    hE_meas hE_bdd hE_lip hW hΦ ht0 htT y k
  have hw_meas : Measurable (fun z : Phase => ENNReal.ofReal (trkA4_w m lam z)) := by
    have hw : Measurable (fun z : Phase => trkA4_w m lam z) := by
      unfold trkA4_w
      fun_prop
    exact ENNReal.measurable_ofReal.comp hw
  have hjoint : AEMeasurable (fun p : ℝ × Phase =>
      ENNReal.ofReal (‖trkA4_G φ (trkA4_a N) W Φ p.1 t y k p.2‖ ^ 2) *
        ENNReal.ofReal (trkA4_w m lam p.2))
      ((volume.restrict (Ioc (0 : ℝ) t)).prod volume) :=
    hG.mul (hw_meas.comp measurable_snd).aemeasurable
  refine hjoint.congr ?_
  filter_upwards with p
  rw [← ENNReal.ofReal_mul (sq_nonneg _)]

/-- The space-time bound conjunct of `trkA4_EnergyL2Input`, as a single isolated
proposition. -/
def trkA4_EnergyL2Bound : Prop :=
  ∀ (T C₀ m κ : ℝ), 0 < T → 3 < m → 0 < κ →
  ∀ (φ : Pos → ℝ), trkA4_Mollifier φ →
  ∀ (lam : ℝ), 0 < lam → lam ≤ κ / 2 → lam ≤ 1 / 2 →
    ∃ C : ℝ, 0 < C ∧
      ∀ (ν : ℝ), 0 < ν → ν ≤ 1 →
      ∀ (E : ℝ → Pos → Pos),
        Measurable (fun p : ℝ × Pos => E p.1 p.2) →
        (∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos, ‖E t x‖ ≤ C₀) →
        (∀ t ∈ Icc (0 : ℝ) T, ∀ x y : Pos, ‖E t x - E t y‖ ≤ C₀ * ‖x - y‖) →
      ∀ (W : Measure C(ℝ≥0, Pos)), IsWienerMeasure W →
      ∀ (N : ℕ), 2 ≤ N →
      ∀ (Φ : ℝ → ℝ → Phase → C(ℝ≥0, Pos) → ℝ → Phase),
        trkA4_Flow ν T E W Φ →
        ∀ (y : Pos) (k : Fin 3) (t : ℝ), 0 ≤ t → t ≤ T →
          ENNReal.ofReal ν * ∫⁻ s in Set.Ioc (0 : ℝ) t,
              (∫⁻ z : Phase,
                ENNReal.ofReal (trkA4_w m lam z) *
                  ENNReal.ofReal
                    (‖trkA4_G φ (trkA4_a N) W Φ s t y k z‖ ^ 2)) ≤
            ENNReal.ofReal (C * (trkA4_a N)⁻¹)

/-- The exact energy input follows from the proved measurability conjunct and the
single scalar space-time bound. -/
theorem trkA4_energyL2Input_of_bound (hB : trkA4_EnergyL2Bound) :
    trkA4_EnergyL2Input := by
  intro T C₀ m κ hT hm hκ φ hφ lam hlam hlamκ hlam1
  obtain ⟨C, hCpos, hC⟩ := hB T C₀ m κ hT hm hκ φ hφ lam hlam hlamκ hlam1
  refine ⟨C, hCpos, ?_⟩
  intro ν hν hν1 E hE_meas hE_bdd hE_lip W hW N hN Φ hΦ y k t ht0 htT
  exact ⟨trkA4_energyL2Measurable_proved T C₀ m κ hT hm hκ φ hφ lam hlam hlamκ hlam1
      ν hν hν1 E hE_meas hE_bdd hE_lip W hW N hN Φ hΦ y k t ht0 htT,
    hC ν hν hν1 E hE_meas hE_bdd hE_lip W hW N hN Φ hΦ y k t ht0 htT⟩


/-- The space-time bound conjunct of `trkA4_EnergyL2InputTeX`, in the TeX-shaped
form with the weight inside `ENNReal.ofReal`. -/
def trkA4_EnergyL2TeXBound : Prop :=
  ∀ (T C₀ m κ : ℝ), 0 < T → 3 < m → 0 < κ →
  ∀ (φ : Pos → ℝ), trkA4_Mollifier φ →
  ∀ (lam : ℝ), 0 < lam → lam ≤ κ / 2 → lam ≤ 1 / 2 →
    ∃ C : ℝ, 0 < C ∧
      ∀ (ν : ℝ), 0 < ν → ν ≤ 1 →
      ∀ (E : ℝ → Pos → Pos),
        Measurable (fun p : ℝ × Pos => E p.1 p.2) →
        (∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos, ‖E t x‖ ≤ C₀) →
        (∀ t ∈ Icc (0 : ℝ) T, ∀ x y : Pos, ‖E t x - E t y‖ ≤ C₀ * ‖x - y‖) →
      ∀ (W : Measure C(ℝ≥0, Pos)), IsWienerMeasure W →
      ∀ (N : ℕ), 2 ≤ N →
      ∀ (Φ : ℝ → ℝ → Phase → C(ℝ≥0, Pos) → ℝ → Phase),
        trkA4_Flow ν T E W Φ →
        ∀ (y : Pos) (k : Fin 3) (t : ℝ), 0 ≤ t → t ≤ T →
          ENNReal.ofReal ν * ∫⁻ s in Set.Ioc (0 : ℝ) t,
              (∫⁻ z : Phase,
                ENNReal.ofReal
                  (‖trkA4_G φ (trkA4_a N) W Φ s t y k z‖ ^ 2 *
                    trkA4_w m lam z)) ≤
            ENNReal.ofReal (C * (trkA4_a N)⁻¹)

/-- The proved TeX measurability conjunct and the TeX space-time bound give the exact
TeX-shaped energy input. -/
theorem trkA4_energyL2TeX_of_bound (hB : trkA4_EnergyL2TeXBound) :
    trkA4_EnergyL2InputTeX := by
  intro T C₀ m κ hT hm hκ φ hφ lam hlam hlamκ hlam1
  obtain ⟨C, hCpos, hC⟩ := hB T C₀ m κ hT hm hκ φ hφ lam hlam hlamκ hlam1
  refine ⟨C, hCpos, ?_⟩
  intro ν hν hν1 E hE_meas hE_bdd hE_lip W hW N hN Φ hΦ y k t ht0 htT
  exact ⟨trkA4_energyL2TeXMeasurable_proved T C₀ m κ hT hm hκ φ hφ lam hlam hlamκ hlam1
      ν hν hν1 E hE_meas hE_bdd hE_lip W hW N hN Φ hΦ y k t ht0 htT,
    hC ν hν hν1 E hE_meas hE_bdd hE_lip W hW N hN Φ hΦ y k t ht0 htT⟩

/-- The exact energy input `trkA4_EnergyL2Input` from the TeX-shaped scalar bound. -/
theorem trkA4_energyL2Input_of_tex_bound (hB : trkA4_EnergyL2TeXBound) :
    trkA4_EnergyL2Input :=
  trkA4_EnergyL2Input_of_tex (trkA4_energyL2TeX_of_bound hB)

end VPFPChaos.Tracking.A4
