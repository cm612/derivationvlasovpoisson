module

public import RieszChaos.ProofsB.SignCore.SgqCutA
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

@[expose] public section
namespace RieszChaos.ProofsB
open Set Metric MeasureTheory Convolution

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem sgqc_ind_loc {S : Set (ι × κ → ℝ)} (hS : IsOpen S) :
    LocallyIntegrable (S.indicator fun _ => (1 : ℝ)) volume :=
  (locallyIntegrable_const (1 : ℝ)).indicator hS.measurableSet

theorem sgqc_ind_meas {S : Set (ι × κ → ℝ)} (hS : IsOpen S) :
    Measurable (S.indicator fun _ => (1 : ℝ)) :=
  measurable_const.indicator hS.measurableSet

theorem sgqc_ind_abs {S : Set (ι × κ → ℝ)} (t : ι × κ → ℝ) :
    |S.indicator (fun _ => (1 : ℝ)) t| ≤ 1 := by
  unfold Set.indicator
  split_ifs <;> simp

theorem sgqc_conv_nonneg {K : (ι × κ → ℝ) → ℝ} (hK0 : ∀ x, 0 ≤ K x) (S : Set (ι × κ → ℝ))
    (x : ι × κ → ℝ) :
    0 ≤ (S.indicator (fun _ => (1 : ℝ)) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] K) x := by
  rw [sgqc_conv_apply]
  exact integral_nonneg fun t =>
    mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) t) (hK0 _)

theorem sgqc_conv_le_one {K : (ι × κ → ℝ) → ℝ} (hKc : Continuous K)
    (hKk : HasCompactSupport K) (hK0 : ∀ x, 0 ≤ K x) (hK1 : ∫ x, K x = 1)
    {S : Set (ι × κ → ℝ)} (hS : IsOpen S) (x : ι × κ → ℝ) :
    (S.indicator (fun _ => (1 : ℝ)) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] K) x ≤ 1 := by
  have h := sgqc_bound (sgqc_ind_meas hS) (fun t => sgqc_ind_abs t) hKc hKk x
  have habs : ∀ t, |K t| = K t := fun t => abs_of_nonneg (hK0 t)
  simp only [habs, hK1] at h
  exact (abs_le.mp h).2

theorem sgqc_conv_one {K : (ι × κ → ℝ) → ℝ} {δ : ℝ} {G : Set (ι × κ → ℝ)} (hδ : 0 < δ)
    (hKs : ∀ x, K x ≠ 0 → ‖x‖ < δ / 5) (hK1 : ∫ x, K x = 1)
    {x : ι × κ → ℝ} (hx : x ∈ thickening (δ / 4) G) :
    ((thickening (δ / 2) G).indicator (fun _ => (1 : ℝ)) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
      K) x = 1 := by
  rw [sgqc_conv_apply]
  have hpt : ∀ t, (thickening (δ / 2) G).indicator (fun _ => (1 : ℝ)) t * K (x - t) = K (x - t) := by
    intro t
    by_cases hK : K (x - t) = 0
    · simp [hK]
    · have hd := hKs _ hK
      have ht : t ∈ thickening (δ / 2) G := by
        obtain ⟨z, hz, hzd⟩ := mem_thickening_iff.mp hx
        rw [mem_thickening_iff]
        refine ⟨z, hz, ?_⟩
        have h1 := dist_triangle t x z
        have h2 : dist t x = ‖x - t‖ := by rw [dist_comm, dist_eq_norm]
        linarith
      simp [Set.indicator_of_mem ht]
  calc ∫ t, (thickening (δ / 2) G).indicator (fun _ => (1 : ℝ)) t * K (x - t)
      = ∫ t, K (x - t) := integral_congr_ae (ae_of_all _ hpt)
    _ = ∫ t, K t := integral_sub_left_eq_self K volume x
    _ = 1 := hK1

theorem sgqc_conv_supp {K : (ι × κ → ℝ) → ℝ} {δ : ℝ} {G : Set (ι × κ → ℝ)}
    (hKs : ∀ x, K x ≠ 0 → ‖x‖ < δ / 5)
    {x : ι × κ → ℝ} (hx : x ∉ thickening (δ / 2 + δ / 5) G) :
    ((thickening (δ / 2) G).indicator (fun _ => (1 : ℝ)) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
      K) x = 0 := by
  rw [sgqc_conv_apply]
  have hpt : ∀ t, (thickening (δ / 2) G).indicator (fun _ => (1 : ℝ)) t * K (x - t) = 0 := by
    intro t
    by_cases hK : K (x - t) = 0
    · simp [hK]
    · by_cases ht : t ∈ thickening (δ / 2) G
      · exfalso
        apply hx
        obtain ⟨z, hz, hzd⟩ := mem_thickening_iff.mp ht
        rw [mem_thickening_iff]
        refine ⟨z, hz, ?_⟩
        have h1 := dist_triangle x t z
        have h2 : dist x t = ‖x - t‖ := dist_eq_norm x t
        have h3 := hKs _ hK
        linarith
      · simp [Set.indicator_apply, ht]
  calc ∫ t, (thickening (δ / 2) G).indicator (fun _ => (1 : ℝ)) t * K (x - t)
      = ∫ t, (0 : ℝ) := integral_congr_ae (ae_of_all _ hpt)
    _ = 0 := by simp

theorem sgqc_tsupp_cth {K : (ι × κ → ℝ) → ℝ} {δ : ℝ} (G : Set (ι × κ → ℝ))
    (hKs : ∀ x, K x ≠ 0 → ‖x‖ < δ / 5) :
    tsupport ((thickening (δ / 2) G).indicator (fun _ => (1 : ℝ)) ⋆[ContinuousLinearMap.mul ℝ ℝ,
      volume] K) ⊆ cthickening (δ / 2 + δ / 5) G := by
  have hs : Function.support ((thickening (δ / 2) G).indicator (fun _ => (1 : ℝ)) ⋆[
      ContinuousLinearMap.mul ℝ ℝ, volume] K) ⊆ thickening (δ / 2 + δ / 5) G := by
    intro x hx
    by_contra h
    exact hx (sgqc_conv_supp hKs h)
  exact closure_minimal (hs.trans (thickening_subset_cthickening _ _)) isClosed_cthickening

theorem sgqc_meas {P : Type*} [MeasurableSpace P] {δ : ℝ} (G : P → Set (ι × κ → ℝ))
    (K : (ι × κ → ℝ) → ℝ) (hK : Continuous K)
    (hG : MeasurableSet {q : P × (ι × κ → ℝ) | q.2 ∈ thickening (δ / 2) (G q.1)}) :
    Measurable fun q : P × (ι × κ → ℝ) =>
      ((thickening (δ / 2) (G q.1)).indicator (fun _ => (1 : ℝ)) ⋆[ContinuousLinearMap.mul ℝ ℝ,
        volume] K) q.2 := by
  have hA : MeasurableSet {r : (P × (ι × κ → ℝ)) × (ι × κ → ℝ) |
      r.2 ∈ thickening (δ / 2) (G r.1.1)} :=
    hG.preimage ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have h1 : Measurable ({r : (P × (ι × κ → ℝ)) × (ι × κ → ℝ) |
      r.2 ∈ thickening (δ / 2) (G r.1.1)}.indicator fun _ => (1 : ℝ)) :=
    measurable_const.indicator hA
  have h2 : Measurable (fun r : (P × (ι × κ → ℝ)) × (ι × κ → ℝ) => K (r.1.2 - r.2)) :=
    hK.measurable.comp ((measurable_snd.comp measurable_fst).sub measurable_snd)
  have hF : StronglyMeasurable (fun r : (P × (ι × κ → ℝ)) × (ι × κ → ℝ) =>
      {r : (P × (ι × κ → ℝ)) × (ι × κ → ℝ) | r.2 ∈ thickening (δ / 2) (G r.1.1)}.indicator
        (fun _ => (1 : ℝ)) r * K (r.1.2 - r.2)) :=
    (h1.mul h2).stronglyMeasurable
  have hI := MeasureTheory.StronglyMeasurable.integral_prod_right' (ν := (volume : Measure (ι × κ → ℝ))) hF
  convert hI.measurable using 1
  funext q
  rw [sgqc_conv_apply]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  by_cases h : t ∈ thickening (δ / 2) (G q.1) <;> simp [Set.indicator_apply, h]

theorem sgqc_cpt {K : (ι × κ → ℝ) → ℝ} {δ : ℝ} (hδ : 0 < δ) (G : Set (ι × κ → ℝ))
    (hKs : ∀ x, K x ≠ 0 → ‖x‖ < δ / 5) (hG : Bornology.IsBounded G) :
    HasCompactSupport ((thickening (δ / 2) G).indicator (fun _ => (1 : ℝ)) ⋆[
      ContinuousLinearMap.mul ℝ ℝ, volume] K) := by
  unfold HasCompactSupport
  apply Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport _)
  exact (hG.cthickening).subset (sgqc_tsupp_cth G hKs)

theorem sgq_cutoff {ι κ P : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [MeasurableSpace P] {δ : ℝ} (hδ : 0 < δ) (G : P → Set (ι × κ → ℝ)) :
    ∃ ψ : P → (ι × κ → ℝ) → ℝ, (∀ p, ContDiff ℝ (⊤ : ℕ∞) (ψ p)) ∧
      (∀ p x, 0 ≤ ψ p x ∧ ψ p x ≤ 1) ∧
      (∀ p, ∀ x ∈ thickening (δ / 4) (G p), ψ p x = 1) ∧
      (∀ p, tsupport (ψ p) ⊆ thickening δ (G p)) ∧
      (∀ p, Bornology.IsBounded (G p) → HasCompactSupport (ψ p)) ∧
      (∀ (U : P → Set (ι × κ → ℝ)) (M : ℕ),
        SgqCl U (fun _ _ _ => 1) (fun _ => 1) M Finset.univ ψ) ∧
      (MeasurableSet {q : P × (ι × κ → ℝ) | q.2 ∈ thickening (δ / 2) (G q.1)} →
        Measurable fun q : P × (ι × κ → ℝ) => ψ q.1 q.2) := by
  obtain ⟨K, hKd, hKc, hK0, hK1, hKs⟩ : ∃ K : (ι × κ → ℝ) → ℝ, ContDiff ℝ (⊤ : ℕ∞) K ∧
      HasCompactSupport K ∧ (∀ x, 0 ≤ K x) ∧ (∫ x, K x = 1) ∧
      (∀ x, K x ≠ 0 → ‖x‖ < δ / 5) := by
    let ρ : ContDiffBump (0 : ι × κ → ℝ) := ⟨δ / 10, δ / 5, by positivity, by linarith⟩
    refine ⟨ρ.normed volume, ρ.contDiff_normed, ρ.hasCompactSupport_normed,
      fun x => ρ.nonneg_normed x, ρ.integral_normed, fun x hx => ?_⟩
    have hx' : x ∈ Function.support (ρ.normed volume) := hx
    rw [ρ.support_normed_eq] at hx'
    exact mem_ball_zero_iff.mp hx'
  refine ⟨fun p x => ((thickening (δ / 2) (G p)).indicator (fun _ => (1 : ℝ)) ⋆[
      ContinuousLinearMap.mul ℝ ℝ, volume] K) x, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    exact hKc.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
      (sgqc_ind_loc isOpen_thickening) hKd
  · intro p x
    exact ⟨sgqc_conv_nonneg hK0 _ x,
      sgqc_conv_le_one hKd.continuous hKc hK0 hK1 isOpen_thickening x⟩
  · intro p x hx
    exact sgqc_conv_one hδ hKs hK1 hx
  · intro p
    show tsupport _ ⊆ _
    exact (sgqc_tsupp_cth (G p) hKs).trans (cthickening_subset_thickening' hδ (by linarith) _)
  · intro p hb
    exact sgqc_cpt hδ (G p) hKs hb
  · intro U M
    exact sgqc_cl U (fun p => (thickening (δ / 2) (G p)).indicator (fun _ => (1 : ℝ)))
      (fun p => sgqc_ind_meas isOpen_thickening) (fun p t => sgqc_ind_abs t)
      (fun p => sgqc_ind_loc isOpen_thickening) M K hKd hKc
  · intro hG
    exact sgqc_meas G K hKd.continuous hG

end RieszChaos.ProofsB
