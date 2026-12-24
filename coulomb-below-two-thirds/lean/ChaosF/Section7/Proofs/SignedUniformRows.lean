module

public import ChaosF.Section2.Proofs.ImpAbs

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory ChaosF.Proofs
open scoped ENNReal

/-- Uniform Bernstein over all receiver labels for the two-component
centered row. The two coordinates are tested without requiring their
independence. -/
theorem signed_uniform_rows {n : ℕ} (μ : Measure Phase) [IsProbabilityMeasure μ]
    (Y : Phase → Phase → Phase) (hYj : Measurable (fun p : Phase × Phase => Y p.1 p.2))
    (hYi : ∀ x, Integrable (Y x) μ) (hYc : ∀ x, ∫ z, Y x z ∂μ = 0)
    {b V : ℝ} (hb : 0 < b) (hV : 0 ≤ V)
    (hYb : ∀ x z, ‖Y x z‖ ≤ b) (hYv : ∀ x, ∫ z, ‖Y x z‖^2 ∂μ ≤ V)
    {t : ℝ} (ht : 0 ≤ t) (S : Finset (Fin (n+1))) :
    ∃ G : Set (Fin (n+1) → Phase), MeasurableSet G ∧
      (Measure.pi fun _ : Fin (n+1) => μ) Gᶜ ≤
        2*(∑ _i : Fin (n+1), ENNReal.ofReal (6*Real.exp (-t))) ∧
      ∀ Z ∈ G, ∀ i, ‖∑ j ∈ S.filter (fun j => j≠i), Y (Z i) (Z j)‖ < xt_thr n V b t := by
  let p : Bool → Phase →L[ℝ] Pos := fun e =>
    if e then ContinuousLinearMap.fst ℝ Pos Pos else ContinuousLinearMap.snd ℝ Pos Pos
  have hpb (e) (z : Phase) : ‖p e z‖ ≤ ‖z‖ := by
    cases e
    · exact norm_snd_le z
    · exact norm_fst_le z
  have hYsq (x : Phase) : Integrable (fun z => ‖Y x z‖^2) μ := by
    apply Integrable.of_bound ((hYi x).aestronglyMeasurable.norm.pow 2) (b^2)
    exact ae_of_all _ fun z => by
      change ‖‖Y x z‖ ^ 2‖ ≤ b ^ 2
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hYb x z) 2
  have htest (e : Bool) := ia_row_generic μ (fun x z => p e (Y x z))
    ((p e).continuous.measurable.comp hYj)
    (fun x => ((p e).continuous.measurable.comp (hYj.comp (measurable_const.prodMk measurable_id))))
    (fun x => (p e).integrable_comp (hYi x))
    (fun x => by rw [(p e).integral_comp_comm (hYi x),hYc,map_zero])
    hb hV (fun x z => (hpb e _).trans (hYb x z))
    (fun x => (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) (hYsq x)
      (ae_of_all _ fun z => pow_le_pow_left₀ (norm_nonneg _) (hpb e (Y x z)) 2)).trans (hYv x))
    ht S
  obtain ⟨G₁,hG₁m,hG₁p,hG₁⟩ := htest true
  obtain ⟨G₂,hG₂m,hG₂p,hG₂⟩ := htest false
  refine ⟨G₁ ∩ G₂,hG₁m.inter hG₂m,?_,?_⟩
  · rw [compl_inter]
    exact (measure_union_le _ _).trans ((add_le_add hG₁p hG₂p).trans_eq (by rw [two_mul]))
  · intro Z hZ i
    rw [Prod.norm_def,max_lt_iff]
    have he (e : Bool) : p e (∑ j ∈ S.filter (fun j => j≠i), Y (Z i) (Z j)) =
        ∑ j ∈ S.filter (fun j => j≠i), p e (Y (Z i) (Z j)) := map_sum _ _ _
    have h₁ := hG₁ Z hZ.1 i
    have h₂ := hG₂ Z hZ.2 i
    rw [←he true] at h₁
    rw [←he false] at h₂
    exact ⟨h₁,h₂⟩

end ChaosF.S7
