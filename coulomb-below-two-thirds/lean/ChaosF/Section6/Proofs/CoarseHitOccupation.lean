module
public import ChaosF.Section6.Proofs.CoarseOccupation
public import ChaosF.Section6.Proofs.CoarseVisit

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory ChaosF.S6
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- If a curve with derivative bounded by M hits radius r, then its
occupation length at radius 2r is at least min(τ/2,r/M). -/
theorem coarse_hit_occupation (α τ r M : ℝ) (hτ : 0 < τ) (hr : 0 < r) (hM : 0 < M)
    (x v : ℝ → Pos)
    (hx : ∀ t ∈ Icc α (α+τ), HasDerivAt x (v t) t)
    (hv : ∀ t ∈ Icc α (α+τ), ‖v t‖ ≤ M)
    (t₀ : ℝ) (ht₀ : t₀ ∈ Icc α (α+τ)) (hhit : ‖x t₀‖ ≤ r) :
    ENNReal.ofReal (min (τ/2) (r/M)) ≤ volume {t ∈ Icc α (α+τ) | ‖x t‖ ≤ 2*r} := by
  let δ := min (τ/2) (r/M)
  have hδ : 0 < δ := lt_min (half_pos hτ) (div_pos hr hM)
  have hδτ : δ ≤ τ/2 := min_le_left _ _
  have hδr : δ ≤ r/M := min_le_right _ _
  have hclose (t : ℝ) (ht : t ∈ Icc α (α+τ)) (hd : |t-t₀| ≤ δ) : ‖x t‖ ≤ 2*r := by
    have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := x) (f' := v) (s := Icc α (α+τ)) (fun t ht => (hx t ht).hasDerivWithinAt) hv (convex_Icc _ _) ht₀ ht
    rw [Real.norm_eq_abs] at hh
    have hbound := hh.trans (mul_le_mul_of_nonneg_left (hd.trans hδr) hM.le)
    have htri := norm_add_le (x t-x t₀) (x t₀)
    rw [sub_add_cancel] at htri
    have he : M*(r/M)=r := by field_simp
    rw [he] at hbound
    linarith
  by_cases hf : t₀+δ ≤ α+τ
  · have hsub : Icc t₀ (t₀+δ) ⊆ {t ∈ Icc α (α+τ) | ‖x t‖ ≤ 2*r} := by
      intro t ht
      have ht' : t ∈ Icc α (α+τ) := ⟨ht₀.1.trans ht.1,ht.2.trans hf⟩
      exact ⟨ht',hclose t ht' (by rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]; linarith [ht.2])⟩
    refine le_trans ?_ (measure_mono hsub)
    rw [Real.volume_Icc,show t₀+δ-t₀=δ by ring]
  · have hb : α ≤ t₀-δ := by linarith
    have hsub : Icc (t₀-δ) t₀ ⊆ {t ∈ Icc α (α+τ) | ‖x t‖ ≤ 2*r} := by
      intro t ht
      have ht' : t ∈ Icc α (α+τ) := ⟨hb.trans ht.1,ht.2.trans ht₀.2⟩
      exact ⟨ht',hclose t ht' (by rw [abs_of_nonpos (sub_nonpos.mpr ht.2)]; linarith [ht.1])⟩
    refine le_trans ?_ (measure_mono hsub)
    rw [Real.volume_Icc,show t₀-(t₀-δ)=δ by ring]

/-- Absolute velocity drift from an issuing time in the short horizon. -/
theorem coarse_abs_velocity_drift {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : ChaosData T pad C c f) {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ)
    {s α τ : ℝ} (hs : s ∈ Icc α (α+τ))
    (hwin : Icc α (α+τ) ⊆ paddedWindow T pad) (z : Phase) (t : ℝ) (ht : t ∈ Icc α (α+τ)) :
    ‖(φ t s z).2-z.2‖ ≤ C*τ := by
  have hder (u : ℝ) (hu : u ∈ Icc α (α+τ)) :
      HasDerivAt (fun v => (φ v s z).2) (E f u (φ u s z).1) u :=
    (ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt u (hφ.deriv s (hwin hs) u (hwin hu) z)
  have hbound (u : ℝ) (hu : u ∈ Icc α (α+τ)) : ‖E f u (φ u s z).1‖ ≤ C := by
    have hh := hf.field_score_derivatives u (hwin hu) (φ u s z) 0 (by omega)
    simp only [norm_iteratedFDeriv_zero] at hh
    linarith [norm_nonneg (score f u (φ u s z))]
  have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t => (φ t s z).2) (f' := fun t => E f t (φ t s z).1) (s := Icc α (α+τ))
    (fun u hu => (hder u hu).hasDerivWithinAt) hbound (convex_Icc _ _) hs ht
  rw [hφ.self s (hwin hs) z,Real.norm_eq_abs] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [ht.1,hs.2],by linarith [ht.2,hs.1]⟩) hf.C_pos.le)

theorem coarse_ref_hit_occupation {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : ChaosData T pad C c f) {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ)
    {s α τ : ℝ} (hs : s ∈ Icc α (α+τ)) (hτ : 0 < τ)
    (hwin : Icc α (α+τ) ⊆ paddedWindow T pad)
    (z z' : Phase) (r U : ℝ) (hr : 0 < r) (hU : 0 < U)
    (hz : ‖z.2‖ ≤ U) (hz' : ‖z'.2‖ ≤ U)
    (t₀ : ℝ) (ht₀ : t₀ ∈ Icc α (α+τ))
    (hhit : ‖(φ t₀ s z).1-(φ t₀ s z').1‖ ≤ r) :
    ENNReal.ofReal (min (τ/2) (r/(2*(U+C*τ)))) ≤
      volume {t ∈ Icc α (α+τ) | ‖(φ t s z).1-(φ t s z').1‖ ≤ 2*r} := by
  let x := fun t => (φ t s z).1-(φ t s z').1
  let v := fun t => (φ t s z).2-(φ t s z').2
  let M := 2*(U+C*τ)
  have hM : 0 < M := by unfold M; have := hf.C_pos.le; positivity
  have hx (t : ℝ) (ht : t ∈ Icc α (α+τ)) : HasDerivAt x (v t) t :=
    ((ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt t (hφ.deriv s (hwin hs) t (hwin ht) z)).sub
      ((ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt t (hφ.deriv s (hwin hs) t (hwin ht) z'))
  have hv (t : ℝ) (ht : t ∈ Icc α (α+τ)) : ‖v t‖ ≤ M := by
    have h1 := coarse_abs_velocity_drift hf hφ hs hwin z t ht
    have h2 := coarse_abs_velocity_drift hf hφ hs hwin z' t ht
    have h1' := norm_add_le ((φ t s z).2-z.2) z.2
    have h2' := norm_add_le ((φ t s z').2-z'.2) z'.2
    rw [sub_add_cancel] at h1' h2'
    unfold v M
    linarith [norm_sub_le (φ t s z).2 (φ t s z').2]
  exact coarse_hit_occupation α τ r M hτ hr hM x v hx hv t₀ ht₀ hhit
end ChaosF.Proofs
