module
public import ChaosF.Section6.Proofs.ProbeTime

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory RealInnerProductSpace
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- On a short interval a visiting trajectory has nearly constant speed
relative to its initial velocity unless the initial speed is already
comparable to the radius divided by the interval length. -/
theorem coarse_visit_velocity (α τ r C : ℝ) (hτ : 0 < τ) (hr : 0 ≤ r) (hC : 0 ≤ C)
    (hsmall : C*τ^2 ≤ 1/8) (x v a : ℝ → Pos)
    (hx : ∀ t ∈ Icc α (α+τ), HasDerivAt x (v t) t)
    (hv : ∀ t ∈ Icc α (α+τ), HasDerivAt v (a t) t)
    (ha : ∀ t ∈ Icc α (α+τ), ‖a t‖ ≤ C*‖x t‖)
    (t₀ : ℝ) (ht₀ : t₀ ∈ Icc α (α+τ)) (hvisit : ‖x t₀‖ ≤ r) :
    ∀ t ∈ Icc α (α+τ), ‖v t-v α‖ ≤ 2*C*τ*(r+τ*‖v α‖) := by
  let I := Icc α (α+τ)
  have hα : α ∈ I := ⟨le_rfl,by linarith⟩
  have hxC : ContinuousOn (fun t => ‖x t‖) I := fun t ht => (hx t ht).continuousAt.continuousWithinAt.norm
  have hvC : ContinuousOn (fun t => ‖v t‖) I := fun t ht => (hv t ht).continuousAt.continuousWithinAt.norm
  obtain ⟨tx,htx,hmaxx⟩ := isCompact_Icc.exists_isMaxOn ⟨α,hα⟩ hxC
  obtain ⟨tv,htv,hmaxv⟩ := isCompact_Icc.exists_isMaxOn ⟨α,hα⟩ hvC
  let X := ‖x tx‖
  let V := ‖v tv‖
  have hX : 0 ≤ X := norm_nonneg _
  have hV : 0 ≤ V := norm_nonneg _
  have hlen (t u : ℝ) (ht : t ∈ I) (hu : u ∈ I) : |t-u| ≤ τ := abs_le.mpr ⟨by linarith [hu.2,ht.1],by linarith [ht.2,hu.1]⟩
  have hxd (t u : ℝ) (ht : t ∈ I) (hu : u ∈ I) : ‖x t-x u‖ ≤ V*τ := by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := x) (f' := v) (s := I) (fun t ht => (hx t ht).hasDerivWithinAt) (fun t ht => hmaxv ht) (convex_Icc _ _) hu ht
    exact h.trans (by rw [Real.norm_eq_abs]; gcongr; exact hlen t u ht hu)
  have hvd (t u : ℝ) (ht : t ∈ I) (hu : u ∈ I) : ‖v t-v u‖ ≤ C*X*τ := by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := v) (f' := a) (s := I) (fun t ht => (hv t ht).hasDerivWithinAt)
      (fun t ht => (ha t ht).trans (mul_le_mul_of_nonneg_left (hmaxx ht) hC)) (convex_Icc _ _) hu ht
    exact h.trans (by rw [Real.norm_eq_abs]; gcongr; exact hlen t u ht hu)
  have hXb : X ≤ r+V*τ := by
    have h := norm_add_le (x tx-x t₀) (x t₀)
    rw [sub_add_cancel] at h
    linarith [hxd tx t₀ htx ht₀]
  have hVb : V ≤ ‖v α‖+C*X*τ := by
    have h := norm_add_le (v tv-v α) (v α)
    rw [sub_add_cancel] at h
    linarith [hvd tv α htv hα]
  have hXb' : X ≤ 2*(r+τ*‖v α‖) := by
    have h1 := mul_le_mul_of_nonneg_right hVb hτ.le
    have h2 := mul_le_mul_of_nonneg_right hsmall hX
    nlinarith
  intro t ht
  calc
    _ ≤ C*X*τ := hvd t α ht hα
    _ ≤ C*(2*(r+τ*‖v α‖))*τ := by gcongr
    _ = _ := by ring

/-- Uniform visit length times initial relative speed. This bound includes
slow pairs (where the trivial time bound is enough) and arbitrary large
speeds; no global velocity cutoff is needed. -/
theorem coarse_visit_length (α τ r C : ℝ) (hτ : 0 < τ) (hr : 0 < r) (hC : 0 ≤ C)
    (hsmall : C*τ^2 ≤ 1/8) (x v a : ℝ → Pos)
    (hx : ∀ t ∈ Icc α (α+τ), HasDerivAt x (v t) t)
    (hv : ∀ t ∈ Icc α (α+τ), HasDerivAt v (a t) t)
    (ha : ∀ t ∈ Icc α (α+τ), ‖a t‖ ≤ C*‖x t‖) :
    ENNReal.ofReal ‖v α‖ * volume {t ∈ Icc α (α+τ) | ‖x t‖ ≤ r} ≤ ENNReal.ofReal (8*r) := by
  let I := Icc α (α+τ)
  let J := {t ∈ I | ‖x t‖ ≤ r}
  let w := ‖v α‖
  have hw : 0 ≤ w := norm_nonneg _
  change ENNReal.ofReal w * volume J ≤ _
  by_cases hslow : w*τ ≤ r
  · have hj : volume J ≤ ENNReal.ofReal τ := by
      refine (measure_mono (show J ⊆ I from fun t ht => ht.1)).trans ?_
      rw [Real.volume_Icc,show α+τ-α=τ by ring]
    calc
      _ ≤ ENNReal.ofReal w * ENNReal.ofReal τ := by gcongr
      _ = ENNReal.ofReal (w*τ) := (ENNReal.ofReal_mul hw).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)
  by_cases hne : J.Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty.mp hne,measure_empty,mul_zero]
    exact zero_le
  obtain ⟨t₀,ht₀⟩ := hne
  have hwpos : 0 < w := by by_contra! hh; nlinarith
  let e := w⁻¹ • v α
  have he : ‖e‖=1 := by unfold e; rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hw)]; exact inv_mul_cancel₀ hwpos.ne'
  have hev : inner ℝ e (v α)=w := by unfold e; rw [real_inner_smul_left,real_inner_self_eq_norm_sq]; change w⁻¹*w^2=w; field_simp
  have hd := coarse_visit_velocity α τ r C hτ hr.le hC hsmall x v a hx hv ha t₀ ht₀.1 ht₀.2
  have hclose (t : ℝ) (ht : t ∈ I) : ‖v t-v α‖ ≤ w/2 := by
    calc
      _ ≤ 2*C*τ*(r+τ*w) := hd t ht
      _ ≤ 2*C*τ*(2*τ*w) := by gcongr; linarith
      _ ≤ w/2 := by nlinarith [mul_le_mul_of_nonneg_right hsmall hw]
  let g := fun t => inner ℝ e (x t)
  have hder (t : ℝ) (ht : t ∈ I) : HasDerivAt (fun t => g t-(w/2)*t) (inner ℝ e (v t)-w/2) t := by
    have hh := ((innerSL ℝ e).hasFDerivAt.comp_hasDerivAt t (hx t ht)).sub ((hasDerivAt_id t).const_mul (w/2))
    change HasDerivAt (fun t => g t-(w/2)*t) (inner ℝ e (v t)-w/2*1) t at hh; simpa only [mul_one] using hh
  have hmono (t : ℝ) (ht : t ∈ I) : 0 ≤ inner ℝ e (v t)-w/2 := by
    have hi := abs_real_inner_le_norm e (v t-v α)
    rw [he,one_mul,inner_sub_right,hev] at hi
    linarith [(abs_le.mp (hi.trans (hclose t ht))).1]
  have hm : MonotoneOn (fun t => g t-(w/2)*t) I := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun t ht => (hder t ht).continuousAt.continuousWithinAt)
    · exact fun t ht => (hder t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hder t (interior_subset ht)).deriv]
      exact hmono t (interior_subset ht)
  have hg (t : ℝ) (ht : t ∈ J) : |g t| ≤ r := by
    have hh := abs_real_inner_le_norm e (x t)
    rw [he,one_mul] at hh
    exact hh.trans ht.2
  have hdiam (t u : ℝ) (ht : t ∈ J) (hu : u ∈ J) : |t-u| ≤ 4*r/w := by
    by_cases hle : u ≤ t
    · have hh := hm hu.1 ht.1 hle
      rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      exact (le_div_iff₀ hwpos).mpr (by nlinarith [(abs_le.mp (hg t ht)).2,(abs_le.mp (hg u hu)).1])
    · have hh := hm ht.1 hu.1 (le_of_not_ge hle)
      rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge hle)),neg_sub]
      exact (le_div_iff₀ hwpos).mpr (by nlinarith [(abs_le.mp (hg u hu)).2,(abs_le.mp (hg t ht)).1])
  have hsub : J ⊆ Icc (t₀-4*r/w) (t₀+4*r/w) := by
    intro t ht
    obtain ⟨h1,h2⟩ := abs_le.mp (hdiam t t₀ ht ht₀)
    exact ⟨by linarith,by linarith⟩
  have hb : volume J ≤ ENNReal.ofReal (8*r/w) := by
    refine (measure_mono hsub).trans ?_
    rw [Real.volume_Icc]
    apply ENNReal.ofReal_le_ofReal
    change t₀+4*r/w-(t₀-4*r/w) ≤ 8*r/w
    ring_nf
    exact le_rfl
  calc
    _ ≤ ENNReal.ofReal w * ENNReal.ofReal (8*r/w) := by gcongr
    _ = _ := by rw [←ENNReal.ofReal_mul hw]; congr 1; field_simp

end ChaosF.Proofs
