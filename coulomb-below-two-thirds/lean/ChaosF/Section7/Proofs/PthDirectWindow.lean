module

public import ChaosF.Section7.Proofs.PthWorkVisit
public import ChaosF.Section6.Proofs.PairCapKernel

/-! # A past impact and a future visit restrict the time weight, L8300–8334 -/

@[expose] public section

namespace ChaosF.Proofs

open Set

theorem pth_direct_window {a b s t w r h τ : ℝ} (hab : b-a ≤ h)
    (hs : s ∈ Icc a b) (ht : b ≤ t) (ht' : t-a ≤ τ) (hw : 0 < w) (hr : 0 ≤ r)
    (x : ℝ → Pos) (e : Pos) (he : ‖e‖ = 1) (g : ℝ → ℝ)
    (hd : ∀ u ∈ Icc a t, HasDerivAt (fun v => inner ℝ e (x v)) (g u) u)
    (hm : ∀ u ∈ Icc a t, w/2 ≤ g u) (hxs : ‖x s‖ ≤ r) (hxt : ‖x t‖ ≤ h*w) :
    t-a ≤ 9 * (h + min τ (r/w)) := by
  have hh : 0 ≤ h := (sub_nonneg.mpr (hs.1.trans hs.2)).trans hab
  have hd' := pth_work_visit_dist w a t hw x e he g
    (fun u hu => (hd u hu).hasDerivWithinAt) (fun u hu => by linarith [hm u hu]) (r+h*w)
    (show s ∈ Icc a t from ⟨hs.1,hs.2.trans ht⟩)
    (show t ∈ Icc a t from ⟨hs.1.trans (hs.2.trans ht),le_rfl⟩)
    (hxs.trans (le_add_of_nonneg_right (by positivity))) (hxt.trans (le_add_of_nonneg_left hr))
  rw [dist_comm,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (hs.2.trans ht)),
    show 8*(r+h*w)/w = 8*(r/w) + 8*h by field_simp] at hd'
  have ht₀ : 0 ≤ τ := (sub_nonneg.mpr (hs.1.trans (hs.2.trans ht))).trans ht'
  rcases le_total τ (r/w) with h|h
  · rw [min_eq_left h]; linarith
  · rw [min_eq_right h]; linarith [hs.2,div_nonneg hr hw.le]

theorem pth_direct_kernel {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε r : ℝ} (hε : 0 < ε)
    (x y e : Pos) (he : ‖e‖ = 1) (hr : 0 < r) (hry : r ≤ max ε ‖y‖)
    (hxy : ‖x-y‖ ≤ 1/4 * max ε ‖y‖) :
    ‖coreForce ζ ε x‖ ≤ 4/(max r |inner ℝ e y|)^2 := by
  have h₁ : max r |inner ℝ e y| ≤ max ε ‖y‖ :=
    max_le hry ((abs_real_inner_le_norm _ _).trans (by rw [he,one_mul]; exact le_max_right _ _))
  have h₂ : 3/4 * max ε ‖y‖ ≤ max ε ‖x‖ := by
    have h := norm_sub_le x (x-y)
    rw [sub_sub_cancel] at h
    rcases le_total ε ‖y‖ with hl|hl
    · rw [max_eq_right hl] at hxy ⊢
      linarith [le_max_right ε ‖x‖]
    · rw [max_eq_left hl]
      linarith [le_max_left ε ‖x‖]
  have hx := hε.trans_le (le_max_left ε ‖x‖)
  have hy := hr.trans_le (le_max_left r |inner ℝ e y|)
  refine (cap_core_bound hζ hε x).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h₃ : 3/4 * max r |inner ℝ e y| ≤ max ε ‖x‖ := by linarith
  nlinarith [pow_le_pow_left₀ (by positivity) h₃ 2]

end ChaosF.Proofs
