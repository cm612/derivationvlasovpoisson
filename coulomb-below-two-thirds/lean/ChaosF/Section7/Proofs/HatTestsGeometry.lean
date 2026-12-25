module

public import ChaosF.Section7.Proofs.ArrProbeMotion
public import ChaosF.Section7.Proofs.ArrProbeDiameter
public import ChaosF.Section7.Proofs.QDerivativeTime

/-! # Coarse time support and motion of an individual translated visit -/

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set S6 S7
open scoped ENNReal

/-- A correction of size at most half the coarse radius leaves a hit
in the same coarse time set, provided the doubled test ball fits
inside the remaining half radius. -/
theorem hat_tests_time_support {F : Pred} {N : ℕ} (s : ℝ) (Zh : Config N)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N)
    (hexp : Real.exp (max 1 Cf * scTau N) ≤ 2)
    (ξ : Fin N → Pos) (hξ : ∀ k, ‖ξ k‖ ≤ 1) (i j : Fin N)
    (t : ℝ) (ht : t ∈ Icc s F.θ) (Q : Pos) (hQ : ‖Q‖ ≤ scRf N / 2)
    (r : ℝ) (hr : 2*r ≤ scRf N / 2)
    (hhit : ‖(F.dz s (shift Zh ξ) i j t).1 + Q‖ ≤ 2*r) :
    t ∈ probeTimeSet (F := F) s Zh i j := by
  let Z := shift Zh ξ
  let Y := (F.dz s Z i j t).1
  let A := (F.rel s Z i j t).1
  let B := (F.rel s Zh i j t).1
  have h₁ : ‖Y - A‖ ≤ 2*scRf N := (cap_pred_rel_errors s Z P Bs T pad Cf cf h i j t ht).1
  have h₂ : ‖A - B‖ ≤ 4*scRf N :=
    (norm_fst_le _).trans (nc_shift_bound s P Bs T pad Cf cf h hexp Zh ξ hξ i j t
      ⟨h.mem.1.trans ht.1,ht.2⟩)
  have hY : ‖Y‖ ≤ scRf N := by
    have H := norm_sub_le (Y+Q) Q
    rw [add_sub_cancel_right] at H
    have hh : ‖Y+Q‖ ≤ 2*r := hhit
    linarith
  refine ⟨ht, ?_⟩
  change ‖B‖ ≤ _
  have H₁ := norm_sub_le Y (Y-A)
  rw [sub_sub_cancel] at H₁
  have H₂ := norm_sub_le A (A-B)
  rw [sub_sub_cancel] at H₂
  linarith

/-- A uniform bound on the correction derivative adds at most one
coarse speed to the Lipschitz bound of the ordinary predictor. -/
theorem hat_tests_motion {F : Pred} {N : ℕ} (L : Restart N) (χ : ℝ → ℝ)
    (Zh : Config N) (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ)
    (h : F.Setup L.I.a P Bs T pad Cf cf N) {Λ : ℝ} (hL : L.Ok F Λ)
    (hexp : Real.exp (max 1 Cf * scTau N) ≤ 2)
    (hs : 2*Cf*scTau N+2*(scRf N/scTau N) ≤ scBf N/2) (hr : 16*scRf N ≤ scBf N)
    (ξ : Fin N → Pos) (hξ : ∀ k, ‖ξ k‖ ≤ 1) (i j : Fin N)
    (hfast : scBf N/2 ≤ spd F L false (shift Zh ξ) i j) (c : Bool)
    (hQ : c = true → ∀ t ∈ Icc L.I.b L.T', ‖deriv (Qhat F L χ Zh (shift Zh ξ) i j) t‖ ≤
      spd F L false Zh i j) :
    let Z := shift Zh ξ
    let Y := fun t => ypos F L false Z i j t + if c then Qhat F L χ Zh Z i j t else 0
    ∀ s ∈ Icc L.I.b L.T', ∀ t ∈ Icc L.I.b L.T', s ≤ t →
      ‖Y t - Y s‖ ≤ (5*spd F L false Zh i j) * (t-s) := by
  intro Z Y s hs' t ht' hst
  have hsub : Icc L.I.b L.T' ⊆ Icc L.I.a F.θ := Icc_subset_Icc hL.order hL.stop
  have hbase := (arr_probe_motion L.I.a Zh P Bs T pad Cf cf h hexp hs hr ξ hξ i j hfast).2
    t (hsub ht') s (hsub hs')
  rw [abs_of_nonneg (sub_nonneg.mpr hst)] at hbase
  let w := spd F L false Zh i j
  have hw : 0 ≤ w := norm_nonneg _
  let Q := Qhat F L χ Zh Z i j
  have hder (u : ℝ) (hu : u ∈ Icc L.I.b L.T') :
      HasDerivWithinAt Q (deriv Q u) (Icc L.I.b L.T') u := by
    have H := q_derivative_time L P Bs T pad Cf cf Λ h hL χ Zh Z i j u hu
    simpa only [Q, H.deriv] using H.hasDerivWithinAt
  cases hc : c
  · change ‖ypos F L false Z i j t + (if c then Q t else 0) -
        (ypos F L false Z i j s + (if c then Q s else 0))‖ ≤ (5*w)*(t-s)
    simp [hc]
    exact hbase.trans (mul_le_mul_of_nonneg_right (by change 4*w ≤ 5*w; linarith) (sub_nonneg.mpr hst))
  · have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hder
        (hQ hc) (convex_Icc _ _) hs' ht'
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hst)] at H
    change ‖ypos F L false Z i j t + (if c then Q t else 0) -
        (ypos F L false Z i j s + (if c then Q s else 0))‖ ≤ (5*w)*(t-s)
    simp only [hc, if_true]
    rw [show ypos F L false Z i j t + Q t - (ypos F L false Z i j s + Q s) =
      (ypos F L false Z i j t - ypos F L false Z i j s) + (Q t - Q s) by abel]
    exact (norm_add_le _ _).trans ((add_le_add hbase H).trans_eq (by change 4*w*(t-s)+w*(t-s)=_; ring))

/-- The same coarse time support has short volume at the weaker
coarse speed threshold used by the actual fine visit event. -/
theorem hat_tests_time_volume {F : Pred} {N : ℕ} (s : ℝ) (Zh : Config N)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (i j : Fin N)
    (hsmall : 2*Cf*scTau N ≤ scBf N/8) (hfast : scBf N/4 ≤ ‖(F.rel s Zh i j F.α).2‖) :
    volume (probeTimeSet (F := F) s Zh i j) ≤
      ENNReal.ofReal (200*scRf N/‖(F.rel s Zh i j F.α).2‖) := by
  let S := probeTimeSet (F := F) s Zh i j
  let d := 100*scRf N/‖(F.rel s Zh i j F.α).2‖
  by_cases hne : S.Nonempty
  · obtain ⟨t₀, ht₀⟩ := hne
    have hsub : S ⊆ Icc (t₀-d) (t₀+d) := by
      intro t ht
      obtain ⟨h₁,h₂⟩ := abs_le.mp (arr_probe_diameter s Zh P Bs T pad Cf cf h i j hsmall hfast t ht t₀ ht₀)
      change -d ≤ t-t₀ at h₁
      change t-t₀ ≤ d at h₂
      exact ⟨by linarith, by linarith⟩
    refine (measure_mono hsub).trans ?_
    rw [Real.volume_Icc]
    apply ENNReal.ofReal_le_ofReal
    unfold d
    ring_nf
    exact le_rfl
  · rw [show probeTimeSet (F := F) s Zh i j = ∅ from not_nonempty_iff_eq_empty.mp hne, measure_empty]
    exact zero_le

end ChaosF.Proofs
