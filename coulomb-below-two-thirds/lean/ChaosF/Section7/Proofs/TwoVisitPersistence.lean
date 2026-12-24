module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr

@[expose] public section

namespace ChaosF.S7

open Set

/-- A relative velocity cap propagates on a short common horizon.
The estimate is independent of the absolute velocities of the paths. -/
theorem visit_relative_cap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X V A : ℝ → E) (a b t₀ L r w : ℝ) (ht₀ : t₀ ∈ Icc a b) (hL : b-a ≤ L)
    (hL0 : 0 ≤ L) (hw : 0 < w) (hr : r ≤ L*w)
    (K : ℝ) (hK : 0 ≤ K) (hsmall : K*L^2 ≤ 1/4)
    (hX : ∀ t ∈ Icc a b, HasDerivAt X (V t) t)
    (hV : ∀ t ∈ Icc a b, HasDerivAt V (A t) t)
    (hA : ∀ t ∈ Icc a b, ‖A t‖ ≤ K*‖X t‖)
    (hx₀ : ‖X t₀‖ ≤ r) (hv₀ : ‖V t₀‖ ≤ w) :
    ∀ t ∈ Icc a b, ‖V t‖ ≤ 2*w ∧ ‖X t-X t₀‖ ≤ (2*w)*|t-t₀| := by
  have hne : (Icc a b).Nonempty := ⟨t₀, ht₀⟩
  obtain ⟨tx, htx, hxmax⟩ := isCompact_Icc.exists_isMaxOn hne
    (fun t ht => (hX t ht).continuousAt.continuousWithinAt.norm)
  obtain ⟨tv, htv, hvmax⟩ := isCompact_Icc.exists_isMaxOn hne
    (fun t ht => (hV t ht).continuousAt.continuousWithinAt.norm)
  let x := ‖X tx‖
  let v := ‖V tv‖
  have hx : ∀ t ∈ Icc a b, ‖X t‖ ≤ x := fun t ht => hxmax ht
  have hv : ∀ t ∈ Icc a b, ‖V t‖ ≤ v := fun t ht => hvmax ht
  have hv0 : 0 ≤ v := norm_nonneg _
  have hx0 : 0 ≤ x := norm_nonneg _
  have hlen (t : ℝ) (ht : t ∈ Icc a b) : |t-t₀| ≤ L := by
    exact abs_le.mpr ⟨by linarith [ht.1, ht₀.2], by linarith [ht.2, ht₀.1]⟩
  have hdx (t : ℝ) (ht : t ∈ Icc a b) : ‖X t-X t₀‖ ≤ v*|t-t₀| := by
    simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := X) (f' := V) (s := Icc a b) (fun z hz => (hX z hz).hasDerivWithinAt)
      hv (convex_Icc a b) ht₀ ht
  have hdv (t : ℝ) (ht : t ∈ Icc a b) : ‖V t-V t₀‖ ≤ (K*x)*|t-t₀| := by
    simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := V) (f' := A) (s := Icc a b) (fun z hz => (hV z hz).hasDerivWithinAt)
      (fun z hz => (hA z hz).trans (mul_le_mul_of_nonneg_left (hx z hz) hK))
      (convex_Icc a b) ht₀ ht
  have hxb : x ≤ r + L*v := by
    have h := norm_add_le (X tx-X t₀) (X t₀)
    rw [sub_add_cancel] at h
    have hd := (hdx tx htx).trans (mul_le_mul_of_nonneg_left (hlen tx htx) hv0)
    dsimp [x]
    nlinarith
  have hvb : v ≤ w + (K*L)*x := by
    have h := norm_add_le (V tv-V t₀) (V t₀)
    rw [sub_add_cancel] at h
    have hd := (hdv tv htv).trans (mul_le_mul_of_nonneg_left (hlen tv htv) (by positivity))
    dsimp [v]
    nlinarith
  have hv2 : v ≤ 2*w := by
    have h1 := mul_le_mul_of_nonneg_left hxb (show 0 ≤ K*L by positivity)
    have h2 := mul_le_mul_of_nonneg_left hr (show 0 ≤ K*L by positivity)
    have h3 := mul_le_mul_of_nonneg_right hsmall hv0
    have h4 := mul_le_mul_of_nonneg_right hsmall hw.le
    nlinarith
  intro t ht
  exact ⟨(hv t ht).trans hv2, (hdx t ht).trans (mul_le_mul_of_nonneg_right hv2 (abs_nonneg _))⟩

/-- On the time interval of radius `r/w` around the visit, the radius only
grows by a fixed factor. Applies on either side of the visit time. -/
theorem visit_relative_persistence {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X V A : ℝ → E) (a b t₀ L r w : ℝ) (ht₀ : t₀ ∈ Icc a b) (hL : b-a ≤ L)
    (hL0 : 0 ≤ L) (hw : 0 < w) (hr : r ≤ L*w)
    (K : ℝ) (hK : 0 ≤ K) (hsmall : K*L^2 ≤ 1/4)
    (hX : ∀ t ∈ Icc a b, HasDerivAt X (V t) t)
    (hV : ∀ t ∈ Icc a b, HasDerivAt V (A t) t)
    (hA : ∀ t ∈ Icc a b, ‖A t‖ ≤ K*‖X t‖)
    (hx₀ : ‖X t₀‖ ≤ r) (hv₀ : ‖V t₀‖ ≤ w)
    (t : ℝ) (ht : t ∈ Icc a b) (hd : |t-t₀| ≤ r/w) :
    ‖X t‖ ≤ 3*r ∧ ‖V t‖ ≤ 2*w := by
  obtain ⟨hv, hx⟩ := visit_relative_cap X V A a b t₀ L r w ht₀ hL hL0 hw hr
    K hK hsmall hX hV hA hx₀ hv₀ t ht
  refine ⟨?_, hv⟩
  have h := norm_add_le (X t-X t₀) (X t₀)
  rw [sub_add_cancel] at h
  have hd' := (le_div_iff₀ hw).mp hd
  nlinarith

end ChaosF.S7
