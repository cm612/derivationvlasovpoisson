module

public import ChaosF.Section7.Proofs.TwoVisitPersistence
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory
open scoped ENNReal

/-- Upper occupation of a crossing in the dyadic speed class containing
the relative speed at a visit. Compare to the tangent line at that
visit. The smallness condition keeps the error in the velocity below
one quarter of the lowest speed in the class. -/
theorem signed_tube_dwell {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X V A : ℝ → E) (a b t₀ h r w C : ℝ)
    (ht₀ : t₀ ∈ Icc a b) (hlen : b-a ≤ h) (hh : 0 ≤ h)
    (hr : 0 ≤ r) (hw : 0 < w) (hrw : r ≤ h*w)
    (hC : 0 ≤ C) (hsmall : C*h^2 ≤ 1/24)
    (hX : ∀ t ∈ Icc a b, HasDerivAt X (V t) t)
    (hV : ∀ t ∈ Icc a b, HasDerivAt V (A t) t)
    (hA : ∀ t ∈ Icc a b, ‖A t‖ ≤ C*‖X t‖)
    (hx₀ : ‖X t₀‖ ≤ r) (hv₀ : w/2 ≤ ‖V t₀‖ ∧ ‖V t₀‖ ≤ w) :
    volume {t ∈ Icc a b | ‖X t‖ ≤ r} ≤ ENNReal.ofReal (16*r/w) := by
  have hsmall' : C*h^2 ≤ 1/4 := hsmall.trans (by norm_num)
  have hrel := visit_relative_cap X V A a b t₀ h r w ht₀ hlen hh hw hrw C hC hsmall' hX hV hA hx₀ hv₀.2
  have hlen' (t) (ht : t ∈ Icc a b) : |t-t₀| ≤ h := abs_le.mpr
    ⟨by linarith [ht.1,ht₀.2],by linarith [ht.2,ht₀.1]⟩
  have hxb (t) (ht : t ∈ Icc a b) : ‖X t‖ ≤ 3*h*w := by
    have hi := norm_add_le (X t-X t₀) (X t₀)
    rw [sub_add_cancel] at hi
    have he := (hrel t ht).2.trans (mul_le_mul_of_nonneg_left (hlen' t ht) (by positivity))
    nlinarith
  have hvb (t) (ht : t ∈ Icc a b) : ‖V t-V t₀‖ ≤ w/8 := by
    have he : ‖V t-V t₀‖ ≤ C*(3*h*w)*|t-t₀| := by
      simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f:=V) (f':=A) (s:=Icc a b) (fun u hu => (hV u hu).hasDerivWithinAt)
        (fun u hu => (hA u hu).trans (mul_le_mul_of_nonneg_left (hxb u hu) hC))
        (convex_Icc a b) ht₀ ht
    calc
      _ ≤ C*(3*h*w)*h := he.trans (mul_le_mul_of_nonneg_left (hlen' t ht) (by positivity))
      _ = (C*h^2)*(3*w) := by ring
      _ ≤ (1/24)*(3*w) := mul_le_mul_of_nonneg_right hsmall (by positivity)
      _ = _ := by ring
  let L := fun t => X t-(t-t₀) • V t₀
  have hlin (t) (ht : t ∈ Icc a b) : ‖L t-L t₀‖ ≤ (w/8)*|t-t₀| := by
    simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f:=L) (f':=fun t => V t-V t₀) (s:=Icc a b) (fun u hu => by
        have hc : HasDerivAt (fun v : ℝ => (v-t₀) • V t₀) (V t₀) u := by
          simpa using ((hasDerivAt_id u).sub_const t₀).smul_const (V t₀)
        exact ((hX u hu).sub hc).hasDerivWithinAt)
      hvb (convex_Icc a b) ht₀ ht
  have hhit (t) (ht : t∈Icc a b) (hx : ‖X t‖ ≤ r) : |t-t₀| ≤ 8*r/w := by
    have htri := norm_sub_le (X t-X t₀) (L t-L t₀)
    have hid : X t-X t₀-(L t-L t₀) = (t-t₀) • V t₀ := by
      unfold L
      rw [sub_self,zero_smul,sub_zero]
      abel
    rw [hid,norm_smul,Real.norm_eq_abs] at htri
    have hb := (norm_sub_le (X t) (X t₀)).trans (add_le_add hx hx₀)
    have hc := mul_le_mul_of_nonneg_left hv₀.1 (abs_nonneg (t-t₀))
    apply (le_div_iff₀ hw).mpr
    nlinarith [hlin t ht]
  refine (measure_mono (show {t ∈ Icc a b | ‖X t‖ ≤ r} ⊆ Icc (t₀-8*r/w) (t₀+8*r/w) from ?_)).trans_eq ?_
  · intro t ht
    have he := abs_le.mp (hhit t ht.1 ht.2)
    exact ⟨by linarith [he.1],by linarith [he.2]⟩
  · rw [Real.volume_Icc]
    congr 1
    ring

end ChaosF.S7
