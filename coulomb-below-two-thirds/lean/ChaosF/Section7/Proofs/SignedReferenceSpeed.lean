module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section3.Proofs.RegBasicRef
public import ChaosF.Section7.Proofs.SignedClassOccupation
public import ChaosF.Section7.Proofs.SignedSpeedClasses

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory ChaosF.Proofs Classical
open scoped ENNReal

/-- The forward nominal velocity box for two coarse marks. -/
theorem signed_reference_speed {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseData T pad Cf cf f) {φ : ℝ → ℝ → Phase → Phase}
    (hφ : RepulsiveChaos.ReferenceFlow T pad f φ) {a h : ℝ} (ha : a∈paddedWindow T pad)
    (hW : Icc a (a+h) ⊆ paddedWindow T pad) (z : Phase) (t : ℝ) (ht : t∈Icc a (a+h)) :
    ‖(φ t a z).2-z.2‖ ≤ Cf*h := by
  have hd (s : ℝ) (hs : s∈Icc a (a+h)) :
      HasDerivAt (fun u => (φ u a z).2) (ChaosF.E f s (φ s a z).1) s :=
    (ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt s (hφ.deriv a ha s (hW hs) z)
  have hcap (s : ℝ) (hs : s∈Icc a (a+h)) : ‖ChaosF.E f s (φ s a z).1‖ ≤ Cf :=
    rg_E_bound hf (hW hs) (φ s a z)
  have hleft : a ∈ Icc a (a+h) := ⟨le_rfl,ht.1.trans ht.2⟩
  have he := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun u => (φ u a z).2) (f' := fun s => ChaosF.E f s (φ s a z).1)
    (s := Icc a (a+h)) (fun s hs => (hd s hs).hasDerivWithinAt) hcap
    (convex_Icc _ _) hleft ht
  rw [hφ.self a ha z,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht.1)] at he
  exact he.trans (mul_le_mul_of_nonneg_left (by linarith [ht.2]) hf.C_pos.le)

/-- The occupation of a spatial shell in the actual forward interval
is bounded by dyadic speed tests on the nominal interval. The bound is
uniform in the endpoint of the actual step. -/
theorem signed_reference_class_occupation {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseData T pad Cf cf f) {φ : ℝ → ℝ → Phase → Phase}
    (hφ : RepulsiveChaos.ReferenceFlow T pad f φ) {a b h R r : ℝ}
    (ha : a∈paddedWindow T pad) (hW : Icc a (a+h) ⊆ paddedWindow T pad)
    (hab : a ≤ b) (hlen : b ≤ a+h) (hh : 0 < h) (hr : 0 < r)
    (hsmall : Cf*h^2 ≤ 1/24) (z w : Phase) (hz : ‖z.2‖ ≤ R) (hw : ‖w.2‖ ≤ R)
    (K : ℕ) (hK : 2*(R+Cf*h) ≤ (2:ℝ)^K*(r/h)) :
    let X := fun t => (φ t a z).1-(φ t a w).1
    let V := fun t => (φ t a z).2-(φ t a w).2
    let U := (Finset.range (K+1)).image (fun j => (2:ℝ)^j*(r/h))
    volume {t ∈ Ioc a b | ‖X t‖ ≤ r} ≤ ∑ u∈U,
      if ∃ t∈Icc a (a+h), ‖X t‖ ≤ r ∧ ‖V t‖ ≤ u then ENNReal.ofReal (16*r/u) else 0 := by
  let X := fun t => (φ t a z).1-(φ t a w).1
  let V := fun t => (φ t a z).2-(φ t a w).2
  let E := fun t => ChaosF.E f t (φ t a z).1-ChaosF.E f t (φ t a w).1
  let U := (Finset.range (K+1)).image (fun j => (2:ℝ)^j*(r/h))
  have hX (t) (ht : t∈Icc a (a+h)) : HasDerivAt X (V t) t := by
    exact ((ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt t
      (hφ.deriv a ha t (hW ht) z)).sub ((ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt t
      (hφ.deriv a ha t (hW ht) w))
  have hV (t) (ht : t∈Icc a (a+h)) : HasDerivAt V (E t) t := by
    exact ((ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt t
      (hφ.deriv a ha t (hW ht) z)).sub ((ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt t
      (hφ.deriv a ha t (hW ht) w))
  have hE (t) (ht : t∈Icc a (a+h)) : ‖E t‖ ≤ Cf*‖X t‖ :=
    dns_repulsive_field_lipschitz hf (hW ht) _ _
  have hvel (z' : Phase) (hz' : ‖z'.2‖ ≤ R) (t : ℝ) (ht : t∈Icc a (a+h)) :
      ‖(φ t a z').2‖ ≤ R+Cf*h := by
    have htri := norm_add_le ((φ t a z').2-z'.2) z'.2
    rw [sub_add_cancel] at htri
    exact htri.trans ((add_le_add (signed_reference_speed hf hφ ha hW z' t ht) hz').trans_eq (add_comm _ _))
  have hbound (t) (ht : t∈Icc a (a+h)) : ‖V t‖ ≤ 2*(R+Cf*h) := by
    exact (norm_sub_le _ _).trans ((add_le_add (hvel z hz t ht) (hvel w hw t ht)).trans_eq (by ring))
  have hU (u) (hu : u∈U) : 0 < u := by
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hu
    positivity
  change volume {t∈Ioc a b | ‖X t‖ ≤ r} ≤ _
  refine (measure_mono (show {t∈Ioc a b | ‖X t‖ ≤ r} ⊆ {t∈Icc a (a+h) | ‖X t‖ ≤ r}
    from fun t ht => ⟨Ioc_subset_Icc_self (Ioc_subset_Ioc le_rfl hlen ht.1),ht.2⟩)).trans ?_
  exact signed_class_occupation X V E a (a+h) h r Cf (by linarith) hh hr
    hf.C_pos.le hsmall hX hV hE U hU
    (fun t ht _ => by
      obtain ⟨u,hu,_,huw,hv,hours⟩ := signed_speed_classes K r h ‖V t‖ hr hh ((hbound t ht).trans hK)
      exact ⟨u,hu,huw,hv,hours⟩)

end ChaosF.S7
