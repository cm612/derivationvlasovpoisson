module
public import ChaosF.Section7.Proofs.SignedIncrVisitTime
public import ChaosF.Section6.Proofs.PairCapFast

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 ChaosF.Proofs
open scoped ENNReal RealInnerProductSpace

/-- Relative coarse motion stays in a fixed spatial ball for at most
radius over launch speed. The time set is independent of the offsets. -/
theorem signed_incr_coarse_visit {F : Pred} {N : ℕ} (s : ℝ) (Zh : Config N)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N)
    (i j : Fin N) (a b r : ℝ) (ha : s ≤ a) (hb : b ≤ F.θ)
    (hw : 0<‖(F.rel s Zh i j F.α).2‖)
    (hslow : 2*Cf*scTau N ≤ ‖(F.rel s Zh i j F.α).2‖/2) :
    volume {t  ∈  Icc a b | ‖(F.rel s Zh i j t).1‖ ≤ r}  ≤ 
      ENNReal.ofReal (8*r/‖(F.rel s Zh i j F.α).2‖) := by
  let v := (F.rel s Zh i j F.α).2
  let w := ‖v‖
  let e := w⁻¹ • v
  let g := fun t => inner ℝ e (F.rel s Zh i j t).1
  let g' := fun t => inner ℝ e (F.rel s Zh i j t).2
  have he : ‖e‖=1 := by
    unfold e
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hw.le),inv_mul_cancel₀ hw.ne']
  have hev : inner ℝ e v=w := by
    unfold e
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq]
    change w⁻¹*w^2=w
    field_simp [hw.ne']
  have hwin (t : ℝ) (ht : t ∈ Icc F.α F.θ) : t ∈ RepulsiveChaos.paddedWindow F.E.T pad :=
    ⟨by linarith [ht.1,h.ok.start,h.env.data.pad_pos],by linarith [ht.2,h.ok.stop,h.env.data.pad_pos]⟩
  have hsW := hwin s h.mem
  have hd (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt g (g' t) t := by
    have htW := hwin t ⟨h.mem.1.trans (ha.trans ht.1),ht.2.trans hb⟩
    have hi := (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt t
      (h.env.flow.deriv s hsW t htW (Zh i))
    have hj := (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt t
      (h.env.flow.deriv s hsW t htW (Zh j))
    exact (innerSL ℝ e).hasFDerivAt.comp_hasDerivAt t (hi.sub hj)
  have hder (t : ℝ) (ht : t ∈ Icc a b) : w/2 ≤ g' t := by
    have h₁ := cap_rel_vel_bound s Zh P Bs T pad Cf cf h i j t
      ⟨h.mem.1.trans (ha.trans ht.1),ht.2.trans hb⟩
    have hh := abs_real_inner_le_norm e ((F.rel s Zh i j t).2-v)
    rw [he,one_mul,inner_sub_right,hev] at hh
    exact (by
      change w/2 ≤ inner ℝ e (F.rel s Zh i j t).2
      linarith [(abs_le.mp (hh.trans (h₁.trans hslow))).1])
  have hsubset : {t  ∈  Icc a b | ‖(F.rel s Zh i j t).1‖ ≤ r} ⊆
      {t  ∈  Icc a b | |g t| ≤ r} := by
    intro t ht
    refine ⟨ht.1,?_⟩
    exact ((abs_real_inner_le_norm e (F.rel s Zh i j t).1).trans_eq
      (by rw [he,one_mul])).trans ht.2
  have hh := signed_incr_visit_time g g' a b r (w/2) (by positivity) hd hder
  refine (measure_mono hsubset).trans (hh.trans_eq ?_)
  congr 1
  change 4*r/(w/2)=8*r/w
  ring

end ChaosF.S7
