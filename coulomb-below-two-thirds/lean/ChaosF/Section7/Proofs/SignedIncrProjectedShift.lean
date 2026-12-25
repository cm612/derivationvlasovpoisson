module

public import ChaosF.Section7.Proofs.SignedIncrShiftVelocity
public import ChaosF.Section7.Proofs.SignedIncrVelocityRow
public import ChaosF.Section6.Proofs.PairCapFast

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 ChaosF.Proofs
open scoped RealInnerProductSpace

theorem signed_shift_ext_deriv_eq {N : ℕ} (F : Pred) (L : Restart N) (χ : ℝ → ℝ)
    {pad Cf cf : ℝ} {Bs : ℕ → ℝ} (h : F.E.Good pad Cf cf) (hF : F.Ok N Bs)
    (Z Zh : Config N) (i j : Fin N) (t : ℝ)
    (ht : t ∈ Icc 0 F.E.T) (ha : L.I.a ∈ Icc 0 F.E.T) (hb : L.I.b ∈ Icc 0 F.E.T) :
    HasDerivAt (signedShiftExt F L Z (Jhat F L χ Zh) i j)
      (signedIncrShiftVel (F:=F) L (Uhat F L χ Zh Z) Z i j t) t := by
  have hh := signed_shift_ext_deriv F L h hF Z (Jhat F L χ Zh) i j t
  convert hh using 1
  unfold signedIncrShiftVel
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  apply intervalIntegral.integral_congr
  intro u hu
  have hu' : u ∈ Icc 0 F.E.T := ⟨(le_min hb.1 ht.1).trans hu.1,
    hu.2.trans (max_le hb.2 ht.2)⟩
  simp [signedShiftForceExt,signedUext,Uhat,pinc,predPathExt,Pred.path,Pred.rel,
    predFlowExt_eq F hb ha,predFlowExt_eq F hu' ha,predFlowExt_eq F hu' hb]

/-- The normalized relative projection remains monotone for every
linear combination of the two suffix shifts with coefficients in
the unit interval, provided their total velocity error is small. -/
theorem signed_incr_project_perturb {Y U V : ℝ → Pos} {a b w : ℝ}
    (y' u' v' : ℝ → Pos) (e : Pos) (he : ‖e‖=1)
    (α β : ℝ) (hα : |α|≤1) (hβ : |β|≤1)
    (hd : ∀ t∈Icc a b, HasDerivAt Y (y' t) t ∧
      HasDerivAt U (u' t) t ∧ HasDerivAt V (v' t) t)
    (hs : ∀ t∈Icc a b, w/2 ≤ inner ℝ e (y' t))
    (hE : ∀ t∈Icc a b, ‖u' t‖+‖v' t‖≤w/4) :
    ∀ t∈Icc a b,
      HasDerivAt (fun u => inner ℝ e (Y u+α • U u+β • V u))
        (inner ℝ e (y' t+α • u' t+β • v' t)) t ∧
      w/4 ≤ inner ℝ e (y' t+α • u' t+β • v' t) := by
  intro t ht
  obtain ⟨hY,hU,hV⟩ := hd t ht
  have hx := (hY.add (hU.const_smul α)).add (hV.const_smul β)
  refine ⟨(innerSL ℝ e).hasFDerivAt.comp_hasDerivAt t hx,?_⟩
  have h₁ := abs_real_inner_le_norm e (α • u' t)
  have h₂ := abs_real_inner_le_norm e (β • v' t)
  rw [he,one_mul,norm_smul,Real.norm_eq_abs] at h₁ h₂
  have h₁' := (abs_le.mp (h₁.trans
    (mul_le_of_le_one_left (norm_nonneg _) hα))).1
  have h₂' := (abs_le.mp (h₂.trans
    (mul_le_of_le_one_left (norm_nonneg _) hβ))).1
  rw [inner_add_right,inner_add_right]
  linarith [hs t ht,hE t ht]

end ChaosF.S7
