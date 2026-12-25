module
public import ChaosF.Section7.Proofs.SignedIncrTemporalCap
public import ChaosF.Section7.Proofs.SignedIncrUniformFineTime
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 ChaosF.Proofs
open scoped ENNReal RealInnerProductSpace

/-- A displacement-linear cap for the actual fine work difference.
The score is only paid when one endpoint is in the fine-force support. -/
theorem signed_incr_linear_work_cap (Bs : ℕ → ℝ) (Cf : ℝ) (hCf : 0 ≤ Cf) :
    ∃ C : ℝ, 0<C ∧ ∀ {F : Pred} {N : ℕ} (L : Restart N) (χ : ℝ → ℝ)
    (Zh Z : Config N) (P : Prof) (T pad cf : ℝ),
    F.Setup L.I.a P Bs T pad Cf cf N → F.P.Ok → ∀ {Λ : ℝ}, L.Ok F Λ →
    ∀ (i j : Fin N), ∀ (hε : 0<F.E.ε N), F.E.ε N ≤ scRho N → scRho N ≤ scRf N →
    2*Cf*scTau N+2*(scRf N/scTau N) ≤ scBf N/2 → 4*scRf N ≤ scBf N →
    ∀ B : ℝ, 0 ≤ B → B ≤ scRf N →
    (∀ t ∈ Icc L.I.b L.T',‖Qhat F L χ Zh Z i j t‖ ≤ B) →
    (∀ t ∈ Icc L.I.b L.T',
      let U := Uhat F L χ Zh Z
      ‖signedIncrShiftVel (F:=F) L U Z i j t‖+‖signedIncrShiftVel (F:=F) L U Z j i t‖ ≤ scBf N/4) →
    let s := L.I.a
    let J := Icc L.I.b L.T'
    let Y := fun t => (F.dz s Z i j t).1
    |F.workAt s Z (fun t => Y t+Qhat F L χ Zh Z i j t) J i j-F.workAt s Z Y J i j| ≤ 
      C*(charge N/F.E.ε N^2)*B := by
  obtain ⟨C,hC,hcap⟩ := signed_incr_fine_time_cap_uniform Bs Cf hCf
  refine ⟨8*(1+Cf)*C,by positivity,?_⟩
  intro F N L χ Zh Z P T pad cf h hP Λ hL i j hε hερ hρR hs hspace B hB hBR hQb hVel
  dsimp only
  let s := L.I.a
  let J := Icc L.I.b L.T'
  let Y := fun t => (F.dz s Z i j t).1
  let W := F.coef s Z i j
  let D := fineK F.E F.Kt N
  let Q := Qhat F L χ Zh Z i j
  let w := ‖(F.rel s Z i j F.α).2‖
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hN : (0:ℝ)<N := by exact_mod_cast (show 0<N by have := h.two; omega)
  have hb : 0<scBf N := Real.rpow_pos_of_pos hN _
  have hR : 0<scRf N := Real.rpow_pos_of_pos hN _
  have hτ : 0<scTau N := Real.rpow_pos_of_pos hN _
  have hJ : J ⊆ Icc s F.θ := Icc_subset_Icc hL.order hL.stop
  change |F.workAt s Z (fun t => Y t+Q t) J i j-F.workAt s Z Y J i j| ≤ _
  by_cases hw : scBf N<w
  swap
  · have hω := hP.ω.2.2.1 _ (div_le_one_of_le₀ (le_of_not_gt hw) hb.le)
    have hz (t : ℝ) : W t=0 := by
      change F.P.ω (w/scBf N) • _ = 0
      rw [hω,zero_smul]
    have hwz (f : ℝ → Pos) : F.workAt s Z f J i j=0 := by
      change charge N*(∫ t in J,inner ℝ (D (f t)) (W t))=0
      simp only [hz,inner_zero_right,integral_zero,mul_zero]
    rw [hwz,hwz,sub_self,abs_zero]
    positivity
  obtain ⟨e,he,hd,_,_⟩ := cap_fast_projection s Z P Bs T pad Cf cf h hP i j hs
    (by linarith) hρR hw
  have hTG := signed_incr_time_geometry L χ Zh Z P Bs T pad Cf cf h hL i j
  rcases hTG with ⟨Q₁,Q₂,V₁,V₂,_,_,hT⟩
  let Q' := fun t => Q₁ t-Q₂ t
  have hQe (t : ℝ) (ht : t ∈ J) : Q' t=Q t := by
    unfold Q' Q Qhat
    rw [(hT t ht).1,(hT t ht).2.1]
    rfl
  have hQd (t : ℝ) (ht : t ∈ J) : HasDerivAt Q' (V₁ t-V₂ t) t :=
    (hT t ht).2.2.1.sub (hT t ht).2.2.2.1
  have hv₀ : 2*Cf*scTau N ≤ scBf N := by nlinarith [show 0 ≤ scRf N/scTau N by positivity]
  have hw₀ : 0<w/4 := by linarith [hb.trans hw]
  have hproj (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) :
      ∃ v : ℝ → ℝ,
      (∀ t ∈ J,HasDerivAt (fun z => inner ℝ e (Y z+u • Q' z)) (v t) t) ∧
      ∀ t ∈ J,w/4 ≤ v t := by
    let v := fun t => inner ℝ e ((F.dz s Z i j t).2+u • (V₁ t-V₂ t))
    refine ⟨v,?_,?_⟩
    · intro t ht
      have hh := (hd t (hJ ht)).1.add
        ((innerSL ℝ e).hasFDerivAt.comp_hasDerivAt t ((hQd t ht).const_smul u))
      convert hh using 1
      · funext z
        change inner ℝ e (Y z+u • Q' z)=inner ℝ e (Y z)+inner ℝ e (u • Q' z)
        rw [inner_add_right]
      · change inner ℝ e ((F.dz s Z i j t).2+u • (V₁ t-V₂ t))=
          inner ℝ e (F.dz s Z i j t).2+inner ℝ e (u • (V₁ t-V₂ t))
        rw [inner_add_right]
    · intro t ht
      have hh := hVel t ht
      dsimp only at hh
      rw [←(hT t ht).2.2.2.2.1,←(hT t ht).2.2.2.2.2] at hh
      have huV : ‖u • (V₁ t-V₂ t)‖ ≤ scBf N/4 := by
        rw [norm_smul,Real.norm_of_nonneg hu.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) hu.2).trans ((norm_sub_le _ _).trans hh)
      have hc := (abs_real_inner_le_norm e (u • (V₁ t-V₂ t))).trans (by simpa only [he,one_mul] using huV)
      unfold v
      rw [inner_add_right]
      linarith [(hd t (hJ ht)).2,(abs_le.mp hc).1]
  have hscore (t : ℝ) (ht : t ∈ J) (hn : D (Y t+Q' t)-D (Y t) ≠ 0) : ‖W t‖ ≤ (8*Cf)*(w/4) := by
    have hle : ‖Q' t‖ ≤ scRf N := by rw [hQe t ht]; exact (hQb t ht).trans hBR
    by_cases hz : ‖Y t‖ ≤ scRho N
    · have hh := signed_incr_score_support s Z P Bs T pad Cf cf h hP i j t (hJ ht)
        0 (by simpa using hR.le) hρR hspace hv₀ (by simpa only [add_zero] using hz)
      exact hh.trans_eq (by ring)
    · have hY : ‖Y t+Q' t‖ ≤ scRho N := by
        by_contra! hf
        apply hn
        unfold D
        rw [cap_fine_support h.env.cut h.ok.smoothed hε hερ hf.le,
          cap_fine_support h.env.cut h.ok.smoothed hε hερ (lt_of_not_ge hz).le,sub_self]
      have hh := signed_incr_score_support s Z P Bs T pad Cf cf h hP i j t (hJ ht)
        (Q' t) hle hρR hspace hv₀ hY
      exact hh.trans_eq (by ring)
  have htime (t : ℝ) (ht : t ∈ J) : t ∈ Icc 0 F.E.T :=
    ⟨h.ok.start.trans (h.mem.1.trans (hJ ht).1),(hJ ht).2.trans h.ok.stop⟩
  have hW : ContinuousOn W J := by
    apply ((predCoefExt_continuous F (s:=s) h.env hP i j).comp
      ((continuous_const (y:=Z)).prodMk continuous_id)).continuousOn.congr
    intro t ht
    exact (predCoefExt_eq F ⟨h.ok.start,h.ok.order.trans h.ok.stop⟩
      ⟨h.ok.start.trans h.mem.1,h.mem.2.trans h.ok.stop⟩ (htime t ht) Z i j).symm
  have hY : ContinuousOn Y J := by
    intro t ht
    exact (((cap_pred_deriv s Z P Bs T pad Cf cf h i j t (hJ ht)).sub
      (cap_pred_deriv s Z P Bs T pad Cf cf h j i t (hJ ht))).continuousAt).continuousWithinAt
  have hQc : ContinuousOn Q' J := fun t ht => (hQd t ht).continuousAt.continuousWithinAt
  have hD : Continuous D := (pi_core_continuous h.env.cut hε).sub h.ok.smoothed.smooth.continuous
  have hI₀ : IntegrableOn (fun t => inner ℝ (D (Y t)) (W t)) J volume :=
    ((hD.comp_continuousOn hY).inner hW).integrableOn_Icc
  have hI₁ : IntegrableOn (fun t => inner ℝ (D (Y t+Q' t)) (W t)) J volume :=
    ((hD.comp_continuousOn (hY.add hQc)).inner hW).integrableOn_Icc
  classical
  let y := J.indicator Y
  let q := J.indicator Q'
  have hym : Measurable y := by
    have hy : y=J.piecewise Y (fun _ => 0) := by
      funext t
      by_cases ht : t∈J <;> simp [y,ht]
    rw [hy]
    exact ContinuousOn.measurable_piecewise hY continuousOn_const measurableSet_Icc
  have hqm : Measurable q := by
    have hq : q=J.piecewise Q' (fun _ => 0) := by
      funext t
      by_cases ht : t∈J <;> simp [q,ht]
    rw [hq]
    exact ContinuousOn.measurable_piecewise hQc continuousOn_const measurableSet_Icc
  have hm :
      AEMeasurable (fun p : ℝ×ℝ => ENNReal.ofReal ‖fderiv ℝ D (Y p.1+p.2 • Q' p.1)‖)
        ((volume.restrict J).prod (volume.restrict (Icc (0:ℝ) 1))) := by
    have hsm : Measurable (fun p : ℝ×ℝ => p.2 • q p.1) :=
      (measurable_snd : Measurable (fun p : ℝ×ℝ => p.2)).smul (hqm.comp measurable_fst)
    have hh := ENNReal.measurable_ofReal.comp ((measurable_fderiv ℝ D).norm.comp
      ((hym.comp measurable_fst).add hsm))
    apply hh.aemeasurable.congr
    have hmem : ∀ᵐ p : ℝ×ℝ ∂(volume.restrict J).prod (volume.restrict (Icc (0:ℝ) 1)), p.1 ∈ J :=
      (Measure.ae_prod_iff_ae_ae (measurable_fst measurableSet_Icc)).2
        ((ae_restrict_mem measurableSet_Icc).mono (fun t ht => ae_of_all _ fun (_ : ℝ) => ht))
    filter_upwards [hmem] with p hp
    simp [y,q,indicator_of_mem hp]
  have hbound := hcap h.env.cut h.env.core hε hερ h.ok.smoothed L.I.b L.T' (w/4) B (8*Cf) hw₀ hB
    (by positivity) Y Q' W e he (fun t ht => by rw [hQe t ht]; exact hQb t ht) hproj
    (by
      have hi : (fun t => inner ℝ (D (Y t+Q' t)-D (Y t)) (W t)) =
          (fun t => inner ℝ (D (Y t+Q' t)) (W t))-(fun t => inner ℝ (D (Y t)) (W t)) := by
        funext t
        exact inner_sub_left _ _ _
      change IntegrableOn (fun t => inner ℝ (D (Y t+Q' t)-D (Y t)) (W t)) J volume
      rw [hi]
      exact hI₁.sub hI₀) hscore hm
  have hEq : (∫ t in J,inner ℝ (D (Y t+Q t)) (W t)) =
      ∫ t in J,inner ℝ (D (Y t+Q' t)) (W t) :=
    setIntegral_congr_fun measurableSet_Icc (fun t ht => by rw [hQe t ht])
  unfold Pred.workAt
  change |charge N*(∫ t in J,inner ℝ (D (Y t+Q t)) (W t))-
    charge N*(∫ t in J,inner ℝ (D (Y t)) (W t))| ≤ _
  rw [hEq,←mul_sub,←integral_sub hI₁ hI₀]
  simp_rw [←inner_sub_left]
  refine hbound.trans ?_
  have hcoef : C*(8*Cf) ≤ 8*(1+Cf)*C := by nlinarith
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef (by positivity)) hB

end ChaosF.S7
