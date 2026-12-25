module

public import ChaosF.Section7.Proofs.SignedIncrOccupationCap
public import ChaosF.Section7.Proofs.SignedIncrTemporalGeometry
public import ChaosF.Section7.Proofs.SignedIncrScoreSupport
public import ChaosF.Section7.Proofs.SignedIncrSplit

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 ChaosF.Proofs

/-- Microscopic work cap for every convex interpolation of the two
shifted arguments. Only the velocity and displacement sizes of the
actual suffix shifts are needed. -/
theorem signed_incr_shifted_work_cap {F : Pred} {N : ℕ} (L : Restart N) (χ : ℝ → ℝ)
    (Zh Z : Config N) (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ)
    (h : F.Setup L.I.a P Bs T pad Cf cf N) (hP : F.P.Ok) {Λ : ℝ} (hL : L.Ok F Λ)
    (i j : Fin N) (hε : 0<F.E.ε N) (heρ : F.E.ε N ≤ scRho N) (hρ : scRho N ≤ scRf N)
    (hs : 2*Cf*scTau N+2*(scRf N/scTau N) ≤ scBf N/2) (hspace : 4*scRf N ≤ scBf N)
    (α β : ℝ) (hα : |α| ≤ 1) (hβ : |β| ≤ 1)
    (hpos : ∀ t ∈ Icc L.I.b L.T',
      let U := Uhat F L χ Zh Z
      ‖shiftQ F L U Z i j t‖+‖shiftQ F L U Z j i t‖ ≤ scRf N)
    (hvel : ∀ t ∈ Icc L.I.b L.T',
      let U := Uhat F L χ Zh Z
      ‖signedIncrShiftVel (F:=F) L U Z i j t‖+‖signedIncrShiftVel (F:=F) L U Z j i t‖ ≤ scBf N/4) :
    let s := L.I.a
    let U := Uhat F L χ Zh Z
    let Y := fun t => (F.dz s Z i j t).1+
      (α • shiftQ F L U Z i j t+β • shiftQ F L U Z j i t)
    |F.workAt s Z Y (Icc L.I.b L.T') i j| ≤ 64*Cf*(2+max 0 (Bs 0))*sStar2 F.E N := by
  let s := L.I.a
  let J := Icc L.I.b L.T'
  let U := Uhat F L χ Zh Z
  let Y₀ := fun t => (F.dz s Z i j t).1
  let Y := fun t => Y₀ t+(α • shiftQ F L U Z i j t+β • shiftQ F L U Z j i t)
  let W := F.coef s Z i j
  let D := fineK F.E F.Kt N
  let w := ‖(F.rel s Z i j F.α).2‖
  have hN : (0:ℝ)<N := by exact_mod_cast (show 0<N by have := h.two; omega)
  have hb : 0<scBf N := Real.rpow_pos_of_pos hN _
  have hR : 0<scRf N := Real.rpow_pos_of_pos hN _
  have hτ : 0<scTau N := Real.rpow_pos_of_pos hN _
  have hJ : J⊆Icc s F.θ := Icc_subset_Icc hL.order hL.stop
  have hv₀ : 2*Cf*scTau N ≤ scBf N := by nlinarith [show 0 ≤ scRf N/scTau N by positivity]
  change |F.workAt s Z Y J i j| ≤ _
  by_cases hw : scBf N<w
  swap
  · have hω := hP.ω.2.2.1 _ (div_le_one_of_le₀ (le_of_not_gt hw) hb.le)
    have hz (t : ℝ) : W t=0 := by
      change F.P.ω (w/scBf N) • _ = _
      simp only [hω,zero_smul]
    have hzero : F.workAt s Z Y J i j=0 := by
      change charge N*(∫ t in J,inner ℝ (D (Y t)) (W t))=0
      simp only [hz,inner_zero_right,integral_zero,mul_zero]
    rw [hzero,abs_zero]
    have hc := h.env.data.C_pos.le
    have hs₂ : 0 ≤ sStar2 F.E N := by exact div_nonneg (by unfold charge; positivity) hε.le
    exact mul_nonneg (by positivity : 0 ≤ 64*Cf*(2+max 0 (Bs 0))) hs₂
  have hw₀ : 0<w := hb.trans hw
  obtain ⟨e,he,hd,hc,_⟩ := cap_fast_projection s Z P Bs T pad Cf cf h hP i j hs
    (by linarith) hρ hw
  obtain ⟨Q₁,Q₂,V₁,V₂,hV₁,hV₂,hT⟩ := signed_incr_time_geometry L χ Zh Z P Bs T pad Cf cf h hL i j
  let g := fun t => Y₀ t+(α • Q₁ t+β • Q₂ t)
  let v := fun t => inner ℝ e ((F.dz s Z i j t).2+(α • V₁ t+β • V₂ t))
  have hg (t : ℝ) (ht : t∈J) : g t=Y t := by
    dsimp only [g,Y]
    rw [(hT t ht).1,(hT t ht).2.1]
  have hd' (t : ℝ) (ht : t∈J) : HasDerivAt (fun u => inner ℝ e (g u)) (v t) t := by
    have hq := ((hT t ht).2.2.1.const_smul α).add ((hT t ht).2.2.2.1.const_smul β)
    have hh := (hd t (hJ ht)).1.add ((innerSL ℝ e).hasFDerivAt.comp_hasDerivAt t hq)
    convert hh using 1
    · funext u
      change inner ℝ e (Y₀ u+(α • Q₁ u+β • Q₂ u)) =
        inner ℝ e (Y₀ u)+inner ℝ e (α • Q₁ u+β • Q₂ u)
      rw [inner_add_right]
    · change inner ℝ e ((F.dz s Z i j t).2+(α • V₁ t+β • V₂ t)) =
        inner ℝ e (F.dz s Z i j t).2+inner ℝ e (α • V₁ t+β • V₂ t)
      rw [inner_add_right]
  have hv (t : ℝ) (ht : t∈J) : w/2/2 ≤ v t := by
    obtain ⟨_,_,_,_,he₁,he₂⟩ := hT t ht
    have hh₁ := abs_real_inner_le_norm e (α • V₁ t)
    have hh₂ := abs_real_inner_le_norm e (β • V₂ t)
    rw [he,one_mul,norm_smul,Real.norm_eq_abs] at hh₁ hh₂
    have hb₁ := (abs_le.mp (hh₁.trans (mul_le_of_le_one_left (norm_nonneg _) hα))).1
    have hb₂ := (abs_le.mp (hh₂.trans (mul_le_of_le_one_left (norm_nonneg _) hβ))).1
    have hh := hvel t ht
    dsimp only at hh
    rw [←he₁,←he₂] at hh
    unfold v
    simp only [inner_add_right]
    linarith [(hd t (hJ ht)).2]
  have hvc : ContinuousOn v J := by
    unfold v
    simp only [inner_add_right]
    exact (hc.mono hJ).add (((innerSL ℝ e).continuous.comp (hV₁.const_smul α)).continuousOn.add
      ((innerSL ℝ e).continuous.comp (hV₂.const_smul β)).continuousOn)
  have hwg (t : ℝ) (ht : t∈J) (hnear : ‖g t‖<scRho N) : ‖W t‖ ≤ (4*Cf)*(w/2) := by
    let q := α • shiftQ F L U Z i j t+β • shiftQ F L U Z j i t
    have hqu : ‖q‖ ≤ scRf N := by
      refine (norm_add_le _ _).trans ?_
      simp only [norm_smul,Real.norm_eq_abs]
      exact (add_le_add (mul_le_of_le_one_left (norm_nonneg _) hα)
        (mul_le_of_le_one_left (norm_nonneg _) hβ)).trans (hpos t ht)
    have hnear' : ‖Y t‖ ≤ scRho N := by rw [←hg t ht]; exact hnear.le
    have hh := signed_incr_score_support s Z P Bs T pad Cf cf h hP i j t (hJ ht)
      q hqu hρ hspace hv₀ hnear'
    exact hh.trans_eq (by ring)
  have htime (t : ℝ) (ht : t∈J) : t∈Icc 0 F.E.T :=
    ⟨h.ok.start.trans (h.mem.1.trans (hJ ht).1),(hJ ht).2.trans h.ok.stop⟩
  have hsc : ContinuousOn W J := by
    apply ((predCoefExt_continuous F (s:=s) h.env hP i j).comp
      ((continuous_const (y:=Z)).prodMk continuous_id)).continuousOn.congr
    intro t ht
    exact (predCoefExt_eq F ⟨h.ok.start,h.ok.order.trans h.ok.stop⟩
      ⟨h.ok.start.trans h.mem.1,h.mem.2.trans h.ok.stop⟩ (htime t ht) Z i j).symm
  have hy₀ : ContinuousOn Y₀ J := by
    refine fun t ht => ?_
    have hti : t∈paddedWindow F.E.T pad := by
      have hh := htime t ht
      exact ⟨by linarith [hh.1,h.env.data.pad_pos],by linarith [hh.2,h.env.data.pad_pos]⟩
    exact (((cap_pred_deriv s Z P Bs T pad Cf cf h i j t (hJ ht)).sub
      (cap_pred_deriv s Z P Bs T pad Cf cf h j i t (hJ ht))).continuousAt).continuousWithinAt
  have hQc (Q V : ℝ → Pos) (hh : ∀ t∈J, HasDerivAt Q (V t) t) : ContinuousOn Q J :=
    fun t ht => (hh t ht).continuousAt.continuousWithinAt
  have hgC : ContinuousOn g J := hy₀.add
    (((hQc Q₁ V₁ fun t ht => (hT t ht).2.2.1).const_smul α).add
    ((hQc Q₂ V₂ fun t ht => (hT t ht).2.2.2.1).const_smul β))
  have hDc : Continuous D := (pi_core_continuous h.env.cut hε).sub h.ok.smoothed.smooth.continuous
  have hi : IntegrableOn (fun t => inner ℝ (D (g t)) (W t)) J :=
    ((hDc.comp_continuousOn hgC).inner hsc).integrableOn_Icc
  have hbnd := signed_incr_projection_cap h.env.cut h.ok.smoothed hε heρ L.I.b L.T'
    (w/2) (4*Cf) hL.suffix (half_pos hw₀) (by have := h.env.data.C_pos; positivity)
    g W e he v hd' hvc hv hwg hi
  have hsame : (∫ t in J, inner ℝ (D (g t)) (W t)) =
      ∫ t in J, inner ℝ (D (Y t)) (W t) :=
    setIntegral_congr_fun measurableSet_Icc (fun t ht => by rw [hg t ht])
  rw [hsame] at hbnd
  unfold Pred.workAt
  exact hbnd.trans_eq (by ring)

end ChaosF.S7
