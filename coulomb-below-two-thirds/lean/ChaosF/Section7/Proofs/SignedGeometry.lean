module

public import ChaosF.Section7.Proofs.PredRegular
public import ChaosF.Section7.Proofs.TwoVisitFlow
public import ChaosF.Setting.Sanity
public import ChaosF.Section7.SignedDefs

@[expose] public section

namespace ChaosF.S7

open MeasureTheory Set S6

/-- The clipping alone keeps each corrected path within one fine radius of
its reference path. No selected-pair or row bound is needed for this fact. -/
theorem pred_clip_position {N : ℕ} (F : Pred) {s pad Cf cf : ℝ} {Bs : ℕ → ℝ}
    (hE : F.E.Good pad Cf cf) (hF : F.Ok N Bs) (hs : s ∈ Icc F.α F.θ)
    (hN : 1 ≤ N) (Z : Config N) (i j : Fin N) {t : ℝ} (ht : t ∈ Icc s F.θ) :
    ‖(F.pred s Z i j t).1 - (F.path s Z i t).1‖ ≤ scRf N := by
  have hx : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hx0 : (0:ℝ) < N := by linarith
  have hR : 0 < scRf N := by simp only [scRf,powScale]; positivity
  have hτ : 0 < scTau N := by simp only [scTau,powScale]; positivity
  have hs' : s ∈ Icc 0 F.E.T := ⟨hF.start.trans hs.1,hs.2.trans hF.stop⟩
  let u (v : ℝ) := ‖(F.corr s Z i j v).1‖+scTau N*‖(F.corr s Z i j v).2‖
  have hu : ContinuousOn u (Icc s F.θ) := by
    have hc : Continuous (predCorrExt F s Z i j) :=
      (predCorrExt_continuous (s := s) F hE hF i j).comp (continuous_const.prodMk continuous_id)
    have hh : Continuous (fun v : ℝ => ‖(predCorrExt F s Z i j v).1‖ +
        scTau N * ‖(predCorrExt F s Z i j v).2‖) :=
      hc.fst.norm.add ((continuous_const (y := scTau N)).mul hc.snd.norm)
    refine hh.continuousOn.congr ?_
    intro v hv
    have hv' : v ∈ Icc 0 F.E.T := ⟨hs'.1.trans hv.1,hv.2.trans hF.stop⟩
    simp [u,predCorrExt_eq F hs' hv' Z i j]
  have hsup : u t ≤ sSup (u '' Icc s F.θ) :=
    le_csSup (isCompact_Icc.image_of_continuousOn hu).bddAbove (mem_image_of_mem _ ht)
  have hγ : ‖(F.corr s Z i j t).1‖ ≤ scRf N*F.gam s Z i j := by
    have h₁ : ‖(F.corr s Z i j t).1‖ ≤ u t := le_add_of_nonneg_right (by positivity)
    unfold Pred.gam
    rw [←mul_assoc,mul_inv_cancel₀ hR.ne',one_mul]
    exact h₁.trans hsup
  have hγ₀ : 0 ≤ F.gam s Z i j := by
    by_contra! hh
    exact (not_lt_of_ge ((norm_nonneg _).trans hγ)) (mul_neg_of_pos_of_neg hR hh)
  have hβ : 0 ≤ F.beta s Z i j := by
    unfold Pred.beta
    apply Finset.sum_nonneg
    intro k _
    apply mul_nonneg (by unfold charge; positivity)
    apply intervalIntegral.integral_nonneg hs.2
    intro v _
    positivity
  have hgz : (1:ℝ) ≤ gz 1 N := by
    unfold gz
    simpa using Real.rpow_le_rpow_of_exponent_le hx (show (0:ℝ) ≤ 1*(eta/50) by norm_num [eta])
  have hd : 0 < F.den s Z i j := zero_lt_one.trans_le (le_max_left _ _)
  have hγd : F.gam s Z i j ≤ F.den s Z i j := calc
    _ ≤ 1*(F.beta s Z i j+F.gam s Z i j) := by linarith
    _ ≤ gz 1 N*(F.beta s Z i j+F.gam s Z i j) :=
      mul_le_mul_of_nonneg_right hgz (add_nonneg hβ hγ₀)
    _ ≤ _ := le_max_right _ _
  have hproj :
      (F.pred s Z i j t).1 - (F.path s Z i t).1 = (F.den s Z i j)⁻¹ • (F.corr s Z i j t).1 := by
    simp only [Pred.pred,Prod.fst_add,Prod.smul_fst]
    abel
  rw [hproj,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hd),←div_eq_inv_mul,div_le_iff₀ hd]
  exact hγ.trans (mul_le_mul_of_nonneg_left hγd hR.le)

/-- Moving the input positions by one radius only changes the coarse
relative position by six radii, and its velocity by four radii per window. -/
theorem signed_shift_relative {N : ℕ} (F : Pred) {s pad Cf cf : ℝ} {Bs : ℕ → ℝ}
    (hE : F.E.Good pad Cf cf) (hF : F.Ok N Bs) (hs : s ∈ Icc F.α F.θ)
    (hN : 0 < N) (hsmall : Cf*(scTau N)^2 ≤ 1/4)
    (Z : Config N) (ξ : Fin N → Pos) (hξ : ∀ l, ‖ξ l‖ ≤ 1)
    (i j : Fin N) {t : ℝ} (ht : t ∈ Icc F.α F.θ) :
    ‖(F.rel s (shift Z ξ) i j t).1 - (F.rel s Z i j t).1‖ ≤ 6*scRf N ∧
    ‖(F.rel s (shift Z ξ) i j t).2 - (F.rel s Z i j t).2‖ ≤ 4*(scRf N/scTau N) := by
  have hx : (0:ℝ) < N := by exact_mod_cast hN
  have hR : 0 < scRf N := by simp only [scRf,powScale]; positivity
  have hτ : 0 < scTau N := by simp only [scTau,powScale]; positivity
  have hwin : Icc F.α F.θ ⊆ paddedWindow F.E.T pad := by
    have hpad := hE.data.pad_pos
    intro v hv
    exact ⟨by linarith [hv.1,hF.start],by linarith [hv.2,hF.stop]⟩
  have H (k : Fin N) :
      ‖(F.path s (shift Z ξ) k t).1-(F.path s Z k t).1‖ ≤ 3*scRf N ∧
      ‖(F.path s (shift Z ξ) k t).2-(F.path s Z k t).2‖ ≤ 2*(scRf N/scTau N) := by
    have hs' := hwin hs
    have hpos : ‖(F.E.φ s s (shift Z ξ k)).1-(F.E.φ s s (Z k)).1‖ ≤ scRf N := by
      rw [hE.flow.self s hs',hE.flow.self s hs']
      change ‖((Z k).1-scRf N • ξ k)-(Z k).1‖ ≤ _
      rw [sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul,Real.norm_of_nonneg hR.le]
      exact (mul_le_mul_of_nonneg_left (hξ k) hR.le).trans_eq (mul_one _)
    have hvel : ‖(F.E.φ s s (shift Z ξ k)).2-(F.E.φ s s (Z k)).2‖ ≤ scRf N/scTau N := by
      rw [hE.flow.self s hs',hE.flow.self s hs']
      change ‖(Z k).2-(Z k).2‖ ≤ _
      rw [sub_self,norm_zero]
      positivity
    have hprod : scTau N*(scRf N/scTau N) = scRf N := by field_simp
    have ⟨hv,hx'⟩ := visit_flow_relative hE.data.toRepulsive hE.flow hs' hwin hs
      hF.length hτ.le (div_pos hR hτ) hprod.ge hsmall (shift Z ξ k) (Z k) hpos hvel t ht
    refine ⟨?_,hv⟩
    have ht' : |t-s| ≤ scTau N := by
      apply abs_le.mpr
      constructor <;> linarith [ht.1,ht.2,hs.1,hs.2,hF.length]
    let x := (F.path s (shift Z ξ) k t).1 - (F.path s Z k t).1
    let x₀ := (F.E.φ s s (shift Z ξ k)).1 - (F.E.φ s s (Z k)).1
    calc
      ‖x‖ = ‖(x-x₀)+x₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖x-x₀‖+‖x₀‖ := norm_add_le _ _
      _ ≤ (2*(scRf N/scTau N))*scTau N + scRf N :=
        add_le_add (hx'.trans (mul_le_mul_of_nonneg_left ht' (by positivity))) hpos
      _ = _ := by linear_combination 2*hprod
  constructor
  · have he :
        (F.rel s (shift Z ξ) i j t).1-(F.rel s Z i j t).1 =
          ((F.path s (shift Z ξ) i t).1-(F.path s Z i t).1) -
            ((F.path s (shift Z ξ) j t).1-(F.path s Z j t).1) := by
      simp only [Pred.rel,Prod.fst_sub]
      abel
    rw [he]
    exact (norm_sub_le _ _).trans ((add_le_add (H i).1 (H j).1).trans_eq (by ring))
  · have he :
        (F.rel s (shift Z ξ) i j t).2-(F.rel s Z i j t).2 =
          ((F.path s (shift Z ξ) i t).2-(F.path s Z i t).2) -
            ((F.path s (shift Z ξ) j t).2-(F.path s Z j t).2) := by
      simp only [Pred.rel,Prod.snd_sub]
      abel
    rw [he]
    exact (norm_sub_le _ _).trans ((add_le_add (H i).2 (H j).2).trans_eq (by ring))

/-- Neither translated nor untranslated work can see a noncandidate pair.
The translation allowance is invoked only when the multiplier is positive. -/
theorem signed_noncandidate_zero {N : ℕ} (F : Pred) (L : Restart N)
    {pad Cf cf A Λ : ℝ} {Bs : ℕ → ℝ} (hE : F.E.Good pad Cf cf)
    (hF : F.Ok N Bs) (hP : F.P.Ok) (hL : L.Ok F Λ) (hA : 20 ≤ A)
    (hN : 1 ≤ N) (hsmall : Cf*scTau N^2 ≤ 1/4)
    (hslow : 4*(scRf N/scTau N) ≤ scBf N/2)
    (hρ : scRho N ≤ scRf N) (hε : F.E.ε N ≤ scRho N)
    (χ : ℝ → ℝ) (Z : Config N) (ξ : Fin N → Pos) (hξ : ∀ l, ‖ξ l‖ ≤ 1)
    (i j : Fin N) (hij : i ≠ j) (hCan : ¬SufVisit F L A Z i j)
    (hQ : 0 < F.mult L.I.a (shift Z ξ) i j → ∀ t ∈ Icc L.I.b L.T',
      ‖Qhat F L χ Z (shift Z ξ) i j t‖ ≤ scRf N) :
    incr F L χ Z (shift Z ξ) i j = 0 := by
  let s := L.I.a
  let Y := shift Z ξ
  let J := Icc L.I.b L.T'
  have hx : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hR : 0 < scRf N := by simp only [scRf,powScale]; positivity
  have hb : 0 < scBf N := by simp only [scBf,powScale]; positivity
  have he : 0 < F.E.ε N := by simp only [Env.ε,coreRadius]; positivity
  have hs : s ∈ Icc F.α F.θ := ⟨hL.start,hL.order.trans (hL.suffix.trans hL.stop)⟩
  have hm₀ : 0 ≤ F.mult s Y i j := by
    unfold Pred.mult
    exact Finset.prod_nonneg fun k _ => mul_nonneg (hP.χ.range _).1 (hP.χ.range _).1
  rcases eq_or_lt_of_le hm₀ with hm|hm
  · simp [incr,s,Y,hm.symm]
  by_cases hvel : scBf N/2 ≤ ‖(F.rel s Z i j F.α).2‖
  · have hdist (t : ℝ) (ht : t ∈ J) : A*scRf N < ‖(F.rel s Z i j t).1‖ := by
      by_contra! h
      exact hCan ⟨hij,hvel,t,ht,h⟩
    have hpdist (t : ℝ) (ht : t ∈ J) : scRho N+scRf N ≤ ‖ypos F L false Y i j t‖ := by
      have ht' : t ∈ Icc s F.θ := ⟨hL.order.trans ht.1,ht.2.trans hL.stop⟩
      have hty : t ∈ Icc F.α F.θ := ⟨hL.start.trans ht'.1,ht'.2⟩
      have hshift := (signed_shift_relative F hE hF hs (show 0 < N by omega) hsmall
        Z ξ hξ i j hty).1
      have hi := pred_clip_position F hE hF hs hN Y i j ht'
      have hj := pred_clip_position F hE hF hs hN Y j i ht'
      have hdiff : ‖ypos F L false Y i j t - (F.rel s Y i j t).1‖ ≤ 2*scRf N := by
        have hrel : ypos F L false Y i j t - (F.rel s Y i j t).1 =
            ((F.pred s Y i j t).1-(F.path s Y i t).1) -
              ((F.pred s Y j i t).1-(F.path s Y j t).1) := by
          simp only [ypos,Step.from',Pred.dz,Pred.rel,Prod.fst_sub,s]
          abel <;> ac_rfl
        rw [hrel]
        exact (norm_sub_le _ _).trans ((add_le_add hi hj).trans_eq (by ring))
      have hnear : ‖(F.rel s Z i j t).1 - ypos F L false Y i j t‖ ≤ 8*scRf N := by
        calc
          _ = ‖-((F.rel s Y i j t).1-(F.rel s Z i j t).1) -
                (ypos F L false Y i j t-(F.rel s Y i j t).1)‖ := by congr 1; abel
          _ ≤ _ := (norm_sub_le _ _).trans (by rw [norm_neg]; linarith)
      have htriangle : ‖(F.rel s Z i j t).1‖ ≤
          ‖(F.rel s Z i j t).1 - ypos F L false Y i j t‖ + ‖ypos F L false Y i j t‖ := by
        calc
          ‖(F.rel s Z i j t).1‖ =
              ‖((F.rel s Z i j t).1 - ypos F L false Y i j t) + ypos F L false Y i j t‖ := by
            rw [sub_add_cancel]
          _ ≤ _ := norm_add_le _ _
      have hAr := mul_le_mul_of_nonneg_right hA hR.le
      linarith [hdist t ht]
    have hkernel (w : Pos) (hw : scRho N ≤ ‖w‖) : fineK F.E F.Kt N w = 0 := by
      unfold fineK Env.K
      rw [coreForce_eq_kernel hE.cut he (hε.trans hw),hF.smoothed.outside _ hw,sub_self]
    have horig (t : ℝ) (ht : t ∈ J) : fineK F.E F.Kt N (ypos F L false Y i j t) = 0 :=
      hkernel _ (by linarith [hpdist t ht])
    have htrans (t : ℝ) (ht : t ∈ J) :
        fineK F.E F.Kt N (ypos F L false Y i j t+Qhat F L χ Z Y i j t) = 0 := by
      apply hkernel
      have hq := hQ hm t ht
      have hh := norm_sub_le (ypos F L false Y i j t+Qhat F L χ Z Y i j t) (Qhat F L χ Z Y i j t)
      rw [add_sub_cancel_right] at hh
      linarith [hpdist t ht]
    have hw₀ : F.workAt s Y (ypos F L false Y i j) J i j = 0 := by
      unfold Pred.workAt
      rw [setIntegral_congr_fun measurableSet_Icc (g := fun _ => 0) (by
        intro t ht
        dsimp only
        simp [horig t ht]),integral_zero,mul_zero]
    have hw₁ : F.workAt s Y (fun t => ypos F L false Y i j t+Qhat F L χ Z Y i j t) J i j = 0 := by
      unfold Pred.workAt
      rw [setIntegral_congr_fun measurableSet_Icc (g := fun _ => 0) (by
        intro t ht
        dsimp only
        simp [htrans t ht]),integral_zero,mul_zero]
    change F.mult s Y i j * F.mark s Y L.Em i j *
      (F.workAt s Y _ J i j - F.workAt s Y _ J i j) = 0
    rw [hw₀,hw₁,sub_self,mul_zero]
  · have hvsmall := (signed_shift_relative F hE hF hs (show 0 < N by omega) hsmall
      Z ξ hξ i j (left_mem_Icc.mpr hF.order)).2
    have hvtriangle : ‖(F.rel s Y i j F.α).2‖ ≤
        ‖(F.rel s Y i j F.α).2 - (F.rel s Z i j F.α).2‖ + ‖(F.rel s Z i j F.α).2‖ := by
      calc
        ‖(F.rel s Y i j F.α).2‖ =
            ‖((F.rel s Y i j F.α).2 - (F.rel s Z i j F.α).2) + (F.rel s Z i j F.α).2‖ := by
          rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
    have hω : F.P.ω (‖(F.rel s Y i j F.α).2‖/scBf N) = 0 := by
      apply hP.ω.2.2.1
      apply (div_le_iff₀ hb).2
      linarith
    have hcoef (t : ℝ) : F.coef s Y i j t = 0 := by rw [Pred.coef,hω,zero_smul]
    have hw₀ (x : ℝ → Pos) : F.workAt s Y x J i j = 0 := by
      simp only [Pred.workAt,hcoef,inner_zero_right,integral_zero,mul_zero]
    change F.mult s Y i j * F.mark s Y L.Em i j *
      (F.workAt s Y _ J i j - F.workAt s Y _ J i j) = 0
    rw [hw₀,hw₀,sub_self,mul_zero]

end ChaosF.S7
