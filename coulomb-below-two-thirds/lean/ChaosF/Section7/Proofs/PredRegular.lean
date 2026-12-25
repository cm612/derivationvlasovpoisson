module

public import ChaosF.Section7.Proofs.VelBridge
public import ChaosF.Section6.PredDefs
public import ChaosF.Level1.Proofs.MarkerProperties
public import RepulsiveChaos.Infra.Flow.Reference
public import RepulsiveChaos.Likelihood.TransportProof
public import RepulsiveChaos.Likelihood.PrimitiveProof
public import ChaosF.Section7.Proofs.WeightedPrimitive
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import ChaosF.Gen.EnvVel
public import ChaosF.Gen.DensBasic

@[expose] public section

namespace ChaosF.S7

open S6 MeasureTheory Set

/-- Clamp both time arguments only when constructing a global continuous
extension of the reference flow; values in the physical interval are unchanged. -/
noncomputable def predFlowExt (F : Pred) (t s : ℝ) (z : Phase) : Phase :=
  F.E.φ (RepulsiveChaos.tpClamp F.E.T t) (RepulsiveChaos.tpClamp F.E.T s) z

theorem predFlowExt_continuous (F : Pred) {pad Cf cf : ℝ} (h : F.E.Good pad Cf cf) :
    Continuous (fun p : ℝ × ℝ × Phase => predFlowExt F p.1 p.2.1 p.2.2) := by
  have hwin (t : ℝ) : RepulsiveChaos.tpClamp F.E.T t ∈ paddedWindow F.E.T pad := by
    have ht := RepulsiveChaos.tpClamp_mem h.data.T_pos.le t
    exact ⟨by linarith [ht.1,h.data.pad_pos],by linarith [ht.2,h.data.pad_pos]⟩
  let cl (p : ℝ × ℝ × Phase) : ℝ × ℝ × Phase :=
    (RepulsiveChaos.tpClamp F.E.T p.1,RepulsiveChaos.tpClamp F.E.T p.2.1,p.2.2)
  have hc : Continuous cl := by
    exact ((RepulsiveChaos.tpClamp_continuous _).comp continuous_fst).prodMk
      (((RepulsiveChaos.tpClamp_continuous _).comp (continuous_fst.comp continuous_snd)).prodMk
        (continuous_snd.comp continuous_snd))
  exact h.flow.joint_continuous.comp_continuous hc (fun p => ⟨hwin _,hwin _,mem_univ _⟩)

theorem predFlowExt_eq (F : Pred) {t s : ℝ} (ht : t ∈ Icc 0 F.E.T) (hs : s ∈ Icc 0 F.E.T)
    (z : Phase) : predFlowExt F t s z = F.E.φ t s z := by
  rw [predFlowExt,RepulsiveChaos.tpClamp_of_mem ht,RepulsiveChaos.tpClamp_of_mem hs]

noncomputable def predPathExt (F : Pred) {N : ℕ} (s : ℝ) (Z : Config N) (i : Fin N) (t : ℝ) :=
  predFlowExt F t s (Z i)

theorem predPathExt_continuous (F : Pred) {N : ℕ} {s pad Cf cf : ℝ}
    (h : F.E.Good pad Cf cf) (i : Fin N) :
    Continuous (fun p : Config N × ℝ => predPathExt F s p.1 i p.2) :=
  (predFlowExt_continuous F h).comp
    (continuous_snd.prodMk (continuous_const.prodMk ((continuous_apply i).comp continuous_fst)))

noncomputable def predAccExt (F : Pred) {N : ℕ} (s : ℝ) (Z : Config N)
    (i j : Fin N) (u : ℝ) : Pos :=
  charge N • ∑ k ∈ (Finset.univ.erase i).erase j,
    F.KR ((predPathExt F s Z i u - predPathExt F s Z k u).1) -
    ChaosF.E F.E.f (RepulsiveChaos.tpClamp F.E.T u) (predPathExt F s Z i u).1

theorem predAccExt_continuous (F : Pred) {N : ℕ} {s pad Cf cf : ℝ} {Bs : ℕ → ℝ}
    (h : F.E.Good pad Cf cf) (hF : F.Ok N Bs) (i j : Fin N) :
    Continuous (fun p : Config N × ℝ => predAccExt F s p.1 i j p.2) := by
  have hwin (t : ℝ) : RepulsiveChaos.tpClamp F.E.T t ∈ paddedWindow F.E.T pad := by
    have ht := RepulsiveChaos.tpClamp_mem h.data.T_pos.le t
    exact ⟨by linarith [ht.1,h.data.pad_pos],by linarith [ht.2,h.data.pad_pos]⟩
  have hfield := ChaosF.dns_reference_clamped_field h.data.toBaseData
    (RepulsiveChaos.tpClamp F.E.T) (RepulsiveChaos.tpClamp_continuous _) hwin
  have hrel (k : Fin N) : Continuous
      (fun p : Config N × ℝ => (predPathExt F s p.1 i p.2-predPathExt F s p.1 k p.2).1) :=
    ((predPathExt_continuous F h i).sub (predPathExt_continuous F h k)).fst
  unfold predAccExt
  exact ((continuous_const (y := charge N)).smul (continuous_finsetSum _ fun k _ =>
    hF.trunc.smooth.continuous.comp (hrel k))).sub
      (hfield.comp (continuous_snd.prodMk (predPathExt_continuous F h i).fst))

noncomputable def predCorrExt (F : Pred) {N : ℕ} (s : ℝ) (Z : Config N)
    (i j : Fin N) (t : ℝ) : Phase :=
  (∫ u in s..t, (t-u) • predAccExt F s Z i j u, ∫ u in s..t, predAccExt F s Z i j u)

theorem predCorrExt_continuous (F : Pred) {N : ℕ} {s pad Cf cf : ℝ} {Bs : ℕ → ℝ}
    (h : F.E.Good pad Cf cf) (hF : F.Ok N Bs) (i j : Fin N) :
    Continuous (fun p : Config N × ℝ => predCorrExt F s p.1 i j p.2) := by
  let D (Z : Config N) (u : ℝ) := predAccExt F s Z i j u
  have hD : Continuous D.uncurry := predAccExt_continuous F h hF i j
  have hV : Continuous (fun p : Config N × ℝ => ∫ u in s..p.2, D p.1 u) :=
    intervalIntegral.continuous_parametric_primitive_of_continuous (μ := volume) (a₀ := s) hD
  exact (continuous_weighted_primitive hD s).prodMk hV


theorem predCorrExt_eq (F : Pred) {N : ℕ} {s t : ℝ}
    (hs : s ∈ Icc 0 F.E.T) (ht : t ∈ Icc 0 F.E.T) (Z : Config N) (i j : Fin N) :
    predCorrExt F s Z i j t = F.corr s Z i j t := by
  have hh (u : ℝ) (hu : u ∈ uIcc s t) : predAccExt F s Z i j u = F.acc s Z i j u := by
    have hu' : u ∈ Icc 0 F.E.T :=
      ⟨(le_min hs.1 ht.1).trans hu.1, hu.2.trans (max_le hs.2 ht.2)⟩
    simp only [predAccExt,predPathExt,predFlowExt_eq F hu' hs,Pred.acc,Pred.rel,Pred.path,
      RepulsiveChaos.tpClamp_of_mem hu']
  unfold predCorrExt Pred.corr
  congr 1
  · exact intervalIntegral.integral_congr fun u hu => by rw [hh u hu]
  · exact intervalIntegral.integral_congr hh

private theorem pred_ok_window {F : Pred} {N : ℕ} {Bs : ℕ → ℝ} (h : F.Ok N Bs) :
    Icc F.α F.θ ⊆ Icc 0 F.E.T := Icc_subset_Icc h.start h.stop

theorem predGam_measurable (F : Pred) {N : ℕ} {s pad Cf cf : ℝ} {Bs : ℕ → ℝ}
    (h : F.E.Good pad Cf cf) (hF : F.Ok N Bs) (hs : s ∈ Icc F.α F.θ) (i j : Fin N) :
    Measurable (fun Z : Config N => F.gam s Z i j) := by
  let D := Icc s F.θ
  have : CompactSpace D := isCompact_iff_compactSpace.mp isCompact_Icc
  let g (t : D) (Z : Config N) := ‖(predCorrExt F s Z i j t).1‖ +
    scTau N * ‖(predCorrExt F s Z i j t).2‖
  have hg (t : D) : Continuous (g t) := by
    have hc := (predCorrExt_continuous (s := s) F h hF i j).comp
      (continuous_id.prodMk (continuous_const (y := (t:ℝ))))
    exact hc.fst.norm.add (continuous_const.mul hc.snd.norm)
  have hb (Z : Config N) : BddAbove (range fun t => g t Z) := by
    have hc := (predCorrExt_continuous (s := s) F h hF i j).comp
      ((continuous_const (y := Z)).prodMk (continuous_subtypeVal : Continuous (Subtype.val : D → ℝ)))
    exact (isCompact_range (hc.fst.norm.add (continuous_const.mul hc.snd.norm))).bddAbove
  have he (Z : Config N) : F.gam s Z i j = (scRf N)⁻¹*(⨆ t : D, g t Z) := by
    unfold Pred.gam
    congr 1
    rw [← sSup_range]
    congr 1
    ext r
    constructor
    · rintro ⟨t,ht,rfl⟩
      have ht' := pred_ok_window hF (Icc_subset_Icc hs.1 le_rfl ht)
      exact ⟨⟨t,ht⟩,by simp [g,predCorrExt_eq F (pred_ok_window hF hs) ht' Z i j]⟩
    · rintro ⟨t,rfl⟩
      have ht' := pred_ok_window hF (Icc_subset_Icc hs.1 le_rfl t.2)
      exact ⟨t,t.2,by simp [g,predCorrExt_eq F (pred_ok_window hF hs) ht' Z i j]⟩
  rw [show (fun Z : Config N => F.gam s Z i j) =
      ((fun _ : Config N => (scRf N)⁻¹) * fun Z => ⨆ t, g t Z) from funext he]
  exact measurable_const.mul (Proofs.lsc_ciSup_real g hg hb).measurable

theorem predBeta_continuous (F : Pred) {N : ℕ} {s pad Cf cf : ℝ} {Bs : ℕ → ℝ}
    (h : F.E.Good pad Cf cf) (hF : F.Ok N Bs) (hs : s ∈ Icc F.α F.θ)
    (hN : 0 < N) (i j : Fin N) : Continuous (fun Z : Config N => F.beta s Z i j) := by
  have hx : (0:ℝ) < N := by exact_mod_cast hN
  have hR : 0 < scRf N := by simp only [scRf,powScale]; positivity
  have hI (k : Fin N) : Continuous (fun Z : Config N =>
      ∫ u in s..F.θ, ((scRf N+‖(F.rel s Z i k u).1‖)^3)⁻¹) := by
    let g (Z : Config N) (u : ℝ) :=
      ((scRf N+‖(predPathExt F s Z i u-predPathExt F s Z k u).1‖)^3)⁻¹
    have hc : Continuous g.uncurry := by
      have hh := (((predPathExt_continuous (s := s) F h i).sub
        (predPathExt_continuous (s := s) F h k)).fst.norm)
      exact ((continuous_const.add hh).pow 3).inv₀ (fun p => pow_ne_zero 3 (add_pos_of_pos_of_nonneg hR (norm_nonneg _)).ne')
    apply (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hc s F.θ).congr
    intro Z
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hs.2] at hu
    have hu' := pred_ok_window hF (Icc_subset_Icc hs.1 le_rfl hu)
    have hs' := pred_ok_window hF hs
    simp [g,Pred.rel,Pred.path,predPathExt,predFlowExt_eq F hu' hs']
  unfold Pred.beta
  exact continuous_finsetSum _ fun k _ => continuous_const.mul (hI k)

theorem predDen_measurable (F : Pred) {N : ℕ} {s pad Cf cf : ℝ} {Bs : ℕ → ℝ}
    (h : F.E.Good pad Cf cf) (hF : F.Ok N Bs) (hs : s ∈ Icc F.α F.θ)
    (hN : 0 < N) (i j : Fin N) : Measurable (fun Z : Config N => F.den s Z i j) := by
  unfold Pred.den
  exact measurable_const.max (measurable_const.mul ((predBeta_continuous F h hF hs hN i j).measurable.add
    (predGam_measurable F h hF hs i j)))

/-- A jointly measurable extension of the predictor with its exact values
throughout the averaging interval. -/
noncomputable def predPredExt (F : Pred) {N : ℕ} (s : ℝ) (Z : Config N)
    (i j : Fin N) (t : ℝ) : Phase :=
  predPathExt F s Z i t + (F.den s Z i j)⁻¹ • predCorrExt F s Z i j t

theorem predPredExt_measurable (F : Pred) {N : ℕ} {s pad Cf cf : ℝ} {Bs : ℕ → ℝ}
    (h : F.E.Good pad Cf cf) (hF : F.Ok N Bs) (hs : s ∈ Icc F.α F.θ)
    (hN : 0 < N) (i j : Fin N) : Measurable (fun p : Config N × ℝ => predPredExt F s p.1 i j p.2) :=
  (predPathExt_continuous F h i).measurable.add
    (((predDen_measurable F h hF hs hN i j).comp measurable_fst).inv.smul
      (predCorrExt_continuous F h hF i j).measurable)

theorem predPredExt_eq (F : Pred) {N : ℕ} {s t : ℝ}
    (hs : s ∈ Icc 0 F.E.T) (ht : t ∈ Icc 0 F.E.T) (Z : Config N) (i j : Fin N) :
    predPredExt F s Z i j t = F.pred s Z i j t := by
  simp [predPredExt,predPathExt,Pred.pred,Pred.path,predFlowExt_eq F ht hs,predCorrExt_eq F hs ht]

theorem predMult_continuous (F : Pred) {N : ℕ} {s pad Cf cf : ℝ} {Bs : ℕ → ℝ}
    (h : F.E.Good pad Cf cf) (hF : F.Ok N Bs) (hP : F.P.Ok) (hs : s ∈ Icc F.α F.θ)
    (hN : 0 < N) (i j : Fin N) : Continuous (fun Z : Config N => F.mult s Z i j) := by
  have hx : (0:ℝ) < N := by exact_mod_cast hN
  have hR : 0 < scRf N := by simp only [scRf,powScale]; positivity
  have hrow (r k : Fin N) : Continuous (fun Z : Config N => F.Lrow s Z r k) := by
    let d (Z : Config N) (t : ℝ) := (predPathExt F s Z r t-predPathExt F s Z k t).1
    let v (Z : Config N) := (predPathExt F s Z r F.α-predPathExt F s Z k F.α).2
    let D (p : Config N × ℝ) := scRf N^2+‖d p.1 p.2‖^2
    let ψ (p : Config N × ℝ) := F.Psi N (d p.1 p.2) (v p.1)
    let g (Z : Config N) (t : ℝ) :=
      (D (Z,t)^(3/2:ℝ))⁻¹ + ψ (Z,t)/(scRf N*D (Z,t))
    have hd : Continuous (fun p : Config N × ℝ => d p.1 p.2) :=
      ((predPathExt_continuous F h r).sub (predPathExt_continuous F h k)).fst
    have hv : Continuous v :=
      (((predPathExt_continuous F h r).sub (predPathExt_continuous F h k)).snd).comp
        (continuous_id.prodMk continuous_const)
    have hD : Continuous D := continuous_const.add (hd.norm.pow 2)
    have hb (p : Config N × ℝ) : 0 < D p := by dsimp [D]; positivity
    have ha₁ := hP.φ.smooth.continuous.comp (hd.norm.div_const (scYf N))
    have ha₂ := hP.φ.smooth.continuous.comp (hd.norm.div_const (scYv N))
    have ha₃ := hP.φ.smooth.continuous.comp ((hv.comp (continuous_fst : Continuous (Prod.fst : Config N × ℝ → Config N))).norm.div_const (scUv N))
    have hψ : Continuous ψ := ha₁.add (((continuous_const.sub ha₁).mul ha₂).mul ha₃)
    have hg : Continuous g.uncurry :=
      ((hD.rpow_const (fun _ => Or.inr (by norm_num : 0 ≤ (3/2:ℝ))))).inv₀ (fun p =>
        (Real.rpow_pos_of_pos (hb p) _).ne') |>.add
        (hψ.div (continuous_const.mul hD) (fun p => (mul_pos hR (hb p)).ne'))
    unfold Pred.Lrow
    apply continuous_const.mul
    apply (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hg F.α F.θ).congr
    intro Z
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hF.order] at hu
    have hu' := pred_ok_window hF hu
    have hα := pred_ok_window hF (left_mem_Icc.mpr hF.order)
    have hs' := pred_ok_window hF hs
    simp [g,D,ψ,d,v,predPathExt,Pred.path,Pred.rel,predFlowExt_eq F hu' hs',
      predFlowExt_eq F hα hs']
  unfold Pred.mult
  apply continuous_finsetProd
  intro k _
  exact (hP.χ.smooth.continuous.comp (continuous_const.mul (hrow i k))).mul
    (hP.χ.smooth.continuous.comp (continuous_const.mul (hrow j k)))

noncomputable def predCoefExt (F : Pred) {N : ℕ} (s : ℝ) (Z : Config N)
    (i j : Fin N) (t : ℝ) : Pos :=
  F.P.ω (‖(predPathExt F s Z i F.α-predPathExt F s Z j F.α).2‖/scBf N) •
    (F.E.s (RepulsiveChaos.tpClamp F.E.T t) (predPathExt F s Z i t) -
      F.E.s (RepulsiveChaos.tpClamp F.E.T t) (predPathExt F s Z j t))

theorem predCoefExt_continuous (F : Pred) {N : ℕ} {s pad Cf cf : ℝ}
    (h : F.E.Good pad Cf cf) (hP : F.P.Ok) (i j : Fin N) :
    Continuous (fun p : Config N × ℝ => predCoefExt F s p.1 i j p.2) := by
  have hw (t : ℝ) : RepulsiveChaos.tpClamp F.E.T t ∈ paddedWindow F.E.T pad := by
    have ht := RepulsiveChaos.tpClamp_mem h.data.T_pos.le t
    exact ⟨by linarith [ht.1,h.data.pad_pos],by linarith [ht.2,h.data.pad_pos]⟩
  have hk (k : Fin N) : Continuous (fun p : Config N × ℝ =>
      F.E.s (RepulsiveChaos.tpClamp F.E.T p.2) (predPathExt F s p.1 k p.2)) := by
    let g (p : Config N × ℝ) := (RepulsiveChaos.tpClamp F.E.T p.2,predPathExt F s p.1 k p.2)
    have hg : Continuous g := ((RepulsiveChaos.tpClamp_continuous _).comp continuous_snd).prodMk
      (predPathExt_continuous F h k)
    exact (h.vel.cont).comp_continuous hg
      (fun p => ⟨hw p.2,mem_univ _⟩)
  have hspeed : Continuous (fun p : Config N × ℝ =>
      (predPathExt F s p.1 i F.α-predPathExt F s p.1 j F.α).2) :=
    (((predPathExt_continuous F h i).sub (predPathExt_continuous F h j)).snd).comp
      (continuous_fst.prodMk continuous_const)
  exact (hP.ω.1.continuous.comp (hspeed.norm.div_const (scBf N))).smul ((hk i).sub (hk j))

theorem predCoefExt_eq (F : Pred) {N : ℕ} {s t : ℝ} (hα : F.α ∈ Icc 0 F.E.T)
    (hs : s ∈ Icc 0 F.E.T) (ht : t ∈ Icc 0 F.E.T) (Z : Config N) (i j : Fin N) :
    predCoefExt F s Z i j t = F.coef s Z i j t := by
  simp [predCoefExt,predPathExt,F.coef_eq_vel,Pred.path,Pred.rel,predFlowExt_eq F hα hs,
    predFlowExt_eq F ht hs,RepulsiveChaos.tpClamp_of_mem ht]

end ChaosF.S7
