module
public import ChaosF.Section6.Proofs.XvalMeasBase
public import ChaosF.Gen.EnvVel
public import ChaosF.Section6.Proofs.VelBridge

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory
open ChaosF.S6
set_option backward.isDefEq.respectTransparency false

noncomputable def xvRel {F : Pred} {N : ℕ} (s : ℝ) (i j : Fin N) (p : Config N × ℝ) : Phase :=
  xvPath (F := F) s i p - xvPath (F := F) s j p

theorem xv_rel_eq {F : Pred} {N : ℕ} (s : ℝ) (i j : Fin N) (p : Config N × ℝ) (ht : p.2 ∈ Icc 0 F.E.T) :
    xvRel (F := F) s i j p = F.rel s p.1 i j p.2 := by
  unfold xvRel Pred.rel
  rw [xv_path_eq s i p ht,xv_path_eq s j p ht]

theorem xv_rel_meas {F : Pred} {N : ℕ} (s : ℝ) (i j : Fin N) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) : Measurable (xvRel (F := F) s i j) :=
  (xv_path_meas s i P Bs T pad Cf cf h).sub (xv_path_meas s j P Bs T pad Cf cf h)

theorem xv_beta_meas {F : Pred} {N : ℕ} (s : ℝ) (i j : Fin N) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) : Measurable (fun Z => F.beta s Z i j) := by
  unfold Pred.beta
  apply Finset.measurable_sum
  intro k hk
  let g : Config N × ℝ → ℝ := fun p => ((scRf N + ‖(xvRel (F := F) s i k p).1‖)^3)⁻¹
  have hg : Measurable g := ((measurable_const.add (xv_rel_meas s i k P Bs T pad Cf cf h).fst.norm).pow_const 3).inv
  have hi := xv_integral_meas g hg s (fun _ : Config N => F.θ) measurable_const (fun _ => h.mem.2)
  have he : (fun Z : Config N => ∫ u in s..F.θ, g (Z,u)) =
    fun Z => ∫ u in s..F.θ, ((scRf N + ‖(F.rel s Z i k u).1‖)^3)⁻¹ := by
    funext Z
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le h.mem.2] at hu
    change ((scRf N + ‖(xvRel (F := F) s i k (Z,u)).1‖)^3)⁻¹ = _
    rw [xv_rel_eq s i k (Z,u) ⟨h.ok.start.trans (h.mem.1.trans hu.1),hu.2.trans h.ok.stop⟩]
  rw [he] at hi
  exact measurable_const.mul hi

theorem xv_gam_meas {F : Pred} {N : ℕ} (s : ℝ) (i j : Fin N) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) : Measurable (fun Z => F.gam s Z i j) := by
  unfold Pred.gam
  apply measurable_const.mul
  apply xv_sup_meas h.mem.2
  · intro u hu
    have hm := (xv_corr_meas s i j P Bs T pad Cf cf h).comp (measurable_id.prodMk (measurable_const : Measurable fun _ : Config N => u))
    have he : (fun Z : Config N => xvCorr (F := F) s i j (Z,u)) = fun Z => F.corr s Z i j u :=
      funext fun Z => xv_corr_eq s i j (Z,u) P Bs T pad Cf cf h hu
    change Measurable (fun Z : Config N => xvCorr (F := F) s i j (Z,u)) at hm
    rw [he] at hm
    exact hm.fst.norm.add (measurable_const.mul hm.snd.norm)
  · intro Z
    have hp := h.env.data.pad_pos
    have hder (t : ℝ) (ht : t ∈ Icc s F.θ) :=
      cap_corr_deriv s Z P Bs T pad Cf cf h i j t ⟨by linarith [h.ok.start,h.mem.1,ht.1],by linarith [h.ok.stop,ht.2]⟩
    have h1 : ContinuousOn (fun t => (F.corr s Z i j t).1) (Icc s F.θ) := fun t ht => (hder t ht).1.continuousAt.continuousWithinAt
    have h2 : ContinuousOn (fun t => (F.corr s Z i j t).2) (Icc s F.θ) := fun t ht => (hder t ht).2.continuousAt.continuousWithinAt
    exact h1.norm.add ((show ContinuousOn (fun _ : ℝ => scTau N) (Icc s F.θ) from continuousOn_const).mul h2.norm)

theorem xv_den_meas {F : Pred} {N : ℕ} (s : ℝ) (i j : Fin N) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) : Measurable (fun Z => F.den s Z i j) :=
  measurable_const.max (measurable_const.mul ((xv_beta_meas s i j P Bs T pad Cf cf h).add (xv_gam_meas s i j P Bs T pad Cf cf h)))

noncomputable def xvPred {F : Pred} {N : ℕ} (s : ℝ) (i j : Fin N) (p : Config N × ℝ) : Phase :=
  xvPath (F := F) s i p + (F.den s p.1 i j)⁻¹ • xvCorr (F := F) s i j p

theorem xv_pred_eq {F : Pred} {N : ℕ} (s : ℝ) (i j : Fin N) (p : Config N × ℝ)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (ht : p.2 ∈ Icc s F.θ) :
    xvPred (F := F) s i j p = F.pred s p.1 i j p.2 := by
  unfold xvPred Pred.pred
  rw [xv_path_eq s i p ⟨h.ok.start.trans (h.mem.1.trans ht.1),ht.2.trans h.ok.stop⟩,
    xv_corr_eq s i j p P Bs T pad Cf cf h ht]

theorem xv_pred_meas {F : Pred} {N : ℕ} (s : ℝ) (i j : Fin N) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) : Measurable (xvPred (F := F) s i j) :=
  (xv_path_meas s i P Bs T pad Cf cf h).add
    (((xv_den_meas s i j P Bs T pad Cf cf h).comp measurable_fst).inv.smul (xv_corr_meas s i j P Bs T pad Cf cf h))

theorem xv_speed_meas {F : Pred} {N : ℕ} (s : ℝ) (i j : Fin N) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) :
    Measurable (fun Z : Config N => (F.rel s Z i j F.α).2) := by
  have hm := (xv_rel_meas s i j P Bs T pad Cf cf h).comp (measurable_id.prodMk (measurable_const : Measurable fun _ : Config N => F.α))
  have heq : (fun Z : Config N => xvRel (F := F) s i j (Z,F.α)) = fun Z => F.rel s Z i j F.α := by
    funext Z
    apply xv_rel_eq
    exact ⟨h.ok.start,h.ok.order.trans h.ok.stop⟩
  change Measurable (fun Z : Config N => xvRel (F := F) s i j (Z,F.α)) at hm
  rw [heq] at hm
  exact hm.snd

theorem xv_Lrow_meas {F : Pred} {N : ℕ} (s : ℝ) (i k : Fin N) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (hP : F.P.Ok) :
    Measurable (fun Z => F.Lrow s Z i k) := by
  let x := fun p : Config N × ℝ => (xvRel (F := F) s i k p).1
  let v := fun p : Config N × ℝ => (F.rel s p.1 i k F.α).2
  let a := fun p : Config N × ℝ => scRf N^2+‖x p‖^2
  have hx : Measurable x := (xv_rel_meas s i k P Bs T pad Cf cf h).fst
  have hv : Measurable v := (xv_speed_meas s i k P Bs T pad Cf cf h).comp measurable_fst
  have ha : Measurable a := measurable_const.add (hx.norm.pow_const 2)
  have hφx : Measurable (fun p => F.P.φ (‖x p‖/scYf N)) := hP.φ.smooth.continuous.measurable.comp (hx.norm.div_const _)
  have hφy : Measurable (fun p => F.P.φ (‖x p‖/scYv N)) := hP.φ.smooth.continuous.measurable.comp (hx.norm.div_const _)
  have hφv : Measurable (fun p => F.P.φ (‖v p‖/scUv N)) := hP.φ.smooth.continuous.measurable.comp (hv.norm.div_const _)
  have hψ : Measurable (fun p => F.Psi N (x p) (v p)) :=
    hφx.add (((measurable_const.sub hφx).mul hφy).mul hφv)
  let g := fun p : Config N × ℝ => (a p^(3/2:ℝ))⁻¹ + F.Psi N (x p) (v p) / (scRf N*a p)
  have hg : Measurable g := ((ha.pow_const _).inv).add (hψ.div (measurable_const.mul ha))
  have hi := xv_integral_meas g hg F.α (fun _ => F.θ) measurable_const (fun _ => h.ok.order)
  have he : (fun Z => ∫ t in F.α..F.θ, g (Z,t)) = fun Z =>
      ∫ t in F.α..F.θ, (((scRf N ^ 2 + ‖(F.rel s Z i k t).1‖ ^ 2) ^ (3 / 2 : ℝ))⁻¹ +
        F.Psi N (F.rel s Z i k t).1 (F.rel s Z i k F.α).2 / (scRf N * (scRf N ^ 2 + ‖(F.rel s Z i k t).1‖ ^ 2))) := by
    funext Z
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le h.ok.order] at ht
    have htime : t ∈ Icc 0 F.E.T := ⟨h.ok.start.trans ht.1,ht.2.trans h.ok.stop⟩
    dsimp only [g,a,x,v]
    rw [xv_rel_eq s i k (Z,t) htime]
  rw [he] at hi
  exact measurable_const.mul hi

theorem xv_mult_meas {F : Pred} {N : ℕ} (s : ℝ) (i j : Fin N) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (hP : F.P.Ok) :
    Measurable (fun Z => F.mult s Z i j) := by
  unfold Pred.mult
  apply Finset.measurable_prod
  intro k hk
  exact (hP.χ.smooth.continuous.measurable.comp (measurable_const.mul (xv_Lrow_meas s i k P Bs T pad Cf cf h hP))).mul
    (hP.χ.smooth.continuous.measurable.comp (measurable_const.mul (xv_Lrow_meas s j k P Bs T pad Cf cf h hP)))

theorem xv_work_meas {F : Pred} {N : ℕ} (s : ℝ) (i j : Fin N) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (hP : F.P.Ok) (t₁ t₂ : ℝ)
    (h₁ : s ≤ t₁) (h₂ : t₂ ≤ F.θ) :
    Measurable (fun Z => F.work s Z (Icc t₁ t₂) i j) := by
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0 < N from lt_of_lt_of_le (by decide : 0 < 2) h.two)
  have hε : 0 < F.E.ε N := Real.rpow_pos_of_pos hn _
  have hK : Continuous (fineK F.E F.Kt N) := (pi_core_continuous h.env.cut hε).sub h.ok.smoothed.smooth.continuous
  let kc : Config N × ℝ → Pos := fun p => fineK F.E F.Kt N ((xvPred (F := F) s i j p).1-(xvPred (F := F) s j i p).1)
  have hk : Measurable kc := hK.measurable.comp ((xv_pred_meas s i j P Bs T pad Cf cf h).fst.sub (xv_pred_meas s j i P Bs T pad Cf cf h).fst)
  let scorec : ℝ × Phase → Pos := fun p => F.E.s (RepulsiveChaos.tpClamp F.E.T p.1) p.2
  have hp := h.env.data.pad_pos
  have hsc : Continuous scorec := (h.env.vel.cont).comp_continuous
    (((RepulsiveChaos.tpClamp_continuous _).comp continuous_fst).prodMk continuous_snd)
    (fun p => by
      change (RepulsiveChaos.tpClamp F.E.T p.1,p.2) ∈ paddedWindow F.E.T pad ×ˢ univ
      have ht := RepulsiveChaos.tpClamp_mem h.env.data.T_pos.le p.1
      exact ⟨⟨by linarith [ht.1],by linarith [ht.2]⟩,mem_univ _⟩)
  let coefc : Config N × ℝ → Pos := fun p => F.P.ω (‖(F.rel s p.1 i j F.α).2‖/scBf N) •
    (scorec (p.2,xvPath (F := F) s i p)-scorec (p.2,xvPath (F := F) s j p))
  have hcoef : Measurable coefc :=
    (hP.ω.1.continuous.measurable.comp (( (xv_speed_meas s i j P Bs T pad Cf cf h).comp measurable_fst).norm.div_const _)).smul
      ((hsc.measurable.comp (measurable_snd.prodMk (xv_path_meas s i P Bs T pad Cf cf h))).sub
        (hsc.measurable.comp (measurable_snd.prodMk (xv_path_meas s j P Bs T pad Cf cf h))))
  let g := fun p : Config N × ℝ => inner ℝ (kc p) (coefc p)
  have hg : Measurable g := hk.inner hcoef
  have hi : Measurable (fun Z => ∫ t in Icc t₁ t₂, g (Z,t)) :=
    (hg.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Icc t₁ t₂))).measurable
  have he : (fun Z => ∫ t in Icc t₁ t₂, g (Z,t)) = fun Z =>
      ∫ t in Icc t₁ t₂, inner ℝ (fineK F.E F.Kt N (F.dz s Z i j t).1) (F.coef s Z i j t) := by
    funext Z
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    have hh : t ∈ Icc s F.θ := ⟨h₁.trans ht.1,ht.2.trans h₂⟩
    have ht' : t ∈ Icc 0 F.E.T := ⟨h.ok.start.trans (h.mem.1.trans hh.1),hh.2.trans h.ok.stop⟩
    dsimp only [g,kc,coefc,scorec]
    rw [xv_pred_eq s i j (Z,t) P Bs T pad Cf cf h hh,xv_pred_eq s j i (Z,t) P Bs T pad Cf cf h hh,
      xv_path_eq s i (Z,t) ht',xv_path_eq s j (Z,t) ht',RepulsiveChaos.tpClamp_of_mem ht']
    rw [ChaosF.S6.Pred.coef_eq_vel]
    rfl
  rw [he] at hi
  exact measurable_const.mul hi

theorem xv_glue_freeze_shift_meas {N n : ℕ} (Zh : Config N) (ξ : Fin N → Pos) (M : Fin n → Fin N × Fin N)
    (C : Finset (Fin n)) (e : Fin n) :
    Measurable (fun ω => shift Zh (freeze M C e (glue M ξ ω))) := by
  classical
  have hc : Measurable clip := Measurable.ite (measurableSet_le measurable_norm measurable_const) measurable_id measurable_const
  apply measurable_pi_iff.mpr
  intro l
  have hg : Measurable (fun ω => glue M ξ ω l) := by
    unfold glue
    split_ifs
    · exact hc.comp (measurable_pi_apply _).fst
    · exact hc.comp (measurable_pi_apply _).snd
    · exact measurable_const
  have hf : Measurable (fun ω => freeze M C e (glue M ξ ω) l) := by
    unfold freeze
    split_ifs
    · exact measurable_const
    · exact hg
  unfold shift
  exact (measurable_const.sub ((show Measurable (fun _ : Fin n → Pos × Pos => scRf N) from measurable_const).smul hf)).prodMk measurable_const

theorem xval_measurable_proof (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ)
    (F : Pred) (N : ℕ) (s : ℝ) (h : F.Setup s P Bs T pad Cf cf N)
    (t₁ t₂ : ℝ) (h₁ : s ≤ t₁) (h₂ : t₁ ≤ t₂) (h₃ : t₂ ≤ F.θ) :
    (∀ i j : Fin N, Measurable fun Z : Config N => F.mult s Z i j * F.work s Z (Icc t₁ t₂) i j) ∧
    ∀ (Zh : Config N) (ξ : Fin N → Pos) (n : ℕ) (M : Fin n → Fin N × Fin N) (C : Finset (Fin n)) (e : Fin n),
      Measurable fun ω => F.Xval s Zh (Icc t₁ t₂) M ξ C ω e := by
  have hprof : F.P.Ok := h.prof ▸ hP
  have hm (i j : Fin N) : Measurable (fun Z : Config N => F.mult s Z i j * F.work s Z (Icc t₁ t₂) i j) :=
    (xv_mult_meas s i j P Bs T pad Cf cf h hprof).mul (xv_work_meas s i j P Bs T pad Cf cf h hprof t₁ t₂ h₁ h₃)
  exact ⟨hm,fun Zh ξ n M C e => (hm (M e).1 (M e).2).comp (xv_glue_freeze_shift_meas Zh ξ M C e)⟩

end ChaosF.Proofs
