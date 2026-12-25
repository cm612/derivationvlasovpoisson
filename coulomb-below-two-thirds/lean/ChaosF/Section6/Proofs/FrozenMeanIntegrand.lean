module
public import ChaosF.Section6.Proofs.RestoreJointWeight
public import ChaosF.Section6.Proofs.FrozenMeanCoarseGate
public import ChaosF.Section6.Proofs.FrozenMeanFubini
public import ChaosF.Gen.EnvVel
public import ChaosF.Section6.Proofs.VelBridge

@[expose] public section
namespace ChaosF.S6
open Set MeasureTheory ChaosF.Proofs
open scoped RealInnerProductSpace

noncomputable def frozenScoreExt {F : Pred} {N : ℕ} (s : ℝ) (i j : Fin N) (p : Config N × ℝ) : Pos :=
  F.P.ω (‖(F.rel s p.1 i j F.α).2‖/scBf N) •
    (F.E.s (RepulsiveChaos.tpClamp F.E.T p.2) (xvPath (F:=F) s i p) -
      F.E.s (RepulsiveChaos.tpClamp F.E.T p.2) (xvPath (F:=F) s j p))

set_option maxHeartbeats 600000 in
theorem frozen_score_ext_meas {F : Pred} {N : ℕ} (s : ℝ) (i j : Fin N)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N)
    (hP : F.P.Ok) : Measurable (frozenScoreExt (F:=F) s i j) := by
  let scorec : ℝ×Phase → Pos := fun p => F.E.s (RepulsiveChaos.tpClamp F.E.T p.1) p.2
  have hp := h.env.data.pad_pos
  have hsc : Continuous scorec := (h.env.vel.cont).comp_continuous
    (((RepulsiveChaos.tpClamp_continuous _).comp continuous_fst).prodMk continuous_snd)
    (fun p => by
      change (RepulsiveChaos.tpClamp F.E.T p.1,p.2) ∈ paddedWindow F.E.T pad ×ˢ univ
      have ht := RepulsiveChaos.tpClamp_mem h.env.data.T_pos.le p.1
      exact ⟨⟨by linarith [ht.1],by linarith [ht.2]⟩,mem_univ _⟩)
  exact (hP.ω.1.continuous.measurable.comp
    (((xv_speed_meas s i j P Bs T pad Cf cf h).comp measurable_fst).norm.div_const _)).smul
      ((hsc.measurable.comp (measurable_snd.prodMk (xv_path_meas s i P Bs T pad Cf cf h))).sub
        (hsc.measurable.comp (measurable_snd.prodMk (xv_path_meas s j P Bs T pad Cf cf h))))

theorem frozen_score_ext_eq {F : Pred} {N : ℕ} (s : ℝ) (i j : Fin N) (p : Config N × ℝ)
    (ht : p.2∈Icc 0 F.E.T) :
    frozenScoreExt (F:=F) s i j p = F.coef s p.1 i j p.2 := by
  unfold frozenScoreExt
  rw [ChaosF.S6.Pred.coef_eq_vel,xv_path_eq s i p ht,xv_path_eq s j p ht,RepulsiveChaos.tpClamp_of_mem ht]

noncomputable def frozenMeanIntegrand {F : Pred} {N n : ℕ} (s : ℝ) (Zh : Config N)
    (M : Fin n → Fin N × Fin N) (ξ : Fin N → Pos) (Q : Finset (Fin n))
    (ω : Fin n → Pos × Pos) (e : Fin n) (p : (Pos×Pos)×ℝ) : ℝ :=
  inner ℝ (fineK F.E F.Kt N (restorePositionExt (F:=F) s Zh M ξ Q ω e p))
    (frozenScoreExt (F:=F) s (M e).1 (M e).2 (frozenArray Zh M ξ Q ω e p.1,p.2))

theorem frozen_mean_integrand_meas {F : Pred} {N n : ℕ} (s : ℝ) (Zh : Config N)
    (M : Fin n → Fin N × Fin N) (ξ : Fin N → Pos) (Q : Finset (Fin n))
    (ω : Fin n → Pos × Pos) (e : Fin n)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N)
    (hP : F.P.Ok) (he : 0<F.E.ε N) :
    Measurable (frozenMeanIntegrand (F:=F) s Zh M ξ Q ω e) := by
  have hG := (pi_core_continuous h.env.cut he).sub h.ok.smoothed.smooth.continuous
  exact (hG.measurable.comp (restore_position_ext_meas s Zh M ξ Q ω e P Bs T pad Cf cf h)).inner
    ((frozen_score_ext_meas s (M e).1 (M e).2 P Bs T pad Cf cf h hP).comp
      (((frozen_array_measurable Zh M ξ Q ω e).comp measurable_fst).prodMk measurable_snd))

theorem frozen_mean_integrand_eq {F : Pred} {N n : ℕ} (s : ℝ) (Zh : Config N)
    (M : Fin n → Fin N × Fin N) (ξ : Fin N → Pos) (Q : Finset (Fin n))
    (ω : Fin n → Pos × Pos) (e : Fin n) (x : Pos×Pos) (t : ℝ)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N)
    (ht : t∈Icc s F.θ) :
    let i := (M e).1
    let j := (M e).2
    let Z := frozenArray Zh M ξ Q ω e x
    frozenMeanIntegrand (F:=F) s Zh M ξ Q ω e (x,t) =
      inner ℝ (fineK F.E F.Kt N (F.dz s Z i j t).1) (F.coef s Z i j t) := by
  dsimp only
  have ht' : t∈Icc 0 F.E.T := ⟨h.ok.start.trans (h.mem.1.trans ht.1),ht.2.trans h.ok.stop⟩
  unfold frozenMeanIntegrand
  rw [restore_position_ext_eq s Zh M ξ Q ω e x t P Bs T pad Cf cf h ht]
  exact congrArg (inner ℝ _) (frozen_score_ext_eq s (M e).1 (M e).2 (frozenArray Zh M ξ Q ω e x,t) ht')

end ChaosF.S6
