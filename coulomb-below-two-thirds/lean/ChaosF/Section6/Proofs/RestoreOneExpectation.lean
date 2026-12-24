module
public import ChaosF.Section6.Proofs.RestoreWorkIntegral
public import ChaosF.Section6.Proofs.RestoreJointWeight
public import ChaosF.Section6.Proofs.RestoreTonelli

@[expose] public section
namespace ChaosF.S6
open Set MeasureTheory ChaosF.Proofs
open scoped ENNReal RealInnerProductSpace

theorem restore_one_expectation {F : Pred} {N n : ℕ} (s : ℝ) (Zh : Config N)
    (M : Fin n → Fin N × Fin N) (hM : IsMatching M) (ξ : Fin N → Pos)
    (Q Q' : Finset (Fin n)) (hQ : Q ⊆ Q') (ω : Fin n → Pos × Pos) (e : Fin n)
    [IsProbabilityMeasure (F.pairLaw s Zh M e)]
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (hP : F.P.Ok)
    (a b : ℝ) (ha : s ≤ a) (hb : b ≤ F.θ)
    (hexp : Real.exp (max 1 Cf * scTau N) ≤ 2) (hsmall : 8*scRf N ≤ scBf N)
    (hs : 2*Cf*scTau N+2*(scRf N/scTau N) ≤ scBf N/2) (hspace : 3*scRf N ≤ scBf N)
    (hrho : scRho N ≤ scRf N) (he : 0 < F.E.ε N) (heρ : F.E.ε N ≤ scRho N) (hb₀ : 0 < scBf N)
    (hc : scBf N/2 ≤ ‖(F.rel s Zh (M e).1 (M e).2 F.α).2‖)
    (hR : 0 < scRf N) (hτ : 0 < scTau N)
    (G : Pos → ℝ) (hGm : Measurable G) (hG : ∀ z, 0 ≤ G z) (C : ℝ≥0∞)
    (hd : ∀ z w, ‖z-w‖ ≤
      (3000*max 0 (Bs 1)+728)*scRf N * ∑ d ∈ Q'.erase e, restorePairRow (F:=F) s Zh M e d →
      ‖fineK F.E F.Kt N z-fineK F.E F.Kt N w‖ ≤ G z+G w)
    (hguard : ∀ x, let i := (M e).1; let j := (M e).2
      let Z := frozenArray Zh M ξ Q ω e x
      let Z' := frozenArray Zh M ξ Q' ω e x
      F.mult s Z i j = 1 ∧ F.mult s Z' i j = 1 ∧ F.coef s Z i j = F.coef s Z' i j)
    (hconditional : ∀ U ∈ ({Q,Q'} : Finset (Finset (Fin n))), ∀ t ∈ Icc s F.θ,
       (∫⁻ x, ENNReal.ofReal (G ((F.dz s (frozenArray Zh M ξ U ω e x) (M e).1 (M e).2 t).1))
         ∂(F.pairLaw s Zh M e)) ≤ C) :
    (∫⁻ x, ENNReal.ofReal |F.Xval s Zh (Icc a b) M ξ Q (Function.update ω e x) e -
      F.Xval s Zh (Icc a b) M ξ Q' (Function.update ω e x) e| ∂(F.pairLaw s Zh M e)) ≤
        ENNReal.ofReal (charge N*(4*Cf*min 1 ‖(F.rel s Zh (M e).1 (M e).2 F.α).2‖)) *
        (2*C) * volume (probeTimeSet (F:=F) s Zh (M e).1 (M e).2) := by
  classical
  let i := (M e).1
  let j := (M e).2
  let μ := F.pairLaw s Zh M e
  let B := ENNReal.ofReal (charge N*(4*Cf*min 1 ‖(F.rel s Zh i j F.α).2‖))
  let H := probeTimeSet (F:=F) s Zh i j
  let J := Icc a b ∩ H
  let f (x : Pos × Pos) := F.Xval s Zh (Icc a b) M ξ Q (Function.update ω e x) e -
    F.Xval s Zh (Icc a b) M ξ Q' (Function.update ω e x) e
  let U (x : (Pos × Pos) × ℝ) := restorePositionExt (F:=F) s Zh M ξ Q ω e x
  let V (x : (Pos × Pos) × ℝ) := restorePositionExt (F:=F) s Zh M ξ Q' ω e x
  let W (x : (Pos × Pos) × ℝ) := B*ENNReal.ofReal (G (U x)+G (V x))
  have hUm : Measurable U := restore_position_ext_meas s Zh M ξ Q ω e P Bs T pad Cf cf h
  have hVm : Measurable V := restore_position_ext_meas s Zh M ξ Q' ω e P Bs T pad Cf cf h
  have hGadd : Measurable (fun x : (Pos × Pos) × ℝ => ENNReal.ofReal (G (U x)+G (V x))) :=
    ((hGm.comp hUm).add (hGm.comp hVm)).ennreal_ofReal
  have hW : Measurable W := measurable_const.mul hGadd
  have hJ : MeasurableSet J := measurableSet_Icc.inter (probe_time_meas s Zh P Bs T pad Cf cf h i j)
  have hJsub : J ⊆ Icc s F.θ := fun _ ht => Icc_subset_Icc ha hb ht.1
  have hpoint (x : Pos × Pos) : ENNReal.ofReal |f x| ≤ ∫⁻ t in J, W (x,t) := by
    have hh := restore_work_integral s Zh M ξ Q Q' ω e x P Bs T pad Cf cf h a b ha hb G hG
      (hguard x) (fun t ht => restore_pair_gate s Zh M hM ξ Q Q' hQ ω e x P Bs T pad Cf cf h hP
        hexp hsmall hs hspace hrho he heρ hb₀ hc t (Icc_subset_Icc ha hb ht) G hG hd hR hτ)
    refine hh.trans_eq ?_
    change B * _ = ∫⁻ t in J, W (x,t)
    unfold W
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    apply lintegral_congr_ae
    refine (ae_restrict_iff' hJ).mpr (ae_of_all _ (fun t ht => ?_))
    simp only [U,V,restore_position_ext_eq s Zh M ξ Q ω e x t P Bs T pad Cf cf h (hJsub ht),
      restore_position_ext_eq s Zh M ξ Q' ω e x t P Bs T pad Cf cf h (hJsub ht)]
  have htest (t : ℝ) (ht : t ∈ J) : ∫⁻ x, W (x,t) ∂μ ≤ B*(2*C) := by
    unfold W
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hUm' : Measurable (fun x : Pos × Pos => U (x,t)) :=
      hUm.comp (measurable_id.prodMk measurable_const)
    have hGm' : Measurable (fun x : Pos × Pos => ENNReal.ofReal (G (U (x,t)))) :=
      (hGm.comp hUm').ennreal_ofReal
    rw [show (fun x : Pos × Pos => ENNReal.ofReal (G (U (x,t))+G (V (x,t)))) =
      (fun x => ENNReal.ofReal (G (U (x,t)))+ENNReal.ofReal (G (V (x,t)))) from
      funext fun x => ENNReal.ofReal_add (hG _) (hG _),
      lintegral_add_left hGm', two_mul]
    exact add_le_add
      (by simpa only [U,restore_position_ext_eq s Zh M ξ Q ω e _ t P Bs T pad Cf cf h (hJsub ht)] using
        hconditional Q (by simp) t (hJsub ht))
      (by simpa only [V,restore_position_ext_eq s Zh M ξ Q' ω e _ t P Bs T pad Cf cf h (hJsub ht)] using
        hconditional Q' (by simp) t (hJsub ht))
  exact (restore_tonelli μ J hJ f W hW (B*(2*C)) hpoint htest).trans
    (mul_le_mul_of_nonneg_left (measure_mono (show J ⊆ H from inter_subset_right)) (by positivity))

end ChaosF.S6
