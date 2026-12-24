module
public import ChaosF.Section6.Proofs.ProbeJacobian

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory ChaosF.S6
open scoped ENNReal NNReal
set_option backward.isDefEq.respectTransparency false

theorem probe_glue_shift_meas {N n : ℕ} (Zh : Config N) (M : Fin n → Fin N × Fin N) (ξ : Fin N → Pos) :
    Measurable (fun ω => shift Zh (glue M ξ ω)) := by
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
  unfold shift
  exact (measurable_const.sub ((show Measurable (fun _ : Fin n → Pos × Pos => scRf N) from measurable_const).smul hg)).prodMk measurable_const

theorem probe_glue_unit {N n : ℕ} (M : Fin n → Fin N × Fin N) (ξ : Fin N → Pos)
    (ω : Fin n → Pos × Pos) : ∀ l, ‖glue M ξ ω l‖ ≤ 1 := by
  intro l
  have hc (x : Pos) : ‖clip x‖ ≤ 1 := by unfold clip; split_ifs with h <;> simp_all
  unfold glue
  split_ifs <;> apply hc

theorem probe_dz_meas {F : Pred} {N : ℕ} (s : ℝ) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (i j : Fin N) :
    Measurable (fun p : Config N × ℝ => (xvPred (F := F) s i j p - xvPred (F := F) s j i p).1) := by
  exact ((xv_pred_meas s i j P Bs T pad Cf cf h).sub (xv_pred_meas s j i P Bs T pad Cf cf h)).fst

theorem probe_event_volume {F : Pred} {N n : ℕ} (s : ℝ) (Zh : Config N) (M : Fin n → Fin N × Fin N)
    (hM : IsMatching M) (ξ : Fin N → Pos) (p : Fin n → Prop) [DecidablePred p]
    (u : {e // ¬p e} → Pos) (v : Fin n → Pos) (t : {e // p e} → ℝ) (r : {e // p e} → ℝ)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N)
    (hexp : Real.exp (max 1 Cf*scTau N) ≤ 2)
    (hsmall : 4*scTau N+2*((8748*max 0 (Bs 1)+364)/gz 1 N+6*Cf*scTau N^2) ≤ 1/4)
    (ht : ∀ e, t e ∈ Icc s F.θ) (hr : ∀ e, 0 ≤ r e) (hR : 0 < scRf N) (hτ : 0 < scTau N) :
    volume {x : {e // p e} → Pos | (∀ e, ‖x e‖ ≤ 1) ∧ ∀ e : {e // p e},
      ‖(F.dz s (shift Zh (glue M ξ (probeAssemble p x u v))) (M e).1 (M e).2 (t e)).1‖ ≤ r e} ≤
      ∏ e : {e // p e}, ENNReal.ofReal (4*r e/scRf N)^3 := by
  classical
  let S : Set ({e // p e} × Fin 3 → ℝ) := {X | ∀ e, ‖probeUnflat X e‖ ≤ 1}
  let f := probeMap (F := F) s Zh M ξ p u v t
  let Q : Set ({e // p e} × Fin 3 → ℝ) := univ.pi fun ek => Icc (-(r ek.1/scRf N)) (r ek.1/scRf N)
  have hanti : ∀ X ∈ S, ∀ Y ∈ S, dist X Y ≤ (2:ℝ≥0)*dist (f X) (f Y) := by
    intro X hx Y hy
    exact probe_map_anti s Zh M hM ξ p u v t P Bs T pad Cf cf h hexp hsmall ht hR hτ X Y hx hy
  have hvol := probe_volume_inverse_lip S Q f 2 hanti
  have hZ : Measurable (fun X : {e // p e} × Fin 3 → ℝ => shift Zh (glue M ξ (probeAssemble p (probeUnflat X) u v))) := by
    have hU : Measurable (probeUnflat (ι := {e // p e})) := by
      apply measurable_pi_iff.mpr
      intro e
      exact (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun k => measurable_pi_apply (e,k))
    exact (probe_glue_shift_meas Zh M ξ).comp ((probe_assemble_meas p u v).comp hU)
  have hS : MeasurableSet S := by
    unfold S
    rw [show {X : {e // p e} × Fin 3 → ℝ | ∀ e, ‖probeUnflat X e‖ ≤ 1} =
      ⋂ e, {X | ‖probeUnflat X e‖ ≤ 1} by ext X; simp]
    apply MeasurableSet.iInter
    intro e
    exact measurableSet_le ((PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun k => measurable_pi_apply (e,k))).norm measurable_const
  have hf : Measurable f := by
    apply measurable_pi_iff.mpr
    rintro ⟨e,k⟩
    have hd := (probe_dz_meas s P Bs T pad Cf cf h (M e).1 (M e).2).comp (hZ.prodMk (measurable_const (a := t e)))
    have he : (fun X => f X (e,k)) = fun X => -(scRf N)⁻¹ *
        (xvPred (F := F) s (M e).1 (M e).2 (shift Zh (glue M ξ (probeAssemble p (probeUnflat X) u v)),t e) -
          xvPred (F := F) s (M e).2 (M e).1 (shift Zh (glue M ξ (probeAssemble p (probeUnflat X) u v)),t e)).1.ofLp k := by
      funext X
      dsimp only [f,probeMap,Pred.dz]
      rw [xv_pred_eq s (M e).1 (M e).2 (_,t e) P Bs T pad Cf cf h (ht e),
        xv_pred_eq s (M e).2 (M e).1 (_,t e) P Bs T pad Cf cf h (ht e)]
    rw [he]
    exact measurable_const.mul ((PiLp.continuous_apply 2 _ k).measurable.comp hd)
  have hQ : MeasurableSet Q := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hsub : {x : {e // p e} → Pos | (∀ e, ‖x e‖ ≤ 1) ∧ ∀ e : {e // p e},
      ‖(F.dz s (shift Zh (glue M ξ (probeAssemble p x u v))) (M e).1 (M e).2 (t e)).1‖ ≤ r e} ⊆
        probeFlat ⁻¹' (S ∩ f ⁻¹' Q) := by
    intro x hx
    obtain ⟨hx,he⟩ := hx
    refine ⟨?_,?_⟩
    · change ∀ e, ‖probeUnflat (probeFlat x) e‖ ≤ 1
      rwa [probe_unflat_flat]
    · change f (probeFlat x) ∈ Q
      apply Set.mem_univ_pi.mpr
      rintro ⟨e,k⟩
      have hk := (PiLp.norm_apply_le _ k).trans (he e)
      have hval : |f (probeFlat x) (e,k)| ≤ r e/scRf N := by
        unfold f probeMap
        rw [probe_unflat_flat,abs_mul,abs_neg,abs_of_nonneg (inv_nonneg.mpr hR.le),div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left hk (inv_nonneg.mpr hR.le)
      exact abs_le.mp hval
  calc
    _ ≤ volume (probeFlat ⁻¹' (S ∩ f ⁻¹' Q)) := measure_mono hsub
    _ = volume (S ∩ f ⁻¹' Q) := probe_flat_volume.measure_preimage (hS.inter (hf hQ)).nullMeasurableSet
    _ ≤ _ := hvol
    _ = _ := by
      unfold Q
      rw [volume_pi_pi,Fintype.prod_prod_type,Fintype.card_prod]
      simp only [Fintype.card_fin,Finset.prod_const,Finset.card_univ,Real.volume_Icc,sub_neg_eq_add]
      rw [pow_mul,←pow_mul]
      have heq : (↑(2:ℝ≥0) : ℝ≥0∞)^(Fintype.card {e // p e} * 3) = ∏ _e : {e // p e}, (↑(2:ℝ≥0) : ℝ≥0∞)^3 := by
        rw [Finset.prod_const,Finset.card_univ,←pow_mul]
        rw [Nat.mul_comm]
      rw [heq]
      rw [←Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro e _
      rw [←mul_pow,show (↑(2:ℝ≥0):ℝ≥0∞)=ENNReal.ofReal 2 by norm_num,←ENNReal.ofReal_mul (by norm_num : 0 ≤ (2:ℝ))]
      congr 1
      congr 1
      ring

end ChaosF.Proofs
