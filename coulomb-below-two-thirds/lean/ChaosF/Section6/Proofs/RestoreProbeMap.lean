module
public import ChaosF.Section6.Proofs.ProbeGeometry
public import ChaosF.Section6.Proofs.RestoreOffsets
public import ChaosF.Section6.Proofs.ProbeEvent

@[expose] public section
namespace ChaosF.S6
open Set MeasureTheory ChaosF.Proofs
open scoped ENNReal NNReal
set_option backward.isDefEq.respectTransparency false

noncomputable def restoreProbeMap {F : Pred} {N n : ℕ} (s : ℝ) (Zh : Config N) (M : Fin n → Fin N × Fin N)
    (ξ : Fin N → Pos) (p : Fin n → Prop) [DecidablePred p]
    (u : {e // ¬p e} → Pos) (v : Fin n → Pos) (Q : {e // p e} → Finset (Fin n)) (t : {e // p e} → ℝ)
    (X : {e // p e} × Fin 3 → ℝ) : {e // p e} × Fin 3 → ℝ := fun (e,k) =>
  -(scRf N)⁻¹ * (F.dz s (shift Zh (freeze M (Q e) e (glue M ξ (probeAssemble p (probeUnflat X) u v)))) (M e).1 (M e).2 (t e)).1.ofLp k

theorem restore_probe_measurable {F : Pred} {N n : ℕ} (s : ℝ) (Zh : Config N)
    (M : Fin n → Fin N × Fin N) (ξ : Fin N → Pos) (p : Fin n → Prop) [DecidablePred p]
    (u : {e // ¬p e} → Pos) (v : Fin n → Pos) (Q : {e // p e} → Finset (Fin n)) (t : {e // p e} → ℝ)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N)
    (ht : ∀ e, t e ∈ Icc s F.θ) :
    Measurable (restoreProbeMap (F:=F) s Zh M ξ p u v Q t) := by
  apply measurable_pi_iff.mpr
  rintro ⟨e,k⟩
  let Y (X : {e // p e} × Fin 3 → ℝ) :=
    shift Zh (freeze M (Q e) e (glue M ξ (probeAssemble p (probeUnflat X) u v)))
  have hU : Measurable (probeUnflat (ι := {e // p e})) := by
    apply measurable_pi_iff.mpr
    intro i
    exact (PiLp.continuous_toLp 2 _).measurable.comp
      (measurable_pi_iff.mpr fun l => measurable_pi_apply (i,l))
  have hY : Measurable Y :=
    (measurable_frozen_shift M Zh ξ (Q e) e).comp ((probe_assemble_meas p u v).comp hU)
  have hd := (probe_dz_meas s P Bs T pad Cf cf h (M e).1 (M e).2).comp
    (hY.prodMk (measurable_const (a := t e)))
  have he : (fun X => restoreProbeMap (F:=F) s Zh M ξ p u v Q t X (e,k)) = fun X =>
      -(scRf N)⁻¹ * (xvPred (F:=F) s (M e).1 (M e).2 (Y X,t e) -
        xvPred (F:=F) s (M e).2 (M e).1 (Y X,t e)).1.ofLp k := by
    funext X
    change -(scRf N)⁻¹ * (F.dz s (Y X) (M e).1 (M e).2 (t e)).1.ofLp k = _
    unfold Pred.dz
    rw [xv_pred_eq s _ _ (Y X,t e) P Bs T pad Cf cf h (ht e),
      xv_pred_eq s _ _ (Y X,t e) P Bs T pad Cf cf h (ht e)]
  rw [he]
  exact measurable_const.mul ((PiLp.continuous_apply 2 _ k).measurable.comp hd)

theorem restore_probe_anti {F : Pred} {N n : ℕ} (s : ℝ) (Zh : Config N) (M : Fin n → Fin N × Fin N)
    (hM : IsMatching M) (ξ : Fin N → Pos) (p : Fin n → Prop) [DecidablePred p]
    (u : {e // ¬p e} → Pos) (v : Fin n → Pos) (Q : {e // p e} → Finset (Fin n)) (t : {e // p e} → ℝ)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N)
    (hexp : Real.exp (max 1 Cf*scTau N) ≤ 2)
    (hsmall : 4*scTau N+2*((8748*max 0 (Bs 1)+364)/gz 1 N+6*Cf*scTau N^2) ≤ 1/4)
    (ht : ∀ e, t e ∈ Icc s F.θ) (hR : 0 < scRf N) (hτ : 0 < scTau N)
    (X Y : {e // p e} × Fin 3 → ℝ)
    (hx : ∀ e, ‖probeUnflat X e‖ ≤ 1) (hy : ∀ e, ‖probeUnflat Y e‖ ≤ 1) :
    dist X Y ≤ 2*dist (restoreProbeMap (F := F) s Zh M ξ p u v Q t X) (restoreProbeMap (F := F) s Zh M ξ p u v Q t Y) := by
  classical
  let D := min (2*scRf N) (2*scRf N*‖X-Y‖)
  let u₀ := fun a : {e // p e} × Fin 3 → ℝ => glue M ξ (probeAssemble p (probeUnflat a) u v)
  let Z := fun e : {e // p e} => fun a : {e // p e} × Fin 3 → ℝ => shift Zh (freeze M (Q e) e (u₀ a))
  let f := restoreProbeMap (F := F) s Zh M ξ p u v Q t
  have hD : 0 ≤ D := le_min (by positivity) (by positivity)
  have hZ (e : {e // p e}) (l : Fin N) : ‖Z e X l-Z e Y l‖ ≤ D := by
    by_cases hfreeze : ∃ b ∈ (Q e).erase e, l = (M b).1 ∨ l = (M b).2
    · simp only [Z,shift,freeze,if_pos hfreeze,sub_self,norm_zero]
      exact hD
    · simpa only [D,Z,shift,freeze,if_neg hfreeze,u₀] using
        probe_glued_diff Zh M ξ p u v X Y hx hy hR l
  have hpos (e : {e // p e}) :
      ((Z e X (M e).1).1-(Z e X (M e).2).1)-((Z e Y (M e).1).1-(Z e Y (M e).2).1) =
        -(scRf N) • (probeUnflat X e-probeUnflat Y e) := by
    have he := restore_receiver_not_mem M hM (Q e) e
    unfold Z shift
    simp only [freeze,if_neg he.1,if_neg he.2,u₀,probe_glue_first M hM,probe_glue_second M hM,
      probeAssemble,dif_pos e.property,clip,if_pos (hx e),if_pos (hy e)]
    rw [neg_smul,smul_sub]
    abel
  have hdiff : ‖(f X-f Y)-(X-Y)‖ ≤ ‖X-Y‖/2 := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    rintro ⟨e,k⟩
    have hn := probe_relative_near_identity s (Z e X) (Z e Y) P Bs T pad Cf cf D h hexp hsmall hD (min_le_left _ _) (hZ e) (M e).1 (M e).2 hR hτ (t e) (ht e)
    rw [hpos e] at hn
    have hk := (PiLp.norm_apply_le _ k).trans hn
    have he : ((f X-f Y)-(X-Y)) (e,k) =
        -(scRf N)⁻¹ * (((F.dz s (Z e X) (M e).1 (M e).2 (t e)).1 -
          (F.dz s (Z e Y) (M e).1 (M e).2 (t e)).1) - (-(scRf N) • (probeUnflat X e-probeUnflat Y e))).ofLp k := by
      change -(scRf N)⁻¹ * _ - (-(scRf N)⁻¹ * _) - (X (e,k)-Y (e,k)) = _
      simp only [PiLp.sub_apply,PiLp.smul_apply,probeUnflat,WithLp.ofLp_toLp,smul_eq_mul]
      field_simp [hR.ne']
      ring
    rw [he,norm_mul,Real.norm_eq_abs,abs_neg,abs_of_nonneg (inv_nonneg.mpr hR.le)]
    calc
      _ ≤ (scRf N)⁻¹*(D/4) := mul_le_mul_of_nonneg_left hk (inv_nonneg.mpr hR.le)
      _ ≤ (scRf N)⁻¹*(2*scRf N*‖X-Y‖/4) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)) (inv_nonneg.mpr hR.le)
      _ = _ := by field_simp [hR.ne']; ring
  rw [dist_eq_norm,dist_eq_norm]
  have hh := norm_sub_le (f X-f Y) ((f X-f Y)-(X-Y))
  rw [sub_sub_cancel] at hh
  change ‖X-Y‖ ≤ 2*‖f X-f Y‖
  linarith

/-- Return to physical relative positions before applying the
inverse-volume estimate. The anti-Lipschitz constant is 2/R. -/
theorem restore_probe_physical_anti {F : Pred} {N n : ℕ} (s : ℝ) (Zh : Config N)
    (M : Fin n → Fin N × Fin N)
    (hM : IsMatching M) (ξ : Fin N → Pos) (p : Fin n → Prop) [DecidablePred p]
    (u : {e // ¬p e} → Pos) (v : Fin n → Pos) (Q : {e // p e} → Finset (Fin n)) (t : {e // p e} → ℝ)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N)
    (hexp : Real.exp (max 1 Cf*scTau N) ≤ 2)
    (hsmall : 4*scTau N+2*((8748*max 0 (Bs 1)+364)/gz 1 N+6*Cf*scTau N^2) ≤ 1/4)
    (ht : ∀ e, t e ∈ Icc s F.θ) (hR : 0 < scRf N) (hτ : 0 < scTau N)
    (X Y : {e // p e} × Fin 3 → ℝ)
    (hx : ∀ e, ‖probeUnflat X e‖ ≤ 1) (hy : ∀ e, ‖probeUnflat Y e‖ ≤ 1) :
    let f := restoreProbeMap (F:=F) s Zh M ξ p u v Q t
    dist X Y ≤ (2/scRf N) * dist (-(scRf N) • f X) (-(scRf N) • f Y) := by
  dsimp only
  refine (restore_probe_anti s Zh M hM ξ p u v Q t P Bs T pad Cf cf h hexp hsmall ht hR hτ X Y hx hy).trans_eq ?_
  rw [dist_eq_norm,dist_eq_norm,←smul_sub,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos hR]
  field_simp [hR.ne']

end ChaosF.S6
