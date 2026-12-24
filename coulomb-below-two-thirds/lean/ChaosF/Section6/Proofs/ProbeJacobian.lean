module
public import ChaosF.Section6.Proofs.ProbeGeometry

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory ChaosF.S6
open scoped ENNReal NNReal
set_option backward.isDefEq.respectTransparency false

noncomputable def probeMap {F : Pred} {N n : ℕ} (s : ℝ) (Zh : Config N) (M : Fin n → Fin N × Fin N)
    (ξ : Fin N → Pos) (p : Fin n → Prop) [DecidablePred p]
    (u : {e // ¬p e} → Pos) (v : Fin n → Pos) (t : {e // p e} → ℝ)
    (X : {e // p e} × Fin 3 → ℝ) : {e // p e} × Fin 3 → ℝ := fun (e,k) =>
  -(scRf N)⁻¹ * (F.dz s (shift Zh (glue M ξ (probeAssemble p (probeUnflat X) u v))) (M e).1 (M e).2 (t e)).1.ofLp k

theorem probe_map_anti {F : Pred} {N n : ℕ} (s : ℝ) (Zh : Config N) (M : Fin n → Fin N × Fin N)
    (hM : IsMatching M) (ξ : Fin N → Pos) (p : Fin n → Prop) [DecidablePred p]
    (u : {e // ¬p e} → Pos) (v : Fin n → Pos) (t : {e // p e} → ℝ)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N)
    (hexp : Real.exp (max 1 Cf*scTau N) ≤ 2)
    (hsmall : 4*scTau N+2*((8748*max 0 (Bs 1)+364)/gz 1 N+6*Cf*scTau N^2) ≤ 1/4)
    (ht : ∀ e, t e ∈ Icc s F.θ) (hR : 0 < scRf N) (hτ : 0 < scTau N)
    (X Y : {e // p e} × Fin 3 → ℝ)
    (hx : ∀ e, ‖probeUnflat X e‖ ≤ 1) (hy : ∀ e, ‖probeUnflat Y e‖ ≤ 1) :
    dist X Y ≤ 2*dist (probeMap (F := F) s Zh M ξ p u v t X) (probeMap (F := F) s Zh M ξ p u v t Y) := by
  classical
  let D := min (2*scRf N) (2*scRf N*‖X-Y‖)
  let Z := fun a : {e // p e} × Fin 3 → ℝ => shift Zh (glue M ξ (probeAssemble p (probeUnflat a) u v))
  let f := probeMap (F := F) s Zh M ξ p u v t
  have hD : 0 ≤ D := le_min (by positivity) (by positivity)
  have hZ : ∀ l, ‖Z X l-Z Y l‖ ≤ D := probe_glued_diff Zh M ξ p u v X Y hx hy hR
  have hpos (e : {e // p e}) :
      ((Z X (M e).1).1-(Z X (M e).2).1)-((Z Y (M e).1).1-(Z Y (M e).2).1) =
        -(scRf N) • (probeUnflat X e-probeUnflat Y e) := by
    unfold Z shift
    simp only [probe_glue_first M hM,probe_glue_second M hM,probeAssemble,dif_pos e.property,clip,if_pos (hx e),if_pos (hy e)]
    rw [neg_smul,smul_sub]
    abel
  have hdiff : ‖(f X-f Y)-(X-Y)‖ ≤ ‖X-Y‖/2 := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    rintro ⟨e,k⟩
    have hn := probe_relative_near_identity s (Z X) (Z Y) P Bs T pad Cf cf D h hexp hsmall hD (min_le_left _ _) hZ (M e).1 (M e).2 hR hτ (t e) (ht e)
    rw [hpos e] at hn
    have hk := (PiLp.norm_apply_le _ k).trans hn
    have he : ((f X-f Y)-(X-Y)) (e,k) =
        -(scRf N)⁻¹ * (((F.dz s (Z X) (M e).1 (M e).2 (t e)).1 -
          (F.dz s (Z Y) (M e).1 (M e).2 (t e)).1) - (-(scRf N) • (probeUnflat X e-probeUnflat Y e))).ofLp k := by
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

end ChaosF.Proofs
