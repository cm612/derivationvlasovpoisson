module

public import ChaosF.Section6.Proofs.RestoreProbeMap

@[expose] public section
namespace ChaosF.S7
open Set Metric S6 ChaosF.Proofs

theorem signed_restore_anti_add {A E : Type*} [MetricSpace A] [NormedAddCommGroup E]
    (f g : A → E) (x y : A) (hf : dist x y ≤ 2 * dist (f x) (f y))
    (hg : ‖g x-g y‖ ≤ dist x y / 4) :
    dist x y ≤ 4 * dist (f x + g x) (f y + g y) := by
  rw [dist_eq_norm] at hf ⊢
  have h := norm_sub_le ((f x + g x) - (f y + g y)) (g x-g y)
  rw [show (f x + g x) - (f y + g y) - (g x-g y) = f x-f y by abel] at h
  linarith only [h,hf,hg]

theorem signed_restore_probe_offsets {N n : ℕ} (Zh : Config N) (M : Fin n → Fin N × Fin N)
    (ξ : Fin N → Pos) (p : Fin n → Prop) [DecidablePred p]
    (u : {e // ¬p e} → Pos) (v : Fin n → Pos) (Q : Finset (Fin n)) (e : Fin n)
    (X Y : {e // p e} × Fin 3 → ℝ)
    (hx : ∀ e, ‖probeUnflat X e‖ ≤ 1) (hy : ∀ e, ‖probeUnflat Y e‖ ≤ 1)
    (hR : 0 < scRf N) (l : Fin N) :
    let η (Z : {e // p e} × Fin 3 → ℝ) := freeze M Q e
      (glue M ξ (probeAssemble p (probeUnflat Z) u v))
    ‖η X l‖ ≤ 1 ∧ ‖η Y l‖ ≤ 1 ∧ ‖η X l-η Y l‖ ≤ 2*‖X-Y‖ := by
  classical
  dsimp only
  by_cases hf : ∃ b ∈ Q.erase e, l = (M b).1 ∨ l = (M b).2
  · simp only [freeze, if_pos hf, sub_self, norm_zero]
    exact ⟨zero_le_one,zero_le_one,by positivity⟩
  · simp only [freeze, if_neg hf]
    refine ⟨probe_glue_unit _ _ _ _,probe_glue_unit _ _ _ _,?_⟩
    have hg := (probe_glued_diff Zh M ξ p u v X Y hx hy hR l).trans (min_le_right _ _)
    let a := glue M ξ (probeAssemble p (probeUnflat X) u v) l
    let b := glue M ξ (probeAssemble p (probeUnflat Y) u v) l
    change ‖((Zh l).1-scRf N • a,(Zh l).2)-((Zh l).1-scRf N • b,(Zh l).2)‖ ≤ _ at hg
    change ‖a-b‖ ≤ _
    have he : (Zh l).1-scRf N • a-((Zh l).1-scRf N • b) = scRf N • (b-a) := by
      rw [smul_sub]
      abel
    change ‖((Zh l).1-scRf N • a-((Zh l).1-scRf N • b),(Zh l).2-(Zh l).2)‖ ≤ _ at hg
    rw [he, sub_self, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _),
      norm_smul, Real.norm_of_nonneg hR.le, norm_sub_rev b a] at hg
    exact le_of_mul_le_mul_left (hg.trans_eq (by ring)) hR

theorem signed_restore_probe_near_identity {F : Pred} {N n : ℕ} (s : ℝ) (Zh : Config N) (M : Fin n → Fin N × Fin N)
    (hM : IsMatching M) (ξ : Fin N → Pos) (p : Fin n → Prop) [DecidablePred p]
    (u : {e // ¬p e} → Pos) (v : Fin n → Pos) (Q : {e // p e} → Finset (Fin n)) (t : {e // p e} → ℝ)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N)
    (hexp : Real.exp (max 1 Cf*scTau N) ≤ 2)
    (hsmall : 4*scTau N+2*((8748*max 0 (Bs 1)+364)/gz 1 N+6*Cf*scTau N^2) ≤ 1/4)
    (ht : ∀ e, t e ∈ Icc s F.θ) (hR : 0 < scRf N) (hτ : 0 < scTau N)
    (X Y : {e // p e} × Fin 3 → ℝ)
    (hx : ∀ e, ‖probeUnflat X e‖ ≤ 1) (hy : ∀ e, ‖probeUnflat Y e‖ ≤ 1) :
    let f := restoreProbeMap (F := F) s Zh M ξ p u v Q t
    ‖(f X-f Y)-(X-Y)‖ ≤ ‖X-Y‖/2 := by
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
  exact hdiff

end ChaosF.S7
