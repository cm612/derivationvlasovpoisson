module
public import ChaosF.Section7.Proofs.VelBridge
public import ChaosF.Section6.Proofs.PairCapFast
public import ChaosF.Gen.EnvVel

@[expose] public section
namespace ChaosF.S7
open Set S6 ChaosF.Proofs

/-- The score estimate holds on each translated fine-force support,
not just on the unshifted predicted path. -/
theorem signed_incr_score_support {F : Pred} {N : ℕ} (s : ℝ) (Z : Config N)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N)
    (hP : F.P.Ok) (i j : Fin N) (t : ℝ) (ht : t ∈ Icc s F.θ)
    (U : Pos) (hU : ‖U‖ ≤ scRf N)
    (hρ : scRho N ≤ scRf N) (hspace : 4*scRf N ≤ scBf N)
    (hvel : 2*Cf*scTau N ≤ scBf N)
    (hnear : ‖(F.dz s Z i j t).1+U‖ ≤ scRho N) :
    ‖F.coef s Z i j t‖  ≤  2*Cf*‖(F.rel s Z i j F.α).2‖ := by
  let w := ‖(F.rel s Z i j F.α).2‖
  let X := (F.rel s Z i j t).1
  let Y := (F.dz s Z i j t).1
  have hN : 0<(N:ℝ) := by exact_mod_cast (show 0<N by have := h.two; omega)
  have hb : 0<scBf N := Real.rpow_pos_of_pos hN _
  have hC := h.env.data.C_pos.le
  by_cases hw : scBf N ≤ w
  swap
  · have hω : F.P.ω (w/scBf N)=0 := hP.ω.2.2.1 _ (div_le_one_of_le₀ (le_of_not_ge hw) hb.le)
    change ‖F.P.ω (w/scBf N) • _‖ ≤ 2*Cf*w
    rw [hω,zero_smul,norm_zero]
    positivity
  have hY : ‖Y‖ ≤ 2*scRf N := by
    have hh := norm_sub_le (Y+U) U
    rw [add_sub_cancel_right] at hh
    exact hh.trans ((add_le_add (hnear.trans hρ) hU).trans_eq (by ring))
  have hX : ‖X‖ ≤ w := by
    have hh := norm_sub_le Y (Y-X)
    rw [sub_sub_cancel] at hh
    have hE : ‖Y-X‖ ≤ 2*scRf N := (cap_pred_rel_errors s Z P Bs T pad Cf cf h i j t ht).1
    exact hh.trans ((add_le_add hY hE).trans ((show 2*scRf N+2*scRf N ≤ scBf N by linarith).trans hw))
  have hJ : t ∈ Icc F.α F.θ := ⟨h.mem.1.trans ht.1,ht.2⟩
  have hV : ‖(F.rel s Z i j t).2‖ ≤ 2*w := by
    let v := (F.rel s Z i j F.α).2
    let y := (F.rel s Z i j t).2
    have hh := norm_add_le (y-v) v
    rw [sub_add_cancel] at hh
    exact hh.trans (by
      have h₀ : ‖y-v‖ ≤ 2*Cf*scTau N := cap_rel_vel_bound s Z P Bs T pad Cf cf h i j t hJ
      change ‖y-v‖+w ≤ 2*w
      linarith)
  have hp : ‖F.rel s Z i j t‖ ≤ 2*w := by
    rw [Prod.norm_def]
    exact max_le (hX.trans (by linarith [norm_nonneg ((F.rel s Z i j F.α).2)])) hV
  have hwin : t ∈ RepulsiveChaos.paddedWindow F.E.T pad :=
    ⟨by linarith [h.ok.start,h.mem.1,ht.1,h.env.data.pad_pos],by linarith [h.ok.stop,ht.2,h.env.data.pad_pos]⟩
  have hω := hP.ω.2.1 (w/scBf N)
  rw [F.coef_eq_vel]
  change ‖F.P.ω (w/scBf N) • (F.E.s t (F.path s Z i t)-F.E.s t (F.path s Z j t))‖ ≤ 2*Cf*w
  rw [norm_smul,Real.norm_of_nonneg hω.1]
  calc
    _  ≤  ‖F.E.s t (F.path s Z i t)-F.E.s t (F.path s Z j t)‖ :=
      mul_le_of_le_one_left (norm_nonneg _) hω.2
    _  ≤  Cf*‖F.rel s Z i j t‖ := h.env.vel.lip hwin _ _
    _  ≤  _ := (mul_le_mul_of_nonneg_left hp hC).trans_eq (by ring)

end ChaosF.S7
