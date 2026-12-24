module
public import ChaosF.Section6.Proofs.PairCapGeometry
public import RepulsiveChaos.Likelihood.ShellProof

@[expose] public section
namespace ChaosF.Proofs
open Set
open scoped RealInnerProductSpace
open ChaosF.S6
set_option backward.isDefEq.respectTransparency false

theorem cap_rel_vel_bound {F : Pred} {N : ℕ} (s : ℝ) (Z : Config N) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (i j : Fin N) :
    ∀ t ∈ Icc F.α F.θ,
      ‖(F.rel s Z i j t).2 - (F.rel s Z i j F.α).2‖ ≤ 2*Cf*scTau N := by
  have hp := h.env.data.pad_pos
  have hwin (t : ℝ) (ht : t ∈ Icc F.α F.θ) : t ∈ paddedWindow F.E.T pad :=
    ⟨by linarith [h.ok.start,ht.1],by linarith [h.ok.stop,ht.2]⟩
  let V := fun t => (F.rel s Z i j t).2
  let A := fun t => E F.E.f t (F.path s Z i t).1 - E F.E.f t (F.path s Z j t).1
  have hd (t : ℝ) (ht : t ∈ Icc F.α F.θ) : HasDerivAt V (A t) t :=
    ((ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt t (h.env.flow.deriv s (hwin s h.mem) t (hwin t ht) _)).sub
    ((ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt t (h.env.flow.deriv s (hwin s h.mem) t (hwin t ht) _))
  have he (t : ℝ) (ht : t ∈ Icc F.α F.θ) (x : Pos) : ‖E F.E.f t x‖ ≤ Cf := by
    have hh := h.env.data.field_score_derivatives t (hwin t ht) (x,0) 0 (by omega)
    simp only [norm_iteratedFDeriv_zero] at hh
    linarith [norm_nonneg (score F.E.f t (x,0))]
  have ha (t : ℝ) (ht : t ∈ Icc F.α F.θ) : ‖A t‖ ≤ 2*Cf :=
    (norm_sub_le _ _).trans (by linarith [he t ht (F.path s Z i t).1,he t ht (F.path s Z j t).1])
  intro t ht
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := V) (f' := A) (s := Icc F.α F.θ) (fun u hu => (hd u hu).hasDerivWithinAt)
      ha (convex_Icc F.α F.θ) ⟨le_rfl,h.ok.order⟩ ht
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht.1)] at hmv
  exact hmv.trans (mul_le_mul_of_nonneg_left (by linarith [ht.2,h.ok.length]) (by linarith [h.env.data.C_pos]))

theorem cap_pred_rel_errors {F : Pred} {N : ℕ} (s : ℝ) (Z : Config N) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (i j : Fin N) :
    ∀ t ∈ Icc s F.θ,
      ‖(F.dz s Z i j t).1 - (F.rel s Z i j t).1‖ ≤ 2*scRf N ∧
      ‖(F.dz s Z i j t).2 - (F.rel s Z i j t).2‖ ≤ 2*(scRf N/scTau N) := by
  intro t ht
  have hi := cap_corr_guard s Z P Bs T pad Cf cf h i j t ht
  have hj := cap_corr_guard s Z P Bs T pad Cf cf h j i t ht
  constructor
  · change ‖((F.pred s Z i j t).1 - (F.pred s Z j i t).1) - ((F.path s Z i t).1 - (F.path s Z j t).1)‖ ≤ _
    rw [show ((F.pred s Z i j t).1 - (F.pred s Z j i t).1) - ((F.path s Z i t).1 - (F.path s Z j t).1) =
      ((F.pred s Z i j t).1 - (F.path s Z i t).1) - ((F.pred s Z j i t).1 - (F.path s Z j t).1) by abel]
    exact (norm_sub_le _ _).trans (by linarith [hi.1,hj.1])
  · change ‖((F.pred s Z i j t).2 - (F.pred s Z j i t).2) - ((F.path s Z i t).2 - (F.path s Z j t).2)‖ ≤ _
    rw [show ((F.pred s Z i j t).2 - (F.pred s Z j i t).2) - ((F.path s Z i t).2 - (F.path s Z j t).2) =
      ((F.pred s Z i j t).2 - (F.path s Z i t).2) - ((F.pred s Z j i t).2 - (F.path s Z j t).2) by abel]
    exact (norm_sub_le _ _).trans (by linarith [hi.2,hj.2])

theorem cap_fast_projection {F : Pred} {N : ℕ} (s : ℝ) (Z : Config N) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (hP : F.P.Ok) (i j : Fin N)
    (hs : 2*Cf*scTau N+2*(scRf N/scTau N) ≤ scBf N/2)
    (hspace : 3*scRf N ≤ scBf N) (hrho : scRho N ≤ scRf N) :
    let v := (F.rel s Z i j F.α).2
    let w := ‖v‖
    scBf N < w →
    ∃ e : Pos, ‖e‖ = 1 ∧
      (∀ t ∈ Icc s F.θ, HasDerivAt (fun u => inner ℝ e (F.dz s Z i j u).1) (inner ℝ e (F.dz s Z i j t).2) t ∧
        w/2 ≤ inner ℝ e (F.dz s Z i j t).2) ∧
      ContinuousOn (fun t => inner ℝ e (F.dz s Z i j t).2) (Icc s F.θ) ∧
      (∀ t ∈ Icc s F.θ, ‖(F.dz s Z i j t).1‖ ≤ scRho N → ‖F.coef s Z i j t‖ ≤ 2*Cf*w) := by
  dsimp only
  let v := (F.rel s Z i j F.α).2
  let w := ‖v‖
  intro hw
  have hn0 : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N from lt_of_lt_of_le (by decide : 0 < 2) h.two)
  have hb : 0 < scBf N := Real.rpow_pos_of_pos hn0 _
  have hτ : 0 < scTau N := Real.rpow_pos_of_pos hn0 _
  have hR : 0 < scRf N := Real.rpow_pos_of_pos hn0 _
  have hw0 : 0 < w := hb.trans hw
  let e := w⁻¹ • v
  have he : ‖e‖ = 1 := by unfold e; rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hw0.le)]; exact inv_mul_cancel₀ hw0.ne'
  have hev : inner ℝ e v = w := by
    unfold e
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq]
    change w⁻¹*w^2 = w
    field_simp
  have hI (t : ℝ) (ht : t ∈ Icc s F.θ) : t ∈ Icc F.α F.θ := ⟨h.mem.1.trans ht.1,ht.2⟩
  have hvel (t : ℝ) (ht : t ∈ Icc s F.θ) : ‖(F.dz s Z i j t).2 - v‖ ≤ w/2 := by
    calc
      _ ≤ ‖(F.dz s Z i j t).2 - (F.rel s Z i j t).2‖ + ‖(F.rel s Z i j t).2-v‖ := by
        have hh := norm_add_le ((F.dz s Z i j t).2 - (F.rel s Z i j t).2) ((F.rel s Z i j t).2-v)
        rw [sub_add_sub_cancel] at hh
        exact hh
      _ ≤ 2*(scRf N/scTau N)+2*Cf*scTau N := add_le_add (cap_pred_rel_errors s Z P Bs T pad Cf cf h i j t ht).2
        (cap_rel_vel_bound s Z P Bs T pad Cf cf h i j t (hI t ht))
      _ ≤ w/2 := by linarith
  refine ⟨e,he,?_,?_,?_⟩
  · intro t ht
    have hder := (cap_pred_deriv s Z P Bs T pad Cf cf h i j t ht).sub (cap_pred_deriv s Z P Bs T pad Cf cf h j i t ht)
    refine ⟨(innerSL ℝ e).hasFDerivAt.comp_hasDerivAt t hder,?_⟩
    have hinner := abs_real_inner_le_norm e ((F.dz s Z i j t).2-v)
    rw [he,one_mul,inner_sub_right,hev] at hinner
    linarith [(abs_le.mp (hinner.trans (hvel t ht))).1]
  · have hp := h.env.data.pad_pos
    have hpc (i j : Fin N) : ContinuousOn (fun t => (F.pred s Z i j t).2) (Icc s F.θ) := by
      have hpath : ContinuousOn (fun t => (F.path s Z i t).2) (Icc s F.θ) :=
        (pi_path_cont s Z pad Cf cf h.env ⟨h.ok.start.trans h.mem.1,h.mem.2.trans h.ok.stop⟩ (h.ok.start.trans h.mem.1) h.ok.stop i).snd
      have hcorr : ContinuousOn (fun t => (F.corr s Z i j t).2) (Icc s F.θ) := by
        intro t ht
        exact (cap_corr_deriv s Z P Bs T pad Cf cf h i j t ⟨by linarith [h.ok.start,h.mem.1,ht.1],by linarith [h.ok.stop,ht.2]⟩).2.continuousAt.continuousWithinAt
      exact hpath.add ((show ContinuousOn (fun _ : ℝ => (F.den s Z i j)⁻¹) (Icc s F.θ) from continuousOn_const).smul hcorr)
    exact (innerSL ℝ e).continuous.comp_continuousOn ((hpc i j).sub (hpc j i))
  · intro t ht hd
    have hr := cap_pred_rel_errors s Z P Bs T pad Cf cf h i j t ht
    have hx : ‖(F.rel s Z i j t).1‖ ≤ w := by
      have hn := norm_sub_le (F.dz s Z i j t).1 ((F.dz s Z i j t).1 - (F.rel s Z i j t).1)
      rw [sub_sub_cancel] at hn
      linarith [hr.1]
    have hv : ‖(F.rel s Z i j t).2‖ ≤ 2*w := by
      have hn := norm_add_le ((F.rel s Z i j t).2-v) v
      rw [sub_add_cancel] at hn
      have hh := cap_rel_vel_bound s Z P Bs T pad Cf cf h i j t (hI t ht)
      linarith [show 0 ≤ scRf N / scTau N by positivity]
    have hphase : ‖F.rel s Z i j t‖ ≤ 2*w := by rw [Prod.norm_def]; exact max_le (by linarith) hv
    have hwin : t ∈ paddedWindow F.E.T pad := ⟨by linarith [h.ok.start,h.mem.1,ht.1,h.env.data.pad_pos],by linarith [h.ok.stop,ht.2,h.env.data.pad_pos]⟩
    have hω := hP.ω.2.1 (w/scBf N)
    unfold Pred.coef
    rw [norm_smul,Real.norm_of_nonneg hω.1]
    calc
      _ ≤ ‖score F.E.f t (F.path s Z i t) - score F.E.f t (F.path s Z j t)‖ :=
        mul_le_of_le_one_left (norm_nonneg _) hω.2
      _ ≤ Cf*‖F.rel s Z i j t‖ := RepulsiveChaos.shell_score_lip h.env.data.toRepulsive hwin _ _
      _ ≤ _ := by nlinarith [h.env.data.C_pos]
end ChaosF.Proofs
