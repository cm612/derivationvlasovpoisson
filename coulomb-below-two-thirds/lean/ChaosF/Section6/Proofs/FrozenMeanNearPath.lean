module
public import ChaosF.Section6.Proofs.FrozenMeanActualModel

@[expose] public section
namespace ChaosF.S6
open Set MeasureTheory ChaosF.Proofs

/-- On the working interval the offset-to-position map is close to the
launch translation even in the two-point (not merely pointwise) norm. -/
theorem frozen_left_path_near_translation {F : Pred} {N : ℕ} (s : ℝ)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N)
    (hexp : Real.exp (max 1 Cf*scTau N) ≤ 2)
    (hR : 0<scRf N) (z : Phase) (t : ℝ) (ht : t∈Icc s F.θ) (x y : Pos) :
    ‖frozenLeftPath F (N:=N) s z t x-frozenLeftPath F (N:=N) s z t y
      +scRf N • (x-y)‖ ≤ 2*scRf N*scTau N*‖x-y‖ := by
  let r := scRf N
  let Z : Pos → Phase := fun a => (z.1-r • a,z.2)
  let U (u : ℝ) : Pos := (F.E.φ u s (Z x)).1-(F.E.φ u s (Z y)).1
  let V (u : ℝ) : Pos := (F.E.φ u s (Z x)).2-(F.E.φ u s (Z y)).2
  have hsW : s∈paddedWindow F.E.T pad :=
    ⟨by linarith [h.env.data.pad_pos,h.ok.start,h.mem.1],
      by linarith [h.env.data.pad_pos,h.ok.stop,h.mem.2]⟩
  have huW (u : ℝ) (hu : u∈Icc s t) : u∈paddedWindow F.E.T pad :=
    ⟨by linarith [h.env.data.pad_pos,h.ok.start,h.mem.1,hu.1],
      by linarith [h.env.data.pad_pos,h.ok.stop,ht.2,hu.2]⟩
  have hsT : s∈Icc 0 T :=
    ⟨h.ok.start.trans h.mem.1,by rw [←h.time]; exact h.mem.2.trans h.ok.stop⟩
  have huT (u : ℝ) (hu : u∈Icc s t) : u∈Icc 0 T :=
    ⟨hsT.1.trans hu.1,by rw [←h.time]; exact hu.2.trans (ht.2.trans h.ok.stop)⟩
  have hD (u : ℝ) (hu : u∈Icc s t) : HasDerivAt U (V u) u := by
    have hx := (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt u
      (h.env.flow.deriv s hsW u (huW u hu) (Z x))
    have hy := (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt u
      (h.env.flow.deriv s hsW u (huW u hu) (Z y))
    exact hx.sub hy
  have hZ : ‖Z x-Z y‖=r*‖x-y‖ := by
    rw [Prod.norm_def]
    change max ‖(z.1-r • x)-(z.1-r • y)‖ ‖z.2-z.2‖ = _
    rw [show (z.1-r • x)-(z.1-r • y) = -(r • (x-y)) by rw [smul_sub]; abel,
      sub_self,norm_zero,max_eq_left (norm_nonneg _),norm_neg,norm_smul,Real.norm_of_nonneg hR.le]
  have hlen : t-s ≤ scTau N := by linarith [ht.2,h.mem.1,h.ok.length]
  have hV (u : ℝ) (hu : u∈Icc s t) : ‖V u‖≤2*r*‖x-y‖ := by
    have hprop := nc_phase_propagation T pad Cf cf F.E h.env h.time s u hsT (huT u hu) (Z x) (Z y)
    have htime : |u-s| ≤ scTau N := by rw [abs_of_nonneg (sub_nonneg.mpr hu.1)]; linarith [hu.2]
    have he := (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htime
      (by positivity : 0 ≤ max 1 Cf))).trans hexp
    rw [hZ] at hprop
    exact (norm_snd_le (F.E.φ u s (Z x)-F.E.φ u s (Z y))).trans
      (hprop.trans ((mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (by ring)))
  have hu0 : U s = -(r • (x-y)) := by
    unfold U
    rw [h.env.flow.self s hsW,h.env.flow.self s hsW]
    change (z.1-r • x)-(z.1-r • y) = _
    rw [smul_sub]
    abel
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := U) (f' := V) (s := Icc s t) (fun u hu => (hD u hu).hasDerivWithinAt)
      hV (convex_Icc s t) ⟨le_rfl,ht.1⟩ ⟨ht.1,le_rfl⟩
  rw [hu0,sub_neg_eq_add,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht.1)] at hmv
  exact hmv.trans ((mul_le_mul_of_nonneg_left hlen (by positivity)).trans_eq (by ring))

end ChaosF.S6
