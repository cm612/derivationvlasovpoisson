module
public import ChaosF.Section6.Proofs.NotCandidate

@[expose] public section
namespace ChaosF.S7
open Set ChaosF.Proofs S6

/-- Equal launch velocities give a second-order error when replacing
the reference relative path by its launch translation. This works
on both sides of the launch time. -/
theorem signed_incr_launch_translation {F : Pred} {N : ℕ} (s t : ℝ)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N)
    (hexp : Real.exp (max 1 Cf*scTau N) ≤ 2) (ht : t ∈ Icc F.α F.θ)
    (z : Phase) (d : Pos) :
    ‖(F.E.φ t s (z.1+d,z.2)).1-(F.E.φ t s z).1-d‖  ≤  2*Cf*‖d‖*|t-s|^2 := by
  let za : Phase := (z.1+d,z.2)
  let Δ := fun u => F.E.φ u s za-F.E.φ u s z
  let X := fun u => (Δ u).1
  let V := fun u => (Δ u).2
  let J := uIcc s t
  let M := 2*Cf*‖d‖
  have hM : 0 ≤ M := by have := h.env.data.C_pos; unfold M; positivity
  have hJ : J⊆Icc F.α F.θ := uIcc_subset_Icc h.mem ht
  have hWin (u : ℝ) (hu : u ∈ Icc F.α F.θ) : u ∈ RepulsiveChaos.paddedWindow F.E.T pad :=
    ⟨by linarith [hu.1,h.ok.start,h.env.data.pad_pos],by linarith [hu.2,h.ok.stop,h.env.data.pad_pos]⟩
  have hT (u : ℝ) (hu : u ∈ Icc F.α F.θ) : u ∈ Icc 0 T :=
    ⟨h.ok.start.trans hu.1,by rw [←h.time]; exact hu.2.trans h.ok.stop⟩
  have hDur (u : ℝ) (hu : u ∈ J) : |u-s| ≤ |t-s| := by
    change u ∈ uIcc s t at hu
    rcases le_total s t with ha|ha
    · rw [uIcc_of_le ha] at hu
      rw [abs_of_nonneg (sub_nonneg.mpr hu.1),abs_of_nonneg (sub_nonneg.mpr ha)]
      linarith [hu.2]
    · rw [uIcc_comm,uIcc_of_le ha] at hu
      rw [abs_of_nonpos (sub_nonpos.mpr hu.2),abs_of_nonpos (sub_nonpos.mpr ha)]
      linarith [hu.1]
  have hLen : |t-s| ≤ scTau N := abs_le.mpr
    ⟨by linarith [ht.1,h.mem.2,h.ok.length],by linarith [ht.2,h.mem.1,h.ok.length]⟩
  have hza : ‖za-z‖=‖d‖ := by
    rw [Prod.norm_def]
    simp [za,max_eq_left (norm_nonneg d)]
  have hΔ (u : ℝ) (hu : u ∈ J) : ‖Δ u‖ ≤ 2*‖d‖ := by
    have hh := nc_phase_propagation T pad Cf cf F.E h.env h.time s u (hT s h.mem)
      (hT u (hJ hu)) za z
    have hE := (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ((hDur u hu).trans hLen)
      (by positivity : 0 ≤ max 1 Cf))).trans hexp
    rw [hza] at hh
    exact hh.trans ((mul_le_mul_of_nonneg_left hE (norm_nonneg _)).trans_eq (mul_comm _ _))
  have hder (u : ℝ) (hu : u ∈ J) :=
    (h.env.flow.deriv s (hWin s h.mem) u (hWin u (hJ hu)) za).sub
      (h.env.flow.deriv s (hWin s h.mem) u (hWin u (hJ hu)) z)
  let E := fun u => ChaosF.E F.E.f u (F.E.φ u s za).1-ChaosF.E F.E.f u (F.E.φ u s z).1
  have hXd (u : ℝ) (hu : u ∈ J) : HasDerivAt X (V u) u :=
    (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt u (hder u hu)
  have hVd (u : ℝ) (hu : u ∈ J) : HasDerivAt V (E u) u :=
    (ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt u (hder u hu)
  have hb (u : ℝ) (hu : u ∈ J) : ‖E u‖ ≤ M := by
    have hc := h.env.data.C_pos.le
    exact (sp_E_lip F.E.T pad Cf cf F.E.f h.env.data u (hWin u (hJ hu)) _ _).trans
      ((mul_le_mul_of_nonneg_left ((norm_fst_le (Δ u)).trans (hΔ u hu)) hc).trans_eq (by unfold M; ring))
  have h₀ : Δ s=(d,0) := by
    unfold Δ
    rw [h.env.flow.self s (hWin s h.mem),h.env.flow.self s (hWin s h.mem)]
    ext <;> simp [za]
  have hVs : V s=0 := congrArg Prod.snd h₀
  have hXs : X s=d := congrArg Prod.fst h₀
  have hV (u : ℝ) (hu : u ∈ J) : ‖V u‖ ≤ M*|t-s| := by
    have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f:=V) (f':=E) (s:=J) (fun u hu => (hVd u hu).hasDerivWithinAt) hb
      (convex_uIcc s t) left_mem_uIcc hu
    rw [hVs,sub_zero,Real.norm_eq_abs] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (hDur u hu) hM)
  have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=X) (f':=V) (s:=J) (fun u hu => (hXd u hu).hasDerivWithinAt) hV
      (convex_uIcc s t) left_mem_uIcc right_mem_uIcc
  rw [hXs,Real.norm_eq_abs] at hh
  exact hh.trans_eq (by unfold M; ring)

end ChaosF.S7
