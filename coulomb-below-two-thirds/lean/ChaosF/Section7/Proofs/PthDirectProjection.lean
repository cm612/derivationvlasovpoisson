module

public import ChaosF.Section6.Proofs.PairCapFast
public import ChaosF.Section6.Proofs.GuardIntegrals

/-! # A monotone projection of the directly compared relative path -/

@[expose] public section

namespace ChaosF.Proofs

open S6 Set

theorem pth_direct_projection {N : ℕ} (F : Pred) (s : ℝ) (Z : Config N) (P : Prof)
    (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (i j : Fin N)
    (hs : 2 * Cf * scTau N ≤ scBf N / 4)
    (hw : scBf N / 2 ≤ ‖(F.rel s Z i j F.α).2‖) :
    ∃ e : Pos, ‖e‖ = 1 ∧ ∃ g : ℝ → ℝ, ContinuousOn g (Icc F.α F.θ) ∧
      ∀ u ∈ Icc F.α F.θ, HasDerivAt (fun v => inner ℝ e (F.rel s Z i j v).1) (g u) u ∧
        ‖(F.rel s Z i j F.α).2‖ / 2 ≤ g u := by
  let v := (F.rel s Z i j F.α).2
  let w := ‖v‖
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N from lt_of_lt_of_le (by decide : 0 < 2) h.two)
  have hB : 0 < scBf N := Real.rpow_pos_of_pos hn _
  have hw₀ : 0 < w := (half_pos hB).trans_le hw
  let e := w⁻¹ • v
  have he : ‖e‖ = 1 := by
    unfold e
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw₀.le)]
    exact inv_mul_cancel₀ hw₀.ne'
  have hev : inner ℝ e v = w := by
    unfold e
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    change w⁻¹ * w ^ 2 = w
    field_simp
  let g := fun u => inner ℝ e (F.rel s Z i j u).2
  have hc : ContinuousOn g (Icc F.α F.θ) :=
    (innerSL ℝ e).continuous.comp_continuousOn (guard_rel_cont s Z P Bs T pad Cf cf h i j).snd
  have hwin (u : ℝ) (hu : u ∈ Icc F.α F.θ) : u ∈ paddedWindow F.E.T pad :=
    ⟨by linarith [h.ok.start, hu.1, h.env.data.pad_pos],
      by linarith [h.ok.stop, hu.2, h.env.data.pad_pos]⟩
  refine ⟨e, he, g, hc, ?_⟩
  intro u hu
  have hder (i : Fin N) :
      HasDerivAt (fun t => (F.path s Z i t).1) (F.path s Z i u).2 u :=
    (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt u
      (h.env.flow.deriv s (hwin s h.mem) u (hwin u hu) (Z i))
  refine ⟨(innerSL ℝ e).hasFDerivAt.comp_hasDerivAt u ((hder i).sub (hder j)), ?_⟩
  have hvel : ‖(F.rel s Z i j u).2 - v‖ ≤ w / 2 := by
    refine (cap_rel_vel_bound s Z P Bs T pad Cf cf h i j u hu).trans ?_
    change scBf N / 2 ≤ w at hw
    linarith
  have hinner := abs_real_inner_le_norm e ((F.rel s Z i j u).2 - v)
  rw [he, one_mul, inner_sub_right, hev] at hinner
  change w / 2 ≤ g u
  unfold g
  linarith [(abs_le.mp (hinner.trans hvel)).1]

end ChaosF.Proofs
