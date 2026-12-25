module

public import ChaosF.Section6.Proofs.ProbeTime
public import Mathlib.Analysis.Calculus.MeanValue

/-! # Predictor motion under the independent position offsets -/

@[expose] public section

namespace ChaosF.Proofs

open S6 Set

theorem arr_probe_motion {F : Pred} {N : ℕ} (s : ℝ) (Zh : Config N) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N)
    (hexp : Real.exp (max 1 Cf * scTau N) ≤ 2)
    (hs : 2 * Cf * scTau N + 2 * (scRf N / scTau N) ≤ scBf N / 2)
    (hr : 16 * scRf N ≤ scBf N)
    (ξ : Fin N → Pos) (hξ : ∀ i, ‖ξ i‖ ≤ 1) (i j : Fin N)
    (hfast : scBf N / 2 ≤ ‖(F.rel s (shift Zh ξ) i j F.α).2‖) :
    scBf N / 4 ≤ ‖(F.rel s Zh i j F.α).2‖ ∧
    ∀ t ∈ Icc s F.θ, ∀ u ∈ Icc s F.θ,
      ‖(F.dz s (shift Zh ξ) i j t).1 - (F.dz s (shift Zh ξ) i j u).1‖ ≤
        4 * ‖(F.rel s Zh i j F.α).2‖ * |t - u| := by
  let Z := shift Zh ξ
  let v := (F.rel s Zh i j F.α).2
  let v' := (F.rel s Z i j F.α).2
  have hshift : ‖v' - v‖ ≤ 4 * scRf N :=
    (norm_snd_le _).trans (nc_shift_bound s P Bs T pad Cf cf h hexp Zh ξ hξ i j F.α
      ⟨le_rfl,h.mem.1.trans h.mem.2⟩)
  have hv : ‖v'‖ ≤ 4 * scRf N + ‖v‖ :=
    (sub_le_iff_le_add.mp ((norm_sub_norm_le _ _).trans hshift))
  have hw : scBf N / 4 ≤ ‖v‖ := by
    change scBf N / 2 ≤ ‖v'‖ at hfast
    linarith
  refine ⟨hw,?_⟩
  let y := fun u => (F.dz s Z i j u).1
  let dy := fun u => (F.dz s Z i j u).2
  have hy (u : ℝ) (hu : u ∈ Icc s F.θ) : HasDerivWithinAt y (dy u) (Icc s F.θ) u :=
    ((cap_pred_deriv s Z P Bs T pad Cf cf h i j u hu).sub
      (cap_pred_deriv s Z P Bs T pad Cf cf h j i u hu)).hasDerivWithinAt
  have hb (u : ℝ) (hu : u ∈ Icc s F.θ) : ‖dy u‖ ≤ 4 * ‖v‖ := by
    have h₁ : ‖dy u‖ - ‖(F.rel s Z i j u).2‖ ≤ 2 * (scRf N / scTau N) :=
      (norm_sub_norm_le _ _).trans (cap_pred_rel_errors s Z P Bs T pad Cf cf h i j u hu).2
    have h₂ : ‖(F.rel s Z i j u).2‖ - ‖v'‖ ≤ 2 * Cf * scTau N :=
      (norm_sub_norm_le _ _).trans
        (cap_rel_vel_bound s Z P Bs T pad Cf cf h i j u ⟨h.mem.1.trans hu.1,hu.2⟩)
    linarith only [h₁,h₂,hv,hr,hs,hw]
  intro t ht u hu
  exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hy hb (convex_Icc _ _) hu ht

end ChaosF.Proofs
