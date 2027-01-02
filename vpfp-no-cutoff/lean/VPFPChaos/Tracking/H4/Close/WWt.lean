module

public import VPFPChaos.Tracking.H4.Close.WBr1
public import VPFPChaos.Tracking.H4.Close.WLam
public import VPFPChaos.Tracking.H4.Close.WG2

/-!
# H4 weight: joint smoothness of the regularised weight

The map `(s, z) ↦ w(s, z) = exp(q λ(s) 𝔥_R(z)) 𝒲(z)` is jointly `C^∞`, hence `C²`.
The interaction energy `𝔥_R` is smooth because `g_R` is smooth, and `𝒲` is a finite
product of smooth positive factors.

Main declarations: `trkH4w_HG_contDiff`, `trkH4w_Wcal_contDiff`, `trkH4w_wR_contDiff`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H4.Close

open CoulombCutoff MeasureTheory Set
open VPFPChaos.Tracking.Interface

/-- The energy `∑|v_i|² + c ∑_{i<j} G(x_i - x_j)` is smooth in the configuration. -/
lemma trkH4w_HG_contDiff {G : Pos → ℝ} (hG : ContDiff ℝ (⊤ : ℕ∞) G) (c : ℝ) {n : ℕ} :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : Fin n → Phase => trkH4w_HG G c z) := by
  unfold trkH4w_HG
  have hx : ∀ i : Fin n, ContDiff ℝ (⊤ : ℕ∞) (fun z : Fin n → Phase => (z i).1) := fun i =>
    contDiff_fst.comp (contDiff_pi.1 contDiff_id i)
  have hv : ∀ i : Fin n, ContDiff ℝ (⊤ : ℕ∞) (fun z : Fin n → Phase => (z i).2) := fun i =>
    contDiff_snd.comp (contDiff_pi.1 contDiff_id i)
  refine ContDiff.add ?_ (contDiff_const.mul ?_)
  · refine ContDiff.sum fun i _ => ?_
    exact (contDiff_norm_sq ℝ).comp (hv i)
  · refine ContDiff.sum fun i _ => ContDiff.sum fun j _ => ?_
    by_cases h : i < j
    · simp only [h, if_true]
      exact hG.comp ((hx i).sub (hx j))
    · simp only [h, if_false]
      exact contDiff_const

/-- The product weight `𝒲_n` is smooth and positive in the configuration. -/
lemma trkH4w_Wcal_contDiff (m : ℝ) (q n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : Fin n → Phase => trkH4_Wcal m q n z) := by
  unfold trkH4_Wcal
  have hfac : ∀ i : Fin n, ContDiff ℝ (⊤ : ℕ∞)
      (fun z : Fin n → Phase => (1 + ‖(z i).1‖ ^ 2) ^ (m * ((q : ℝ) - 1) / 2)) := by
    intro i
    have hx : ContDiff ℝ (⊤ : ℕ∞) (fun z : Fin n → Phase => (z i).1) :=
      contDiff_fst.comp (contDiff_pi.1 contDiff_id i)
    have hb : ContDiff ℝ (⊤ : ℕ∞) (fun z : Fin n → Phase => 1 + ‖(z i).1‖ ^ 2) :=
      contDiff_const.add ((contDiff_norm_sq ℝ).comp hx)
    have hc : ContDiff ℝ (⊤ : ℕ∞) (fun _ : Fin n → Phase => m * ((q : ℝ) - 1) / 2) :=
      contDiff_const
    exact hb.rpow hc fun z => by positivity
  convert contDiff_prod' (𝕜 := ℝ) (𝔸' := ℝ) (t := Finset.univ) (fun i _ => hfac i) using 1
  funext z
  simp [Finset.prod_apply]

/-- The weight `w(s, z) = exp(q λ(s) 𝔥_R(z)) 𝒲(z)` is jointly `C^∞` in `(s, z)`. -/
lemma trkH4w_wR_contDiff (φ : Pos → ℝ) (hφ : trkH4_Mollifier φ) (m : ℝ) (N : ℕ) (hN : 2 ≤ N)
    (q : ℕ) (lam0 : ℝ) (hl : 0 < lam0) (n : ℕ) :
    ContDiff ℝ 2 (fun p : ℝ × (Fin n → Phase) => trkH4c_wR φ m N q n lam0 p.1 p.2) := by
  have hG : ContDiff ℝ (⊤ : ℕ∞) (trkH4c_gR φ N) := trkH4w_gR_contDiff hφ hN
  have hH := trkH4w_HG_contDiff hG (2 / (N : ℝ)) (n := n)
  have hL : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => trkH4c_lamExt lam0 s) :=
    trkH4w_lam_contDiff hl
  have hW := trkH4w_Wcal_contDiff m q n
  have hprod : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin n → Phase) =>
      ((q : ℝ) * trkH4c_lamExt lam0 p.1) * trkH4w_HG (trkH4c_gR φ N) (2 / (N : ℝ)) p.2) :=
    (contDiff_const.mul (hL.comp contDiff_fst)).mul (hH.comp contDiff_snd)
  have hfun : (fun p : ℝ × (Fin n → Phase) => trkH4c_wR φ m N q n lam0 p.1 p.2)
      = fun p => Real.exp (((q : ℝ) * trkH4c_lamExt lam0 p.1)
          * trkH4w_HG (trkH4c_gR φ N) (2 / (N : ℝ)) p.2) * trkH4_Wcal m q n p.2 := by
    funext p
    rw [trkH4w_wR_eq]
  rw [hfun]
  exact ((hprod.exp).mul (hW.comp contDiff_snd)).of_le (by simp)

end VPFPChaos.Tracking.H4.Close
