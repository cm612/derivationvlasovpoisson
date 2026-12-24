module

public import ChaosF.Section6.Proofs.PairCapFast
public import ChaosF.Section6.Proofs.NotCandidate

@[expose] public section

namespace ChaosF.S6

open Set ChaosF.Proofs

theorem frozen_coef_uniform {F : Pred} {N : ℕ} (s : ℝ) (Z : Config N)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ)
    (h : F.Setup s P Bs T pad Cf cf N) (hP : F.P.Ok) (i j : Fin N)
    (t : ℝ) (ht : t ∈ Icc s F.θ) :
    ‖F.coef s Z i j t‖ ≤ 2*Cf := by
  have hw : t ∈ paddedWindow F.E.T pad :=
    ⟨by linarith [ht.1,h.mem.1,h.ok.start,h.env.data.pad_pos],
      by linarith [ht.2,h.ok.stop,h.env.data.pad_pos]⟩
  have hg (k : Fin N) : ‖score F.E.f t (F.path s Z k t)‖ ≤ Cf := by
    have hh := h.env.data.field_score_derivatives t hw (F.path s Z k t) 0 (by omega)
    simp only [norm_iteratedFDeriv_zero] at hh
    linarith [norm_nonneg (E F.E.f t (F.path s Z k t).1)]
  unfold Pred.coef
  rw [norm_smul,Real.norm_of_nonneg (hP.ω.2.1 _).1]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hP.ω.2.1 _).2).trans
    ((norm_sub_le _ _).trans (by linarith [hg i,hg j]))

/-- The relevant scored integrand saturates at speed one. A shell probe
weighted by speed can therefore be paired with the saturated coarse weight
without any logarithmic bound on individual velocities. -/
theorem frozen_fast_coef {F : Pred} {N : ℕ} (s : ℝ) (Z : Config N)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ)
    (h : F.Setup s P Bs T pad Cf cf N) (hP : F.P.Ok) (i j : Fin N)
    (t : ℝ) (ht : t ∈ Icc s F.θ) (w : ℝ)
    (hw : ‖F.coef s Z i j t‖ ≤ 2*Cf*w) :
    ‖F.coef s Z i j t‖ ≤ 2*Cf*min 1 w := by
  rw [mul_min_of_nonneg _ _ (by linarith [h.env.data.C_pos]),mul_one]
  exact le_min (frozen_coef_uniform s Z P Bs T pad Cf cf h hP i j t ht) hw

end ChaosF.S6
