module

public import ChaosF.Section6.Proofs.CoarseRelativeVelocity

@[expose] public section

namespace ChaosF.Proofs
open Set S6
set_option backward.isDefEq.respectTransparency false

/-- A visit at radius below the initial relative speed times the forecast length
keeps the relative velocity within a quarter of that initial speed. -/
theorem pth_mult_velocity {N : ℕ} (F : Pred) (s : ℝ) (X : Config N) (P : Prof)
    (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N)
    (hτ : 0 < scTau N) (hsmall : Cf * scTau N ^ 2 ≤ 1 / 16)
    (i k : Fin N) (t : ℝ) (ht : t ∈ Icc F.α F.θ)
    (y : ℝ) (hy : ‖(F.rel s X i k t).1‖ ≤ y)
    (hu : y / scTau N ≤ ‖(F.rel s X i k F.α).2‖) :
    ∀ u ∈ Icc F.α F.θ,
      HasDerivWithinAt (fun v => (F.rel s X i k v).1) (F.rel s X i k u).2 (Icc F.α F.θ) u ∧
      ‖(F.rel s X i k u).2 - (F.rel s X i k F.α).2‖ ≤ ‖(F.rel s X i k F.α).2‖ / 4 := by
  let J := Icc F.α F.θ
  let x := fun u => (F.rel s X i k u).1
  let v := fun u => (F.rel s X i k u).2
  let acc := fun u => ChaosF.E F.E.f u (F.path s X i u).1 -
    ChaosF.E F.E.f u (F.path s X k u).1
  let τ := F.θ - F.α
  let V := ‖v F.α‖
  have hV : 0 ≤ V := norm_nonneg _
  have hCf : 0 ≤ Cf := h.env.data.C_pos.le
  have hwin : J ⊆ paddedWindow F.E.T pad := by
    intro u hu'
    exact ⟨by linarith [hu'.1, h.ok.start, h.env.data.pad_pos],
      by linarith [hu'.2, h.ok.stop, h.env.data.pad_pos]⟩
  have hx (u : ℝ) (hu' : u ∈ J) : HasDerivAt x (v u) u := by
    change HasDerivAt (fun t => (F.E.φ t s (X i)).1 - (F.E.φ t s (X k)).1)
      ((F.E.φ u s (X i)).2 - (F.E.φ u s (X k)).2) u
    exact ((ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt u
        (h.env.flow.deriv s (hwin h.mem) u (hwin hu') (X i))).sub
      ((ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt u
        (h.env.flow.deriv s (hwin h.mem) u (hwin hu') (X k)))
  have hv (u : ℝ) (hu' : u ∈ J) : HasDerivAt v (acc u) u := by
    change HasDerivAt (fun t => (F.E.φ t s (X i)).2 - (F.E.φ t s (X k)).2)
      (ChaosF.E F.E.f u (F.E.φ u s (X i)).1 - ChaosF.E F.E.f u (F.E.φ u s (X k)).1) u
    exact ((ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt u
        (h.env.flow.deriv s (hwin h.mem) u (hwin hu') (X i))).sub
      ((ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt u
        (h.env.flow.deriv s (hwin h.mem) u (hwin hu') (X k)))
  have ha (u : ℝ) (hu' : u ∈ J) : ‖acc u‖ ≤ Cf * ‖x u‖ :=
    sp_E_lip F.E.T pad Cf cf F.E.f h.env.data u (hwin hu') _ _
  intro u hu'
  refine ⟨(hx u hu').hasDerivWithinAt, ?_⟩
  by_cases hτ₀ : 0 < τ
  · have hJ : Icc F.α (F.α + τ) = J := by
      dsimp only [τ, J]
      rw [add_sub_cancel]
    have hτ' : τ ≤ scTau N := h.ok.length
    have hCτ : Cf * τ ^ 2 ≤ 1 / 8 :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hτ₀.le hτ' _) hCf).trans
        (hsmall.trans (by norm_num))
    have hvel := coarse_visit_velocity F.α τ y Cf hτ₀ ((norm_nonneg _).trans hy) hCf hCτ
      x v acc (by rwa [hJ]) (by rwa [hJ]) (by rwa [hJ]) t (by rwa [hJ]) hy u (by rwa [hJ])
    have hy' : y ≤ scTau N * V := by
      exact ((div_le_iff₀ hτ).mp hu).trans_eq (mul_comm _ _)
    change ‖v u - v F.α‖ ≤ V / 4
    calc
      _ ≤ 2 * Cf * τ * (y + τ * V) := hvel
      _ ≤ 2 * Cf * scTau N * (scTau N * V + scTau N * V) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hτ' (by positivity))
          (add_le_add hy' (mul_le_mul_of_nonneg_right hτ' hV))
          (add_nonneg ((norm_nonneg _).trans hy) (mul_nonneg hτ₀.le hV)) (by positivity)
      _ = (Cf * scTau N ^ 2) * (4 * V) := by ring
      _ ≤ (1 / 16 : ℝ) * (4 * V) := mul_le_mul_of_nonneg_right hsmall (by positivity)
      _ = _ := by ring
  · have he : u = F.α := by linarith [hu'.1, hu'.2]
    rw [he, sub_self, norm_zero]
    positivity

end ChaosF.Proofs
