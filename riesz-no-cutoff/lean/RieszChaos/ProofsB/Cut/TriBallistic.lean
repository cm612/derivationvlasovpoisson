module

public import RieszChaos.ProofsB.Cut.TriGeometry
public import RieszChaos.ProofsB.S5.Sharp.SharpFreeReference
public import RieszChaos.ProofsB.S3.GoodRowDefs

@[expose] public section

namespace RieszChaos.ProofsB

open Set Filter
open scoped ContDiff Topology

/-- Use the sharp spatial derivative estimate on the phase segment joining
the two initial data. The free-flow error in position has separate
coefficients for initial separation and relative speed. -/
theorem cut_tri_independent_remainder {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hf : BaseProfile α T f)
    (hΦ : IsVlasovCharacteristicFamily α T f Φ) (hT : 0 ≤ T) :
    ∃ K ≥ 0, ∀ s ∈ Icc 0 T, ∀ u ∈ Icc (0 : ℝ) 1, ∀ z z' : Phase,
      ‖(position (independentPath Φ s u z) - position (independentPath Φ s u z')) -
        (position z - position z' + u • (velocity z - velocity z'))‖ ≤
        K * (u ^ 2 * ‖position z - position z'‖ + u ^ 3 * ‖velocity z - velocity z'‖) := by
  let L := vlasovFieldLipConst (α := α) (T := T) (f := f) hf
  have hL : 0 ≤ L := zero_le_one.trans (vlasovFieldLipConst_one_le hf)
  refine ⟨L * Real.exp (1 + L), by positivity, ?_⟩
  intro s hs u hu z z'
  let F := fun w : Phase => independentPath Φ s u w
  let A : Phase →L[ℝ] Pos := ContinuousLinearMap.fst ℝ Pos Pos +
    u • ContinuousLinearMap.snd ℝ Pos Pos
  let G := fun w : Phase => position (F w) - A w
  let w := z - z'
  let line := fun t : ℝ => z' + t • w
  have hFs : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have hFu : s + u ∈ profileTimeInterval T :=
    ⟨by linarith [hs.1, hu.1], by linarith [hs.2, hu.2]⟩
  have hF : ContDiff ℝ 1 F := by
    simpa [F, independentPath] using characteristic_shifted_contDiff hΦ hFu hFs
  let D := fun q : Phase => (ContinuousLinearMap.fst ℝ Pos Pos).comp (fderiv ℝ F q) - A
  have hD (q : Phase) : HasFDerivAt G (D q) q :=
    ((ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp q
      ((hF.differentiable (by simp) q).hasFDerivAt)).sub A.hasFDerivAt
  have hline (t : ℝ) : HasDerivAt line w t := by
    simpa only [line, id_eq, one_smul] using ((hasDerivAt_id t).smul_const w).const_add z'
  have hder (t : ℝ) (_ : t ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt (G ∘ line) (D (line t) w) (Icc 0 1) t :=
    ((hD (line t)).comp_hasDerivAt t (hline t)).hasDerivWithinAt
  have hbd (t : ℝ) (_ : t ∈ Icc (0 : ℝ) 1) :
      ‖D (line t) w‖ ≤ L * Real.exp (1 + L) *
        (u ^ 2 * ‖position z - position z'‖ + u ^ 3 * ‖velocity z - velocity z'‖) := by
    exact (S5Perturb.norm_fderiv_independentPath_sub_freeFlow_le_sharp hf hΦ hs hT hu
      (line t) w).1
  have hm := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hder hbd
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have he : G z - G z' = (position (F z) - position (F z')) -
      (position z - position z' + u • (velocity z - velocity z')) := by
    change (position (F z) - (position z + u • velocity z)) -
      (position (F z') - (position z' + u • velocity z')) = _
    rw [smul_sub]
    abel
  have h1 : line 1 = z := by simp [line, w]
  have h0 : line 0 = z' := by simp [line]
  simpa only [Function.comp_apply, h1, h0, he, sub_zero, norm_one, mul_one] using hm

/-- Absorb the initial separation in the sharp independent-flow error,
using only the relative-position deviation of the prediction. -/
theorem cut_tri_absorb_ballistic {Y W X Xpred : Pos} {K D R u h V : ℝ}
    (hK : 0 ≤ K) (hu : u ∈ Icc 0 h)
    (hsmall : K * h ^ 2 ≤ 1 / 2) (hV : ‖W‖ ≤ V)
    (herror : ‖X - (Y + u • W)‖ ≤ K * (u ^ 2 * ‖Y‖ + u ^ 3 * ‖W‖))
    (hpert : ‖X - Xpred‖ ≤ D * R) (henc : ‖Xpred‖ ≤ 2 * R) :
    ‖Y + u • W‖ ≤ 2 * (D + 2) * R + 4 * K * V * (u * h ^ 2) := by
  let Q := ‖Y + u • W‖
  have hu2 : u ^ 2 ≤ h ^ 2 := pow_le_pow_left₀ hu.1 hu.2 2
  have hQ : 0 ≤ Q := norm_nonneg _
  have hu0 : 0 ≤ u := hu.1
  have hV0 : 0 ≤ V := (norm_nonneg W).trans hV
  have hY : ‖Y‖ ≤ Q + u * ‖W‖ := by
    calc
      ‖Y‖ = ‖(Y + u • W) - u • W‖ := by rw [add_sub_cancel_right]
      _ ≤ Q + u * ‖W‖ := by
        simpa only [norm_smul, Real.norm_of_nonneg hu.1] using
          norm_sub_le (Y + u • W) (u • W)
  have hX : ‖X‖ ≤ (D + 2) * R := by
    calc
      ‖X‖ = ‖X - Xpred + Xpred‖ := by rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans ((add_le_add hpert henc).trans (by ring_nf; rfl))
  have hh : K * u ^ 2 ≤ 1 / 2 := (mul_le_mul_of_nonneg_left hu2 hK).trans hsmall
  have hU : K * (u ^ 2 * ‖Y‖ + u ^ 3 * ‖W‖) ≤ Q / 2 + 2 * K * V * (u * h ^ 2) := by
    calc
      _ ≤ K * (u ^ 2 * (Q + u * ‖W‖) + u ^ 3 * ‖W‖) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left hY (sq_nonneg u)) le_rfl) hK
      _ = (K * u ^ 2) * Q + (2 * K * (u * u ^ 2)) * ‖W‖ := by ring
      _ ≤ _ := by
        have hs := mul_le_mul_of_nonneg_right hh hQ
        have hv := mul_le_mul_of_nonneg_left hV
          (show 0 ≤ 2 * K * (u * u ^ 2) by positivity)
        have ht := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu2 hu.1)
          (show 0 ≤ 2 * K * V by positivity)
        nlinarith only [hs, hv, ht]
  have hq : Q ≤ ‖X‖ + ‖X - (Y + u • W)‖ := by
    calc
      Q = ‖X - (X - (Y + u • W))‖ := by rw [sub_sub_cancel]
      _ ≤ _ := norm_sub_le _ _
  linarith [herror.trans hU]


/-- The predicted encounter implies the ballistic constraint uniformly in
the start time. The position perturbation of the prediction is explicit
and is required only on the one-row good event. -/
theorem cut_tri_predicted_ballistic_conditional {α T : ℝ} {g : ℝ → Phase → ℝ}
    (flow : IndependentVlasovFlow α T g) (hg : BaseProfile α T g)
    (hΦ : IsVlasovCharacteristicFamily α T g flow.Φ) (hT : 0 ≤ T)
    {χ : ℝ → ℝ} {row : ScalesRow} (hrow : IsSignScaleRow row) (n : ℕ) {D : ℝ}
    (hD : 0 ≤ D) :
    let X := fun (N : ℕ) s u (i j : Fin N) (Z : Config N) =>
      position (independentPath flow.Φ s u (Z i)) -
        position (independentPath flow.Φ s u (Z j))
    let Xpred := fun (N : ℕ) s u (i j : Fin N) (Z : Config N) =>
      position (predictedPath α χ row flow.Φ n s N i j i u Z) -
        position (predictedPath α χ row flow.Φ n s N i j j u Z)
    (∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 T, ∀ u ∈ Icc 0 (signH row N),
      ∀ (i j : Fin N) (Z : Config N), i ≠ j →
        PredictionGoodRow 1 α T g χ row flow s N Z →
        ‖X N s u i j Z - Xpred N s u i j Z‖ ≤ D * signRstar row N) →
    ∃ C ≥ 0, ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 T, ∀ u ∈ Icc 0 (signH row N),
      ∀ (i j : Fin N) (Z : Config N), i ≠ j →
        PredictionGoodRow 1 α T g χ row flow s N Z →
        ‖Xpred N s u i j Z‖ ≤ 2 * signRstar row N →
        ∀ V : ℝ, ‖velocity (Z i) - velocity (Z j)‖ ≤ V →
          ‖position (Z i) - position (Z j) + u • (velocity (Z i) - velocity (Z j))‖ ≤
            C * (1 + V) * (signRstar row N + u * signH row N ^ 2) := by
  intro X Xpred hpert
  obtain ⟨K, hK, hrem⟩ := cut_tri_independent_remainder hg hΦ hT
  have hrowh : 0 < (row.h : ℝ) := by
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  have hlim : Tendsto (fun N : ℕ => signH row N) atTop (𝓝 0) := by
    simpa [signH, lengthScale, Function.comp_def] using
      (tendsto_rpow_neg_atTop hrowh).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlim' : Tendsto (fun N : ℕ => K * signH row N ^ 2) atTop (𝓝 0) := by
    simpa using (hlim.pow 2).const_mul K
  have hsmall := hlim'.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  refine ⟨2 * (D + 2) + 4 * K, by positivity, ?_⟩
  filter_upwards [hpert, hsmall, eventually_ge_atTop (1 : ℕ)] with N hpert hsmall hN
  intro s hs u hu i j Z hij hgood henc V hV
  have hv0 : 0 ≤ V := (norm_nonneg _).trans hV
  have hu0 : 0 ≤ u := hu.1
  have hR := (signRstar_pos row hN).le
  have hu1 : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1, hu.2.trans (signH_le_one hrow hN)⟩
  have hr := hrem s hs u hu1 (Z i) (Z j)
  have hab := cut_tri_absorb_ballistic hK hu hsmall hV hr
    (hpert s hs u hu i j Z hij hgood) henc
  refine hab.trans ?_
  have hA : 2 * (D + 2) ≤ (2 * (D + 2) + 4 * K) * (1 + V) := by
    nlinarith only [hK, mul_nonneg (show 0 ≤ 2 * (D + 2) + 4 * K by positivity) hv0]
  have hB : 4 * K * V ≤ (2 * (D + 2) + 4 * K) * (1 + V) := by
    nlinarith only [hD, hK, mul_nonneg (show 0 ≤ 2 * (D + 2) by positivity) hv0]
  let M := (2 * (D + 2) + 4 * K) * (1 + V)
  calc
    _ ≤ M * signRstar row N + M * (u * signH row N ^ 2) :=
      add_le_add (mul_le_mul_of_nonneg_right hA hR)
        (mul_le_mul_of_nonneg_right hB (by positivity))
    _ = _ := by dsimp [M]; ring

end RieszChaos.ProofsB
