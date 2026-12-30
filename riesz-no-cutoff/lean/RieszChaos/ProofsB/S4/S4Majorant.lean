module

public import RieszChaos.ProofsB.S4.S4Scales

/-!
# Persistence of the majorant in a scaled neighbourhood (`eq:links`, TeX 1432–1435)

If the actual relative path stays within a fixed small multiple of `b'` (in
the scaled coordinates `(X, hV)/b'`) of the independent relative path, then
the majorant `M^l = 1 + (B_l + |Y|)^{-3+d}` along the actual path is
comparable to the independent majorant with a fixed factor `9`.  The proof
uses the uniform Lipschitz bound `C h` for `B_l = predictionRadius` following
from the proved S1 bound `predictionRadius_fderiv_le`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff

namespace RieszChaos

lemma predictionRadius_lipschitz (row : ScalesRow) (hd : (row.d : ℝ) < 1)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval) (hlh : lval ≤ signH row N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ W W0 : Pos,
      ‖predictionRadius row N lval W - predictionRadius row N lval W0‖ ≤
        C * signH row N * ‖W - W0‖ := by
  obtain ⟨C, hC0, hC⟩ := predictionRadius_fderiv_le row hd hN hl hlh
  refine ⟨C, hC0, ?_⟩
  intro W W0
  have hθ : 0 < predictionTheta row N lval := predictionTheta_pos row hN hl
  have hcd : ContDiff ℝ (⊤ : ℕ∞) (predictionRadius row N lval) :=
    contDiff_predictionRadius row N lval hθ
  have hdiff : ∀ x : Pos, DifferentiableAt ℝ (predictionRadius row N lval) x :=
    fun x => hcd.differentiable (by simp) x
  have hbound : ∀ x : Pos, ‖fderiv ℝ (predictionRadius row N lval) x‖ ≤ C * signH row N := by
    intro x
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC0 (lengthScale_pos row.h hN).le) ?_
    intro v
    have h1 := hC x v
    have hθpos : 0 < predictionTheta row N lval := predictionTheta_pos row hN hl
    have hρpos : 0 < predictionRho row N lval x :=
      predictionRho_pos row N lval x hθpos
    have hratio := predictionRadius_div_predictionRho_le (row := row) hd hN hl hlh x
    have h2 : predictionRadius row N lval x * (predictionRho row N lval x)⁻¹ ≤ signH row N := by
      simpa [div_eq_mul_inv] using hratio
    calc ‖(fderiv ℝ (predictionRadius row N lval) x) v‖
        ≤ C * predictionRadius row N lval x * (predictionRho row N lval x)⁻¹ * ‖v‖ := h1
      _ = C * (predictionRadius row N lval x * (predictionRho row N lval x)⁻¹) * ‖v‖ := by ring
      _ ≤ C * signH row N * ‖v‖ := by gcongr
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le
    (f := predictionRadius row N lval) (C := C * signH row N) (s := Set.univ)
    (fun x _ => hdiff x) (fun x _ => hbound x) convex_univ (mem_univ W0) (mem_univ W)
  simpa using h

lemma predictionMScaled_scalePhase (row : ScalesRow) (N : ℕ) (lval b h : ℝ)
    (hb : b ≠ 0) (hh : h ≠ 0) (q : Phase) :
    predictionMScaled row N lval b h (scalePhase b h q) =
      predictionM row N lval q.1 q.2 := by
  unfold predictionMScaled predictionM scalePhase
  simp only
  have h1 : b • ((b⁻¹ : ℝ) • q.1) = q.1 := by
    rw [smul_smul, mul_inv_cancel₀ hb, one_smul]
  have h2 : ((b / h : ℝ)) • (((h / b : ℝ)) • q.2) = q.2 := by
    rw [smul_smul]
    have : (b / h : ℝ) * (h / b : ℝ) = 1 := by field_simp [hb, hh]
    rw [this, one_smul]
  rw [h1, h2]

lemma predictionMAt_eq_scaled_ind (row : ScalesRow) (N : ℕ) (lval : ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (s r : ℝ) (b h : ℝ)
    (hb : b ≠ 0) (hh : h ≠ 0) (w₀ : Phase × Phase) :
    predictionMAt row N lval Φ s r
        (unscalePhase b h w₀.1) (unscalePhase b h w₀.2) =
      predictionMScaled row N lval b h
        (scaledRelativePath b h
          (fun r z => independentPath Φ s r z)
          (fun r z => independentPath Φ s r z) r w₀) := by
  have hrel : scaledRelativePath b h
        (fun r z => independentPath Φ s r z)
        (fun r z => independentPath Φ s r z) r w₀ =
      scalePhase b h (independentRel Φ s r (unscalePhase b h w₀.1) (unscalePhase b h w₀.2)) := by
    unfold scaledRelativePath scaledPath independentRel independentPath
    rw [← scalePhase_sub]
  rw [hrel, predictionMScaled_scalePhase row N lval b h hb hh]
  rfl

/-- The neighbourhood persistence of `eq:good` used in `eq:links`: there is a
fixed `δ > 0` such that scaled-path closeness `≤ δ` on `[0,h]` implies
`MajorantComparable` with factor `9`. -/
theorem majorantComparable_of_close
    {α T : ℝ} {f : ℝ → Phase → ℝ} {row : ScalesRow} {lval : ℝ}
    {Φ : ℝ → ℝ → Phase → Phase}
    (hd : (row.d : ℝ) < 1) (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) (hl : 0 < lval) (hlh : lval ≤ signH row N)
    (hbsmall : signBPrime row N ≤ lval) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (γ₁ γ₂ : ℝ → Phase → Phase) (s : ℝ) (w₀ : Phase × Phase),
        (∀ r ∈ Set.Icc (0 : ℝ) (signH row N),
          ‖scaledRelativePath (signBPrime row N) (signH row N) γ₁ γ₂ r w₀ -
            scaledRelativePath (signBPrime row N) (signH row N)
              (fun r z => independentPath Φ s r z)
              (fun r z => independentPath Φ s r z) r w₀‖ ≤ δ) →
        MajorantComparable row N lval (signBPrime row N) (signH row N) 9 Φ γ₁ γ₂ s w₀ := by
  obtain ⟨C, hC0, hC⟩ := predictionRadius_lipschitz row hd hN hl hlh
  have hd0 : 0 ≤ (row.d : ℝ) := by
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  refine ⟨1 / (4 * (C + 1)), by positivity, ?_⟩
  intro γ₁ γ₂ s w₀ hclose
  unfold MajorantComparable
  intro r hr
  let b := signBPrime row N
  let h := signH row N
  have hbpos : 0 < b := signBPrime_pos' row hN
  have hhpos : 0 < h := signH_pos' row hN
  have hδpos : 0 < 1 / (4 * (C + 1)) := by positivity
  have hδle : 1 / (4 * (C + 1)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith [hC0]
  have hδquarter : 1 / (4 * (C + 1)) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [hC0]
  let relA := scaledRelativePath b h γ₁ γ₂ r w₀
  let relI := scaledRelativePath b h
    (fun r z => independentPath Φ s r z)
    (fun r z => independentPath Φ s r z) r w₀
  let Ya := b • relA.1
  let Wa := (b / h : ℝ) • relA.2
  let Yi := b • relI.1
  let Wi := (b / h : ℝ) • relI.2
  have hdiff := hclose r hr
  have hfst : ‖relA.1 - relI.1‖ ≤ ‖relA - relI‖ := by
    have h := le_max_left ‖(relA - relI).1‖ ‖(relA - relI).2‖
    rw [← Prod.norm_def] at h
    simpa using h
  have hsnd : ‖relA.2 - relI.2‖ ≤ ‖relA - relI‖ := by
    have h := le_max_right ‖(relA - relI).1‖ ‖(relA - relI).2‖
    rw [← Prod.norm_def] at h
    simpa using h
  have hYdiff : ‖Ya - Yi‖ ≤ b * (1 / (4 * (C + 1))) := by
    have hEq : Ya - Yi = b • (relA.1 - relI.1) := by
      simp [Ya, Yi, smul_sub]
    rw [hEq, norm_smul, Real.norm_eq_abs, abs_of_pos hbpos]
    calc b * ‖relA.1 - relI.1‖ ≤ b * ‖relA - relI‖ :=
          mul_le_mul_of_nonneg_left hfst hbpos.le
      _ ≤ b * (1 / (4 * (C + 1))) := mul_le_mul_of_nonneg_left hdiff hbpos.le
  have hWdiff : ‖Wa - Wi‖ ≤ (b / h) * (1 / (4 * (C + 1))) := by
    have hEq : Wa - Wi = (b / h : ℝ) • (relA.2 - relI.2) := by
      simp [Wa, Wi, smul_sub]
    rw [hEq, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hbpos hhpos)]
    calc (b / h) * ‖relA.2 - relI.2‖ ≤ (b / h) * ‖relA - relI‖ :=
          mul_le_mul_of_nonneg_left hsnd (div_nonneg hbpos.le hhpos.le)
      _ ≤ (b / h) * (1 / (4 * (C + 1))) :=
          mul_le_mul_of_nonneg_left hdiff (div_nonneg hbpos.le hhpos.le)
  have hBdiff : ‖predictionRadius row N lval Wa - predictionRadius row N lval Wi‖ ≤
      lval / 4 := by
    have h1 := hC Wa Wi
    have h2 : C * h * ‖Wa - Wi‖ ≤ C * h * ((b / h) * (1 / (4 * (C + 1)))) :=
      mul_le_mul_of_nonneg_left hWdiff (mul_nonneg hC0 hhpos.le)
    have h3 : C * h * ((b / h) * (1 / (4 * (C + 1)))) = C * b * (1 / (4 * (C + 1))) := by
      field_simp [hhpos.ne']
    have h4 : C * b * (1 / (4 * (C + 1))) ≤ lval / 4 := by
      have hbs : C * b * (1 / (4 * (C + 1))) ≤ C * lval * (1 / (4 * (C + 1))) := by
        gcongr
      have h5 : C * lval * (1 / (4 * (C + 1))) ≤ lval / 4 := by
        have hq : C / (4 * (C + 1)) ≤ 1 / 4 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith [hC0]
        calc C * lval * (1 / (4 * (C + 1))) = (C / (4 * (C + 1))) * lval := by
              field_simp [show (C + 1) ≠ 0 by positivity]
          _ ≤ (1 / 4) * lval := mul_le_mul_of_nonneg_right hq hl.le
          _ = lval / 4 := by ring
      exact hbs.trans h5
    calc ‖predictionRadius row N lval Wa - predictionRadius row N lval Wi‖
        ≤ C * h * ‖Wa - Wi‖ := h1
      _ ≤ C * h * ((b / h) * (1 / (4 * (C + 1)))) := h2
      _ = C * b * (1 / (4 * (C + 1))) := h3
      _ ≤ lval / 4 := h4
  have hYsmall : ‖Ya - Yi‖ ≤ lval / 4 := by
    refine hYdiff.trans ?_
    have hbδ : b * (1 / (4 * (C + 1))) ≤ lval * (1 / 4) := by
      have h1 : b * (1 / (4 * (C + 1))) ≤ lval * (1 / (4 * (C + 1))) :=
        mul_le_mul_of_nonneg_right hbsmall hδpos.le
      have h2 : (1 / (4 * (C + 1))) ≤ 1 / 4 := hδquarter
      have h3 : lval * (1 / (4 * (C + 1))) ≤ lval * (1 / 4) :=
        mul_le_mul_of_nonneg_left h2 hl.le
      exact h1.trans h3
    calc b * (1 / (4 * (C + 1))) ≤ lval * (1 / 4) := hbδ
      _ = lval / 4 := by ring
  have hWi_ge : lval ≤ predictionRadius row N lval Wi :=
    predictionRadius_ge_lval row hd hN hl hlh Wi
  have hWa_pos : 0 < predictionRadius row N lval Wa := predictionRadius_pos row hN hl Wa
  have hWi_pos : 0 < predictionRadius row N lval Wi := predictionRadius_pos row hN hl Wi
  have hbaseI_pos : 0 < predictionRadius row N lval Wi + ‖Yi‖ :=
    add_pos_of_pos_of_nonneg hWi_pos (norm_nonneg Yi)
  have hbaseA_pos : 0 < predictionRadius row N lval Wa + ‖Ya‖ :=
    add_pos_of_pos_of_nonneg hWa_pos (norm_nonneg Ya)
  have hnormdiff : |‖Ya‖ - ‖Yi‖| ≤ ‖Ya - Yi‖ := abs_norm_sub_norm_le Ya Yi
  have hbase_diff : |(predictionRadius row N lval Wa + ‖Ya‖) -
      (predictionRadius row N lval Wi + ‖Yi‖)| ≤ lval / 2 := by
    calc |(predictionRadius row N lval Wa + ‖Ya‖) -
          (predictionRadius row N lval Wi + ‖Yi‖)|
        = |(predictionRadius row N lval Wa - predictionRadius row N lval Wi) +
            (‖Ya‖ - ‖Yi‖)| := by congr 1; ring
      _ ≤ |predictionRadius row N lval Wa - predictionRadius row N lval Wi| +
            |‖Ya‖ - ‖Yi‖| := abs_add_le _ _
      _ ≤ lval / 4 + lval / 4 := add_le_add hBdiff (hnormdiff.trans hYsmall)
      _ = lval / 2 := by ring
  have hbaseA_ge : (predictionRadius row N lval Wi + ‖Yi‖) / 2 ≤
      predictionRadius row N lval Wa + ‖Ya‖ := by
    have h1 := (abs_le.mp hbase_diff).1
    have h2 : (predictionRadius row N lval Wi + ‖Yi‖) / 2 ≤
        (predictionRadius row N lval Wi + ‖Yi‖) - lval / 2 := by
      nlinarith [hWi_ge, norm_nonneg Yi]
    have h3 : (predictionRadius row N lval Wi + ‖Yi‖) - lval / 2 ≤
        predictionRadius row N lval Wa + ‖Ya‖ := by nlinarith [h1]
    exact h2.trans h3
  -- compare the two majorants
  have hpow : (predictionRadius row N lval Wa + ‖Ya‖) ^ (-3 + (row.d : ℝ)) ≤
      8 * (predictionRadius row N lval Wi + ‖Yi‖) ^ (-3 + (row.d : ℝ)) := by
    have hexp : (-3 + (row.d : ℝ)) ≤ 0 := by linarith
    have hneg_le : -(-3 + (row.d : ℝ)) ≤ 3 := by linarith
    have hstep1 := Real.rpow_le_rpow_of_nonpos
      (half_pos hbaseI_pos) hbaseA_ge hexp
    have hdiv : ((predictionRadius row N lval Wi + ‖Yi‖) / 2) ^ (-3 + (row.d : ℝ)) =
        (predictionRadius row N lval Wi + ‖Yi‖) ^ (-3 + (row.d : ℝ)) *
          (2 : ℝ) ^ (-(-3 + (row.d : ℝ))) := by
      rw [Real.div_rpow hbaseI_pos.le (by norm_num : (0:ℝ) ≤ 2)]
      rw [div_eq_mul_inv, ← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
    have h2pow : (2 : ℝ) ^ (-(-3 + (row.d : ℝ))) ≤ 8 := by
      have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hneg_le
      norm_num at h ⊢
      exact h
    have hbaseI_nn : 0 ≤ (predictionRadius row N lval Wi + ‖Yi‖) ^ (-3 + (row.d : ℝ)) :=
      Real.rpow_nonneg hbaseI_pos.le _
    calc (predictionRadius row N lval Wa + ‖Ya‖) ^ (-3 + (row.d : ℝ))
        ≤ ((predictionRadius row N lval Wi + ‖Yi‖) / 2) ^ (-3 + (row.d : ℝ)) := hstep1
      _ = (predictionRadius row N lval Wi + ‖Yi‖) ^ (-3 + (row.d : ℝ)) *
            (2 : ℝ) ^ (-(-3 + (row.d : ℝ))) := hdiv
      _ ≤ (predictionRadius row N lval Wi + ‖Yi‖) ^ (-3 + (row.d : ℝ)) * 8 :=
          mul_le_mul_of_nonneg_left h2pow hbaseI_nn
      _ = 8 * (predictionRadius row N lval Wi + ‖Yi‖) ^ (-3 + (row.d : ℝ)) := by ring
  have hM_ge_one_I : 1 ≤ predictionM row N lval Yi Wi :=
    predictionM_ge_one row hN hl Yi Wi
  have hfinal : predictionM row N lval Ya Wa ≤ 9 * predictionM row N lval Yi Wi := by
    have hMI : predictionM row N lval Yi Wi =
        1 + (predictionRadius row N lval Wi + ‖Yi‖) ^ (-3 + (row.d : ℝ)) := rfl
    have hMA : predictionM row N lval Ya Wa =
        1 + (predictionRadius row N lval Wa + ‖Ya‖) ^ (-3 + (row.d : ℝ)) := rfl
    have hI1 : 1 ≤ 1 + (predictionRadius row N lval Wi + ‖Yi‖) ^ (-3 + (row.d : ℝ)) := by
      rw [← hMI]; exact hM_ge_one_I
    rw [hMA, hMI]
    linarith [hpow, hI1]
  have hleft : predictionMScaled row N lval b h relA =
      predictionM row N lval Ya Wa := rfl
  have hright : predictionMAt row N lval Φ s r
      (unscalePhase b h w₀.1) (unscalePhase b h w₀.2) =
      predictionM row N lval Yi Wi := by
    have hid := predictionMAt_eq_scaled_ind row N lval Φ s r b h hbpos.ne' hhpos.ne' w₀
    rw [show scaledRelativePath b h
        (fun r z => independentPath Φ s r z)
        (fun r z => independentPath Φ s r z) r w₀ = relI from rfl] at hid
    rw [hid]
    rfl
  rw [hleft, hright]
  exact hfinal

end RieszChaos
