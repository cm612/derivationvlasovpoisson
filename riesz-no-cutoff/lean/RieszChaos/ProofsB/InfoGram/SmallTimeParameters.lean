module

public import RieszChaos.ProofsB.InfoGram.OscillatoryInformation
public import RieszChaos.ProofsB.InfoData.PerturbInterface

/-! # Adapting the short-time sharp velocity-score bound to the grid estimate -/

@[expose] public section
namespace RieszChaos
open Set

/-- Normalize W1's exact oscillatory score error before selecting the
frequency. The normalized error has separate O(1/L) and O(τ) terms. -/
theorem infoGram_normalize_score_error {f : ℝ → Phase → ℝ} {L τ K t : ℝ}
    (hL : 0<L) (q : Phase)
    (h : ‖velocityScore f t q -
      (L*Real.cos (L*(velocity q) 0)) • EuclideanSpace.single (0:Fin 3) 1‖ ≤
        K*(1+τ*L)) :
    ‖L⁻¹ • velocityScore f t q-Real.cos (L*q.2 0) • infoGram_axis‖ ≤ K*(L⁻¹+τ) := by
  have he : L⁻¹ • ((L*Real.cos (L*(velocity q) 0)) • EuclideanSpace.single (0:Fin 3) (1:ℝ)) =
      Real.cos (L*q.2 0) • infoGram_axis := by
    rw [smul_smul,← mul_assoc,inv_mul_cancel₀ hL.ne',one_mul]
    rfl
  rw [← he,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hL)]
  refine (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hL.le)).trans_eq ?_
  field_simp
  <;> ring

/-- All three encounter smallness conditions follow at time τ/L and
remain valid when the frequency is increased for the finite theorem. -/
theorem infoGram_choose_small_time (θ K CE δ : ℝ) (hθ : 0<θ)
    (hK : 0≤K) (hCE : 0≤CE) (hδ : 0≤δ) :
    ∃ τ₀ L₀ : ℝ, 0<τ₀ ∧ 1≤L₀ ∧ ∀ τ L t : ℝ,
      0<τ → τ≤τ₀ → L₀≤L → t ∈ Icc 0 (τ/L) →
        let E := K*(L⁻¹+τ)
        2*(δ+CE)*t≤θ ∧ 2*E+2*L*(CE+δ)*t≤θ ∧
          2*(1+E)*CE*t^2≤1/64 := by
  let B := 1+K+CE+δ
  have hB : 1≤B := by dsimp [B]; linarith only [hK,hCE,hδ]
  have hB₀ : 0<B := zero_lt_one.trans_le hB
  let τ₀ := min θ 1/(64*B)
  have hτ₀ : 0<τ₀ := by dsimp [τ₀]; exact div_pos (lt_min hθ zero_lt_one) (by positivity)
  have hτB : B*τ₀≤min θ 1/64 := by
    change B*(min θ 1/(64*B))≤min θ 1/64
    apply le_of_eq
    field_simp
    <;> ring
  have hτ1 : τ₀≤1/64 :=
    (le_mul_of_one_le_left hτ₀.le hB).trans (hτB.trans (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)))
  have hL₀ : 1≤τ₀⁻¹ := by
    rw [← one_div,le_div_iff₀ hτ₀,one_mul]
    linarith only [hτ1]
  refine ⟨τ₀,τ₀⁻¹,hτ₀,hL₀,?_⟩
  intro τ L t hτ hτle hL ht
  have hL1 : 1≤L := hL₀.trans hL
  have hLpos : 0<L := zero_lt_one.trans_le hL1
  have hInv : L⁻¹≤τ₀ := by
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hτ₀) hL
  have ht₀ : 0≤t := ht.1
  have htt : t≤τ₀ := ht.2.trans ((div_le_self hτ.le hL1).trans hτle)
  have hLt : L*t≤τ₀ := ((mul_comm _ _).le.trans ((le_div_iff₀ hLpos).mp ht.2)).trans hτle
  let E := K*(L⁻¹+τ)
  have hE₀ : 0≤E := mul_nonneg hK (add_nonneg (inv_nonneg.mpr hLpos.le) hτ.le)
  have hKB : K≤B := by dsimp [B]; linarith only [hCE,hδ]
  have hAB : CE+δ≤B := by dsimp [B]; linarith only [hK]
  have hCB : CE≤B := by dsimp [B]; linarith only [hK,hδ]
  have hθB := hτB.trans (div_le_div_of_nonneg_right (min_le_left θ 1) (by norm_num : (0:ℝ)≤64))
  have hOneB := hτB.trans (div_le_div_of_nonneg_right (min_le_right θ 1) (by norm_num : (0:ℝ)≤64))
  have hE : E≤2*(B*τ₀) := by
    calc
      E ≤ B*(τ₀+τ₀) := mul_le_mul hKB (add_le_add hInv hτle)
        (add_nonneg (inv_nonneg.mpr hLpos.le) hτ.le) hB₀.le
      _ = _ := by ring
  have hCross : (CE+δ)*(L*t)≤B*τ₀ := mul_le_mul hAB hLt (mul_nonneg hLpos.le ht₀) hB₀.le
  have hGeo : (δ+CE)*t≤B*τ₀ := mul_le_mul (by linarith only [hAB]) htt ht₀ hB₀.le
  have hQ : CE*t^2≤(B*τ₀)/64 := by
    have h1 : CE*t≤B*τ₀ := mul_le_mul hCB htt ht₀ hB₀.le
    have h2 := mul_le_mul h1 (htt.trans hτ1) ht₀ (mul_nonneg hB₀.le hτ₀.le)
    nlinarith only [h2]
  have hR := mul_le_mul (show 2*(1+E)≤4 by linarith only [hE,hOneB])
    (hQ.trans (by linarith only [hOneB] : B*τ₀/64 ≤ 1/4096))
    (mul_nonneg hCE (sq_nonneg t)) (by norm_num : (0:ℝ)≤4)
  change 2*(δ+CE)*t≤θ ∧ 2*E+2*L*(CE+δ)*t≤θ ∧ 2*(1+E)*CE*t^2≤1/64
  exact ⟨by linarith only [hGeo,hθB,hθ], by nlinarith only [hE,hCross,hθB,hθ],
    by nlinarith only [hR]⟩

end RieszChaos
