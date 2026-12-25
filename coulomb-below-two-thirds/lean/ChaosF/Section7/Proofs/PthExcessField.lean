module

public import ChaosF.Section7.Proofs.PthExcessFlow

/-! # The mean-field difference after relaunch near the marker -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set MeasureTheory

theorem pth_excess_field {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf Λ : ℝ) (hN : 2 ≤ N)
    (hF : ∀ b, F.Setup (L.I.from' b) P Bs T pad Cf cf N) (ho : L.Ok F Λ)
    (hz : F.E.Solution Z) (b : Bool) (i : Fin N) (t : ℝ) (ht : t ∈ Icc F.α F.θ)
    (hem : L.Em t ≠ 0) (hh : L.I.h ≤ L.h') (hh' : 0 < L.h') :
    let s := L.I.from' b
    let s' := L.I.from' (!b)
    let X (w u : ℝ) := (F.path w (Z w) i u).1
    let H (w u : ℝ) := ChaosF.E F.E.f u (X w u)
    ‖∫ u in s'..t, (t - u) • (H s' u - H s u)‖ ≤
      64 * L.h' ^ 3 * Cf * (1 + Real.exp (max 1 Cf)) * dvv F L Z i := by
  intro s s' X H
  let R := 4 * L.h'
  let Δ := (1 + Real.exp (max 1 Cf)) * dvv F L Z i
  let K := R * (Cf * (R * Δ))
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hj := hF false
  have hs' : s' ∈ Icc L.I.a L.I.b := by
    cases b <;> simp only [s', Bool.not_false, Bool.not_true, Step.from',
      Bool.false_eq_true, ite_false, ite_true] <;> exact ⟨by first | exact ho.order | exact le_rfl,
        by first | exact ho.order | exact le_rfl⟩
  have hlen : L.I.b - L.I.a ≤ L.h' := ho.len.trans hh
  have hlo : L.I.a - 3 * L.h' ≤ t := le_of_not_gt (fun he => hem (ho.em_zero t (Or.inl he)))
  have hhi : t ≤ L.I.b + 3 * L.h' := le_of_not_gt (fun he => hem (ho.em_zero t (Or.inr he)))
  have hts : |t - s'| ≤ R := by
    apply abs_le.mpr
    dsimp only [R]
    constructor <;> linarith [hs'.1, hs'.2]
  have huB : uIcc s' t ⊆ Icc (L.I.b - R) (L.I.b + R) := by
    apply uIcc_subset_Icc
    · dsimp only [R]
      exact ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
    · dsimp only [R]
      exact ⟨by linarith, by linarith⟩
  have huw : uIcc s' t ⊆ Icc F.α F.θ := uIcc_subset_Icc (hF (!b)).mem ht
  have hpoint (u : ℝ) (hu : u ∈ uIcc s' t) : ‖(t - u) • (H s' u - H s u)‖ ≤ K := by
    have hwin : u ∈ paddedWindow F.E.T pad :=
      ⟨by linarith [hj.ok.start, (huw hu).1, hj.env.data.pad_pos],
        by linarith [hj.ok.stop, (huw hu).2, hj.env.data.pad_pos]⟩
    have hub : |u - L.I.b| ≤ R := abs_le.mpr ⟨by linarith [(huB hu).1], by linarith [(huB hu).2]⟩
    have htu : |t - u| ≤ R := by
      refine (show |t - u| ≤ |t - s'| from ?_).trans hts
      rcases le_total s' t with hst | hst
      · rw [uIcc_of_le hst] at hu
        rw [abs_of_nonneg (sub_nonneg.mpr hu.2), abs_of_nonneg (sub_nonneg.mpr hst)]
        linarith [hu.1]
      · rw [uIcc_of_ge hst] at hu
        rw [abs_of_nonpos (sub_nonpos.mpr hu.1), abs_of_nonpos (sub_nonpos.mpr hst)]
        linarith [hu.2]
    have hf := pth_excess_flow F L Z P Bs T pad Cf cf Λ hN hj ho hz i u (huw hu) R
      (hh.trans (by dsimp only [R]; linarith)) hub
    have hx : ‖X s' u - X s u‖ ≤ R * Δ := by
      cases b
      · exact hf
      · change ‖X L.I.a u - X L.I.b u‖ ≤ R * Δ
        rwa [norm_sub_rev]
    have hfield : ‖H s' u - H s u‖ ≤ Cf * (R * Δ) :=
      (sp_E_lip F.E.T pad Cf cf F.E.f hj.env.data u hwin _ _).trans
        (mul_le_mul_of_nonneg_left hx hj.env.data.C_pos.le)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul htu hfield (norm_nonneg _) hR
  have hK : 0 ≤ K := (norm_nonneg _).trans (hpoint t right_mem_uIcc)
  calc
    _ ≤ K * |t - s'| := intervalIntegral.norm_integral_le_of_norm_le_const
      (fun u hu => hpoint u (uIoc_subset_uIcc hu))
    _ ≤ K * R := mul_le_mul_of_nonneg_left hts hK
    _ = _ := by dsimp only [K, R, Δ]; ring

end ChaosF.Proofs
