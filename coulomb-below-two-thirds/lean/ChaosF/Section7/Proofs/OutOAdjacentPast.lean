module

public import ChaosF.Section7.Proofs.SignedPhysicalOccupation
public import ChaosF.Section4.Proofs.RatioGeometry

/-! # Past weights controlled by backward-extended spatial occupation -/

@[expose] public section

namespace ChaosF.Proofs

open Set S7 MeasureTheory Classical
open scoped ENNReal

theorem out_o_adjacent_past {N : ℕ} (hn : 2 ≤ N) (I : Step N) (E : Env)
    {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) (ht : I.InTime E.T)
    (hh : 0<I.h) (hp : I.h ≤ pad) (hsmall : Cf*(2*I.h)^2 ≤ 1/4)
    (b : Bool) (x z : Phase) (r : ℝ)
    (h₁ : I.pr E b x z ≤ r) (h₂ : r ≤ 2*I.pr E b x z) :
    ENNReal.ofReal (I.pb E b x z) ≤ ENNReal.ofReal (32*charge N/r^2)*
      signedOcc E.φ (I.from' b) (I.a-I.h) I.b x (4*r) z := by
  let s := I.from' b
  let c := I.a - I.h/2
  let J := Icc c I.b
  let u := I.pu E b x z
  let r₀ := I.pr E b x z
  let X (t : ℝ) := (E.φ t s x).1 - (E.φ t s z).1
  let V (t : ℝ) := (E.φ t s x).2 - (E.φ t s z).2
  let A (t : ℝ) := ChaosF.E E.f t (E.φ t s x).1 - ChaosF.E E.f t (E.φ t s z).1
  obtain ⟨_,hr₀,_,t₀,ht₀,hmin⟩ := ratio_price_min I E hE ht hn b x z
  have hr : 0 < r := hr₀.trans_le h₁
  have hu : 0 < u := (div_pos hr₀ hh).trans_le (le_max_right _ _)
  have hru : r ≤ (2*I.h)*u := by
    have he : r₀/I.h ≤ u := le_max_right _ _
    have := (div_le_iff₀ hh).mp he
    nlinarith only [this,h₂]
  have hsub : Icc I.a I.b ⊆ J := Icc_subset_Icc (by dsimp [c]; linarith) le_rfl
  have hs := hsub (miss_from_mem ht b)
  have htJ := hsub ht₀
  have hwin : J ⊆ paddedWindow E.T pad := by
    intro t h
    change -pad < t ∧ t < E.T + pad
    have hbot : I.a-I.h/2 ≤ t := h.1
    exact ⟨by linarith [ht.start],by linarith [h.2,ht.stop]⟩
  have hX (t : ℝ) (hj : t ∈ J) : HasDerivAt X (V t) t :=
    ((ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt t
      (hE.flow.deriv s (hwin hs) t (hwin hj) x)).sub
      ((ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt t
        (hE.flow.deriv s (hwin hs) t (hwin hj) z))
  have hV (t : ℝ) (hj : t ∈ J) : HasDerivAt V (A t) t :=
    ((ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt t
      (hE.flow.deriv s (hwin hs) t (hwin hj) x)).sub
      ((ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt t
        (hE.flow.deriv s (hwin hs) t (hwin hj) z))
  have hA (t : ℝ) (hj : t ∈ J) : ‖A t‖ ≤ Cf*‖X t‖ :=
    sp_E_lip E.T pad Cf cf E.f hE.data t (hwin hj) _ _
  have hx₀ : ‖X t₀‖ ≤ r := (le_max_right _ _).trans (hmin.symm ▸ h₁)
  have hvₛ : ‖V s‖ ≤ u := by
    dsimp [V]
    rw [hE.flow.self s (hwin hs),hE.flow.self s (hwin hs)]
    exact le_max_left _ _
  obtain ⟨t₁,ht₁,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨t₀,htJ⟩
    (fun t ht => (hV t ht).continuousAt.continuousWithinAt.norm)
  let M := ‖V t₁‖
  have hM : 0 ≤ M := norm_nonneg _
  have hMv (t : ℝ) (ht : t ∈ J) : ‖V t‖ ≤ M := hmax ht
  have hlen := ht.length
  have hdist (t t' : ℝ) (ht : t ∈ J) (ht' : t' ∈ J) : ‖t-t'‖ ≤ 2*I.h := by
    rw [Real.norm_eq_abs,abs_le]
    have htop : I.b - c ≤ 2*I.h := by dsimp [c]; linarith only [hlen,hh]
    exact ⟨by linarith [ht.1,ht'.2],by linarith [ht.2,ht'.1]⟩
  have hXp (t : ℝ) (ht : t ∈ J) : ‖X t-X t₀‖ ≤ M*‖t-t₀‖ :=
    (convex_Icc c I.b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t h => (hX t h).hasDerivWithinAt) hMv htJ ht
  have hXb (t : ℝ) (ht : t ∈ J) : ‖X t‖ ≤ r+M*(2*I.h) := by
    have h := (hXp t ht).trans (mul_le_mul_of_nonneg_left (hdist t t₀ ht htJ) hM)
    linarith only [norm_sub_norm_le (X t) (X t₀),hx₀,h]
  have hAb (t : ℝ) (ht : t ∈ J) : ‖A t‖ ≤ Cf*(r+M*(2*I.h)) :=
    (hA t ht).trans (mul_le_mul_of_nonneg_left (hXb t ht) hE.data.C_pos.le)
  have hM' : M ≤ 2*u := by
    have hCf := hE.data.C_pos.le
    have h := (convex_Icc c I.b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht => (hV t ht).hasDerivWithinAt) hAb hs ht₁
    have hd := h.trans (mul_le_mul_of_nonneg_left (hdist t₁ s ht₁ hs) (by positivity))
    have hru' := mul_le_mul_of_nonneg_left hru (show 0 ≤ Cf*(2*I.h) by positivity)
    have hsl := mul_le_mul_of_nonneg_right hsmall (add_nonneg hu.le hM)
    change ‖V t₁-V s‖ ≤ _ at hd
    have htri := norm_sub_norm_le (V t₁) (V s)
    change M - ‖V s‖ ≤ _ at htri
    nlinarith only [hd,htri,hvₛ,hru',hsl,hu.le]
  let δ := r/(8*u)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδh : δ ≤ I.h/2 := by
    apply (div_le_iff₀ (show 0 < 8*u by positivity)).mpr
    nlinarith only [hru,mul_nonneg hu.le hh.le]
  let J₀ := Icc (t₀-δ) t₀
  have hJ₀ (t : ℝ) (hj : t ∈ J₀) : t ∈ J :=
    ⟨by dsimp [c]; linarith [hj.1,ht₀.1],hj.2.trans ht₀.2⟩
  have hocc : ENNReal.ofReal δ ≤ signedOcc E.φ s (I.a-I.h) I.b x (4*r) z := by
    have hnorm (t : ℝ) (hj : t ∈ J₀) :
        ‖(E.φ t s z).1-(E.φ t s x).1‖ ≤ 4*r := by
      rw [norm_sub_rev]
      change ‖X t‖ ≤ _
      have htd : ‖t - t₀‖ ≤ δ := by
        rw [Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hj.2)]
        linarith [hj.1]
      have h := (hXp t (hJ₀ t hj)).trans
        (mul_le_mul hM' htd (norm_nonneg _) (by positivity))
      have he : (2*u)*δ = r/4 := by dsimp [δ]; field_simp; ring
      rw [he] at h
      linarith only [norm_sub_norm_le (X t) (X t₀),h,hx₀,hr]
    have hsub' : J₀ ⊆ Icc (I.a-I.h) I.b := fun t ht =>
      ⟨by have hleft := (hJ₀ t ht).1; dsimp [c] at hleft; linarith,
        (hJ₀ t ht).2⟩
    unfold signedOcc
    calc
      _ = volume J₀ := by rw [Real.volume_Icc]; congr 1; ring
      _ = ∫⁻ _t in J₀, (1:ℝ≥0∞) := by simp
      _ = ∫⁻ t in J₀, if ‖(E.φ t s z).1-(E.φ t s x).1‖ ≤ 4*r then (1:ℝ≥0∞) else 0 := by
        exact setLIntegral_congr_fun measurableSet_Icc (fun t ht => (ite_eq_left (hnorm t ht)).symm)
      _ ≤ _ := lintegral_mono_set hsub'
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hocc bot_le)
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hfac : 0 ≤ 32*charge N/r^2 := by positivity
  rw [← ENNReal.ofReal_mul hfac]
  apply ENNReal.ofReal_le_ofReal
  change charge N/(r₀*u) ≤ (32*charge N/r^2)*(r/(8*u))
  have he : (32*charge N/r^2)*(r/(8*u)) = 4*charge N/(r*u) := by
    field_simp [hr.ne',hu.ne'] <;> ring
  rw [he,div_le_div_iff₀ (mul_pos hr₀ hu) (mul_pos hr hu)]
  nlinarith only [mul_le_mul_of_nonneg_right h₂ (mul_nonneg hq hu.le),
    mul_nonneg (mul_nonneg hq hu.le) hr₀.le]

end ChaosF.Proofs
