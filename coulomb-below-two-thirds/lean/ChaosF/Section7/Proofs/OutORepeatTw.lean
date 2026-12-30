module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.ArrTubeNet
public import ChaosF.Section7.Proofs.ArrTubeRequest
public import ChaosF.Section7.Proofs.SignedPhysicalOccupation

/-! # A dyadic occupation bound on the suffix interval -/

@[expose] public section

namespace ChaosF.Proofs

open Set S6 S7 MeasureTheory Classical
open scoped ENNReal

noncomputable def out_o_rep_tw {N : ℕ} (F : Pred) (L : Restart N) (b : Bool)
    (x z : Phase) : ℝ :=
  min 1 (charge N * scTau N * ∫ t in Icc L.I.b L.T',
    ((scRf N + ‖(F.E.φ t (L.I.from' b) x - F.E.φ t (L.I.from' b) z).1‖)^3)⁻¹)

theorem out_o_repeat_tw {N : ℕ} {F : Pred} {L : Restart N} {b : Bool} {pad Cf cf : ℝ}
    (h : arr_WindowSetup F (L.I.from' b) N pad Cf cf) (Z : Config N) (i k : Fin N)
    (x : Phase) (p q' : ℝ) (hp : F.α ≤ p) (hq' : q' ≤ F.θ) (hx : ‖Z i-x‖ ≤ 3*scRf N)
    (hbox : ∀ t ∈ Icc p q', ‖(F.rel (L.I.from' b) Z i k t).1‖ ≤ (N:ℝ)^6)
    (J : Finset ℝ) (hj : ∀ r ∈ J, scRf N ≤ r)
    (hcov : ∀ r ∈ Icc (scRf N) ((N:ℝ)^6), ∃ v∈J, r ≤ v ∧ v ≤ 2*r) :
    ENNReal.ofReal (Tw F L b Z (Icc p q') i k) ≤
      ∑ v∈J, ENNReal.ofReal (8*charge N*scTau N/v^3)*
        signedOcc F.E.φ (L.I.from' b) p q' x (8*v) (Z k) := by
  let s := L.I.from' b
  let I := Icc p q'
  let ν := volume.restrict I
  let R := scRf N
  let q := charge N * scTau N
  let d (t : ℝ) := ‖(F.rel s Z i k t).1‖
  let e (t : ℝ) := ‖(F.E.φ t s (Z k)).1-(F.E.φ t s x).1‖
  let f (t : ℝ) := q*((R+d t)^3)⁻¹
  let w (v : ℝ) := ENNReal.ofReal (8*charge N*scTau N/v^3)
  let g (v t : ℝ) := if e t ≤ 8*v then (1:ℝ≥0∞) else 0
  have hn₁ : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by have := h.pop; omega)
  have hn := zero_lt_one.trans_le hn₁
  have hR : 0 < R := Real.rpow_pos_of_pos hn _
  have hR₁ : R ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn₁ (by norm_num [eta])
  have hq : 0 ≤ q := by unfold q charge scTau powScale; positivity
  have hsub : I ⊆ Icc F.α F.θ := Icc_subset_Icc hp hq'
  have hwin (t : ℝ) (ht : t ∈ Icc F.α F.θ) : t ∈ paddedWindow F.E.T pad :=
    dns_stop_padded h.env.data.toDensData (h.in_time ht)
  have hφ (a : Phase) : ContinuousOn (fun t => F.E.φ t s a) I := fun t ht =>
    (h.env.flow.deriv _ (hwin s h.time) t (hwin t (hsub ht)) a).continuousAt.continuousWithinAt
  have hd : ContinuousOn d I := ((hφ (Z i)).fst.sub (hφ (Z k)).fst).norm
  have he : ContinuousOn e I := ((hφ (Z k)).fst.sub (hφ x).fst).norm
  have hf : ContinuousOn f I := continuousOn_const.mul
    (((continuousOn_const.add hd).pow 3).inv₀ fun t _ =>
      (pow_pos (hR.trans_le (le_add_of_nonneg_right (norm_nonneg _))) _).ne')
  have hfInt : Integrable f ν := hf.integrableOn_compact isCompact_Icc
  have hf₀ (t : ℝ) : 0 ≤ f t :=
    mul_nonneg hq (inv_nonneg.mpr (pow_nonneg (add_nonneg hR.le (norm_nonneg _)) _))
  have hg (v : ℝ) : AEMeasurable (g v) ν := by
    change AEMeasurable ({t | e t ≤ 8*v}.indicator (fun _ => (1:ℝ≥0∞))) ν
    exact aemeasurable_const.indicator₀
      (nullMeasurableSet_le (he.aemeasurable measurableSet_Icc) aemeasurable_const)
  have hPt (t : ℝ) (ht : t ∈ I) : ENNReal.ofReal (f t) ≤ ∑ v∈J, w v*g v t := by
    let a := max R (d t)
    have ha : a ∈ Icc R ((N:ℝ)^6) := ⟨le_max_left _ _,
      max_le (hR₁.trans (one_le_pow₀ hn₁)) (hbox t ht)⟩
    obtain ⟨v,hv,hav,hva⟩ := hcov a ha
    have hv₀ := hR.trans_le (hj v hv)
    have hflow := (norm_fst_le (F.E.φ t s (Z i)-F.E.φ t s x)).trans
      ((arr_tube_flow h.env (h.in_time h.time) (h.in_time (hsub ht)) h.small (h.gap (hsub ht) h.time) (Z i) x).trans
        (mul_le_mul_of_nonneg_left hx (by norm_num)))
    have hdist : e t ≤ 8*v := by
      have ht' := norm_sub_le ((F.E.φ t s (Z i)).1-(F.E.φ t s x).1)
        ((F.E.φ t s (Z i)).1-(F.E.φ t s (Z k)).1)
      rw [sub_sub_sub_cancel_left] at ht'
      have hvd : d t ≤ v := (le_max_right _ _).trans hav
      have hRv := (le_max_left R (d t)).trans hav
      change ‖(F.E.φ t s (Z i)).1-(F.E.φ t s x).1‖ ≤ 2*(3*R) at hflow
      exact ht'.trans (by change _ + d t ≤ _; linarith only [hflow,hvd,hRv,hv₀.le])
    have hvd : v ≤ 2*(R+d t) := hva.trans (mul_le_mul_of_nonneg_left
      (max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left hR.le)) (by norm_num))
    have hc : f t ≤ 8*charge N*scTau N/v^3 := by
      rw [show f t = q/(R+d t)^3 by dsimp [f]; ring]
      rw [show 8*charge N*scTau N = 8*q by dsimp [q]; ring]
      apply (div_le_div_iff₀ (pow_pos (add_pos_of_pos_of_nonneg hR (norm_nonneg _)) _) (pow_pos hv₀ _)).mpr
      have heq := pow_le_pow_left₀ hv₀.le hvd 3
      nlinarith only [mul_le_mul_of_nonneg_left heq hq]
    exact ((ENNReal.ofReal_le_ofReal hc).trans_eq (by simp only [w,g,ite_eq_left hdist,mul_one])).trans
      (Finset.single_le_sum (f := fun v : ℝ => w v*g v t) (fun _ _ => bot_le) hv)
  have hmono : ENNReal.ofReal (Tw F L b Z I i k) ≤ ∫⁻ t, ENNReal.ofReal (f t) ∂ν := by
    unfold Tw
    refine (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans_eq ?_
    rw [Pred.Bw, ← integral_const_mul]
    exact ofReal_integral_eq_lintegral_ofReal hfInt (ae_of_all _ hf₀)
  calc
    _ ≤ ∫⁻ t, ENNReal.ofReal (f t) ∂ν := hmono
    _ ≤ ∫⁻ t, ∑ v∈J, w v*g v t ∂ν := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with t ht
      exact hPt t ht
    _ = _ := by
      have hm (v : ℝ) : AEMeasurable (fun t => w v*g v t) ν :=
        aemeasurable_const.mul (hg v)
      rw [lintegral_finsetSum' J (fun v _ => hm v)]
      apply Finset.sum_congr rfl
      intro v _
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      rfl

end ChaosF.Proofs
