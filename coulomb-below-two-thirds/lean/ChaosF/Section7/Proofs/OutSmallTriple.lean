module

public import ChaosF.Section7.Proofs.OutSmallTripleMean
public import ChaosF.Section7.Proofs.OutSmallRow

/-! # A single exceptional event for slow third labels -/

@[expose] public section

namespace ChaosF.Proofs

open Set S7 MeasureTheory Classical
open scoped ENNReal

private theorem out_small_lower_grid {N : ℕ} (hN : 2≤N) {a b : ℝ}
    (ha : (N:ℝ)⁻¹ ≤ a) (hb : b ≤ N) :
    ∃ R : Finset ℝ, (R.card:ℝ) ≤ 12*logScale N ∧
      (∀ r ∈ R, r ∈ Icc a b) ∧ ∀ r ∈ Icc a b, ∃ q ∈ R, q ≤ r ∧ r ≤ 2*q := by
  by_cases hab : a ≤ b
  swap
  · refine ⟨∅,by have := st_logScale_one hN; simp; positivity,by simp,?_⟩
    exact fun _ hr => (hab (hr.1.trans hr.2)).elim
  have hN₀ : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN₂ : (2:ℝ) ≤ N := by exact_mod_cast hN
  have ha₀ := (inv_pos.mpr hN₀).trans_le ha
  have hb₀ := ha₀.trans_le hab
  have hlow : (N:ℝ)⁻¹ ≤ b⁻¹ := (inv_le_inv₀ hN₀ hb₀).mpr hb
  have hhigh : a⁻¹ ≤ (N:ℝ) := by
    simpa only [inv_inv] using (inv_le_inv₀ ha₀ (inv_pos.mpr hN₀)).mpr ha
  obtain ⟨R,hR,hmem,hcover⟩ := out_small_row_grid hN hlow ((inv_le_inv₀ hb₀ ha₀).mpr hab)
    (hhigh.trans (by nlinarith only [hN₂, mul_nonneg (show 0 ≤ (N:ℝ)-2 by linarith) hN₀.le]))
  refine ⟨R.image Inv.inv,(Nat.cast_le.mpr Finset.card_image_le).trans hR,?_,?_⟩
  · intro q hq
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hq
    have hm := hmem r hr
    have hp := (inv_pos.mpr hb₀).trans_le hm.1
    exact ⟨by simpa only [inv_inv] using (inv_le_inv₀ (inv_pos.mpr ha₀) hp).mpr hm.2,
      by simpa only [inv_inv] using (inv_le_inv₀ hp (inv_pos.mpr hb₀)).mpr hm.1⟩
  · intro r hr
    have hp := ha₀.trans_le hr.1
    obtain ⟨q,hq,hl,hu⟩ := hcover r⁻¹
      ⟨(inv_le_inv₀ hb₀ hp).mpr hr.2,(inv_le_inv₀ hp ha₀).mpr hr.1⟩
    have hq₀ := (inv_pos.mpr hp).trans_le hl
    refine ⟨q⁻¹,Finset.mem_image.mpr ⟨q,hq,rfl⟩,?_,?_⟩
    · simpa only [inv_inv] using (inv_le_inv₀ hq₀ (inv_pos.mpr hp)).mpr hl
    · rw [← div_eq_mul_inv, le_div_iff₀ hq₀]
      simpa only [mul_comm r q] using (le_div_iff₀ hp).mp (by simpa only [div_eq_mul_inv] using hu)

theorem out_small_triple (T pad Cf cf : ℝ) :
    ∃ C : ℝ, 0<C ∧ ∃ m N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T=T →
      ∀ N≥N₀, 2≤N → ∀ I : Step N, I.Scales → I.d=scd1 N → I.InTime T → ∀ b,
      ∃ V : Set (Fin 3 → Phase), MeasurableSet V ∧
        (N:ℝ≥0∞)^3 * (Measure.pi fun _ : Fin 3 => RepulsiveChaos.markLaw E.f (I.from' b)) V ≤
          ENNReal.ofReal (C * logScale N^m * likelihoodScale N) ∧
        ∀ w : Fin 3 → Phase, (∀ j, ‖(w j).2‖ ≤ logScale N^2) → Small E I b (w 0) (w 1) →
          ∀ y ∈ Icc I.d (2*scDprime N), I.pr E b (w 0) (w 2) ≤ y →
            max (y/I.h) ‖(w 0).2-(w 2).2‖ < Uof E I b (w 0) (w 1)*I.d/y → w ∈ V := by
  obtain ⟨C,hC,N₀,hmean⟩ := out_small_triple_mean T pad Cf cf
  refine ⟨144*C,by positivity,10,N₀,?_⟩
  intro E hE hT N hN hn I hs hd ht b
  have hn₂ : (2:ℝ) ≤ N := by exact_mod_cast hn
  have hn₁ : (1:ℝ) ≤ N := by linarith
  have hn₀ : (0:ℝ) < N := by linarith
  have hε : (N:ℝ)⁻¹ ≤ E.ε N := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hn₁ (by linarith [hE.beta.2])
  have hσ : scSigma N ≤ N := (Real.rpow_le_one_of_one_le_of_nonpos hn₁ (by norm_num [eta])).trans hn₁
  have hd₀ : (N:ℝ)⁻¹ ≤ I.d := by
    rw [hd,← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num [eta])
  have hD : 2*scDprime N ≤ N := by
    have hD₁ : scDprime N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn₁ (by norm_num [eta])
    linarith
  obtain ⟨R,hR,hRm,hRc⟩ := out_small_lower_grid hn hε hσ
  obtain ⟨A,hA,hAm,hAc⟩ := out_small_lower_grid hn hd₀ hD
  let K := R ×ˢ A
  have hsets (q : ℝ × ℝ) (hq : q ∈ K) := hmean E hE hT N hN hn I hs hd ht b
    q.1 (hRm _ (Finset.mem_product.mp hq).1) q.2 (hAm _ (Finset.mem_product.mp hq).2)
  choose U hU hmass hcover using hsets
  let V := ⋃ q : ↥K, U q q.property
  let μ := Measure.pi fun _ : Fin 3 => RepulsiveChaos.markLaw E.f (I.from' b)
  refine ⟨V,MeasurableSet.iUnion (fun q : ↥K => hU q q.property),?_,?_⟩
  · let J := ENNReal.ofReal (C*logScale N^8*likelihoodScale N)
    have hc : (K.card:ℝ) ≤ (12*logScale N)*(12*logScale N) := by
      rw [Finset.card_product,Nat.cast_mul]
      exact mul_le_mul hR hA (Nat.cast_nonneg _) (by have := st_logScale_one hn; positivity)
    have hJ : 0 ≤ C*logScale N^8*likelihoodScale N := by unfold likelihoodScale; positivity
    calc
      _ ≤ (N:ℝ≥0∞)^3 * ∑ q : ↥K, μ (U q q.property) := by
        exact mul_le_mul_of_nonneg_left
          ((measure_iUnion_le _).trans_eq (tsum_fintype _)) bot_le
      _ = ∑ q : ↥K, (N:ℝ≥0∞)^3 * μ (U q q.property) := Finset.mul_sum ..
      _ ≤ ∑ _q : ↥K, J := Finset.sum_le_sum fun q _ => hmass q q.property
      _ = ENNReal.ofReal (K.card * (C*logScale N^8*likelihoodScale N)) := by
        rw [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul,
          ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (((12*logScale N)*(12*logScale N)) *
          (C*logScale N^8*likelihoodScale N)) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hc hJ)
      _ = _ := by congr 1; ring
  · intro w hw hsmall y hy hpr hslow
    let r := I.pr E b (w 0) (w 1)
    have hr : r ∈ Icc (E.ε N) (scSigma N) :=
      ⟨(ratio_price_min I E hE (hT.symm ▸ ht) hn b (w 0) (w 1)).1,hsmall⟩
    obtain ⟨v,hv,hvr,hrv⟩ := hRc r hr
    obtain ⟨y',hy',hyy',hy₁⟩ := hAc y hy
    have hv₀ : 0 < v := (inv_pos.mpr hn₀).trans_le (hε.trans (hRm v hv).1)
    have hy'₀ : 0 < y' := (inv_pos.mpr hn₀).trans_le (hd₀.trans (hAm y' hy').1)
    have hd' : 0 ≤ I.d := ((inv_pos.mpr hn₀).le.trans hd₀)
    have hh : 0 ≤ I.h := (miss_step_scales I hn hs).1.le
    have hcore : 0 ≤ scu0 N*E.ε N := by unfold scu0 powScale Env.ε coreRadius; positivity
    let q : ↥K := ⟨(v,y'),Finset.mem_product.mpr ⟨hv,hy'⟩⟩
    refine mem_iUnion.mpr ⟨q,hcover q q.property w (hw 0) (hw 1) hrv (hpr.trans hy₁) ?_⟩
    have hmono : max (y'/I.h) ‖(w 0).2-(w 2).2‖ ≤ max (y/I.h) ‖(w 0).2-(w 2).2‖ :=
      max_le_max (div_le_div_of_nonneg_right hyy' hh) le_rfl
    apply (hmono.trans_lt hslow).trans_le
    change (scu0 N*E.ε N/r)*I.d/y ≤ (scu0 N*E.ε N/v)*I.d/y'
    calc
      _ ≤ (scu0 N*E.ε N/v)*I.d/y := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hcore hv₀ hvr) hd')
        (hy'₀.le.trans hyy')
      _ ≤ _ := div_le_div_of_nonneg_left (mul_nonneg (div_nonneg hcore hv₀.le) hd') hy'₀ hyy'

end ChaosF.Proofs
