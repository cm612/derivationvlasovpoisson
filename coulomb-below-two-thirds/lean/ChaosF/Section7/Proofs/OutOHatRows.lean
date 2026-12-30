module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.OutOHatReceiver
public import ChaosF.Section7.Proofs.OutOTailControl
public import ChaosF.Section7.Proofs.OutORows
public import ChaosF.Section7.Proofs.OutONearPoint
public import ChaosF.Section7.Proofs.OutODrow

/-! # Two receiver prices with deterministic first moments -/

@[expose] public section
namespace ChaosF.Proofs
open Set S6 S7 Classical MeasureTheory
open scoped ENNReal

theorem out_o_hat_near_control (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (hκ : 1 ≤ κ) (ha : 0 < a) :
    arr_hat_On P Bs T pad Cf cf a χ fun F L Z y Λ A _ _ S =>
      out_o_YControl F L false Z y κ S (out_o_near_row F L false Λ) A := by
  obtain ⟨C,hC,hmean⟩ := out_o_near_price pad Cf cf
  obtain ⟨n,hwin⟩ := arr_window_setup P Bs T pad Cf cf
  obtain ⟨m,hpad⟩ := arr_probe_window P Bs T pad Cf cf
  refine out_o_hat_receiver P hP Bs T pad Cf cf κ a χ hχ hκ ha _ C hC (n+m) ?_
  intro N hn F L b h ho _ Λ
  obtain ⟨_,hok⟩ := ho
  have hw := hwin N (by omega) F _ h
  have hp : scTau N < pad := by linarith [(hpad F N _ (by omega) h).1,h.env.data.pad_pos]
  obtain ⟨hh,ht⟩ := arr_rep_time h.two hok
  have hI : L.I.InTime F.E.T :=
    ⟨h.ok.start.trans hok.start,hok.order,hok.suffix.trans (hok.stop.trans h.ok.stop),hok.len⟩
  have hsmall : Cf*(2*L.I.h)^2 ≤ 1/4 := by
    have hc := h.env.data.C_pos
    have hτ := hh.trans_le ht
    calc
      _ ≤ Cf*(2*scTau N)^2 := by gcongr
      _ ≤ ((1+Cf)*scTau N)^2 := by linarith only [sq_nonneg ((Cf-1)*scTau N)]
      _ ≤ (1/2:ℝ)^2 := by gcongr; exact hw.small
      _ = _ := by norm_num
  have hy : 0 < max 1 Λ := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hprice (J) := hmean h.two F L h.env hI ⟨_,hok⟩ (ht.trans hp.le) hsmall b J _ hy
  constructor
  · exact fun J => measurable_const.mul (hprice J).1
  · intro J X Y he
    funext x
    unfold out_o_near_row out_o_near
    congr 2
    exact Finset.sum_congr rfl (fun l hl => by rw [he l hl])
  · intro J Z x
    obtain ⟨hp,hb⟩ := (hprice J).2.1 Z x
    exact ⟨mul_nonneg (inv_nonneg.mpr hy.le) hp,
      (mul_le_of_le_one_left hp (inv_le_one_of_one_le₀ (le_max_left _ _))).trans hb⟩
  intro J
  have hall (Z : Config N) :
      (∫⁻ x, ENNReal.ofReal (out_o_near_row F L b Λ J Z x)
        ∂RepulsiveChaos.markLaw F.E.f (L.I.from' b)) ≤ ENNReal.ofReal (C*logScale N^3*L.sq) := by
    simp only [out_o_near_row,ENNReal.ofReal_mul (inv_nonneg.mpr hy.le)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply le_trans (mul_le_mul_of_nonneg_left ((hprice J).2.2 Z) bot_le)
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hy.le)]
    apply ENNReal.ofReal_le_ofReal
    rw [show (max 1 Λ)⁻¹ * (C*max 1 Λ*L.sq) = C*L.sq by field_simp]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC.le
      (one_le_pow₀ (st_logScale_one h.two))) (Real.sqrt_nonneg _)
  suffices ∀ G : Set (Config N), (∀ Z, Z ∈ G) → SampleGood (2*(a+1+2048+1)+1) 1 (productLaw F.E.f (L.I.from' b) N) G from this _ hall
  intro G hG
  rw [Set.eq_univ_of_forall hG]
  exact ⟨MeasurableSet.univ,by simp⟩

theorem out_o_hat_drow_control (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (hκ : 1 ≤ κ) (ha : 0 < a) :
    arr_hat_On P Bs T pad Cf cf a χ fun F L Z y _ A _ _ S =>
      out_o_YControl F L false Z y κ S (out_o_drow F L false) A := by
  obtain ⟨C,hC,n,hmean⟩ := out_o_drow_price pad Cf cf
  refine out_o_hat_receiver P hP Bs T pad Cf cf κ a χ hχ hκ ha (fun F L b _ => out_o_drow F L b) C hC n ?_
  intro N hn F L b h ho houter _
  obtain ⟨_,hok⟩ := ho
  have hI : L.I.InTime F.E.T :=
    ⟨h.ok.start.trans hok.start,hok.order,hok.suffix.trans (hok.stop.trans h.ok.stop),hok.len⟩
  have hprice := hmean hn F L h.env hI ⟨_,hok⟩ houter b
  refine ⟨fun J => (hprice J).1,?_,fun J => (hprice J).2.1,?_⟩
  · intro J X Y he
    funext x
    unfold out_o_drow
    congr 2
    exact Finset.sum_congr rfl (fun l hl => by rw [he l hl])
  intro J
  have hall (Z : Config N) :
      (∫⁻ x, ENNReal.ofReal (out_o_drow F L b J Z x)
        ∂RepulsiveChaos.markLaw F.E.f (L.I.from' b)) ≤ ENNReal.ofReal (C*logScale N^3*L.sq) := by
    apply le_trans ((hprice J).2.2 Z)
    have hl : logScale N ≤ logScale N^3 := by
      simpa only [pow_one] using pow_le_pow_right₀ (st_logScale_one h.two) (show 1 ≤ 3 by decide)
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hl hC.le) (Real.sqrt_nonneg _))
  suffices ∀ G : Set (Config N), (∀ Z, Z ∈ G) → SampleGood (2*(a+1+2048+1)+1) 1 (productLaw F.E.f (L.I.from' b) N) G from this _ hall
  intro G hG
  rw [Set.eq_univ_of_forall hG]
  exact ⟨MeasurableSet.univ,by simp⟩

theorem out_o_hat_impulse_control (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (hκ : 1 ≤ κ) (ha : 0 < a) :
    arr_hat_On P Bs T pad Cf cf a χ fun F L Z y _ A _ _ S =>
      out_o_YControl F L false Z y κ S (out_o_impulse_row F L false χ) A := by
  obtain ⟨C,hC,n,hprice⟩ := out_o_tail_price χ hχ T pad Cf cf (2*(a+1+2048+1)+1+1) (by linarith)
  refine out_o_hat_receiver P hP Bs T pad Cf cf κ a χ hχ hκ ha
    (fun F L b _ => out_o_impulse_row F L b χ) (C+C) (by positivity) n ?_
  intro N hn F L b h ho houter _
  obtain ⟨_,hok⟩ := ho
  have ht : L.I.InTime F.E.T :=
    ⟨h.ok.start.trans hok.start,hok.order,hok.suffix.trans (hok.stop.trans h.ok.stop),hok.len⟩
  let w (u : ℝ) := (L.I.b-u)/L.I.h
  have hn₁ : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by have := h.two; omega)
  have hh : 0 < L.I.h := by rw [houter.1]; exact Real.rpow_pos_of_pos (zero_lt_one.trans_le hn₁) _
  have hw : Continuous w := (continuous_const.sub continuous_id).div_const _
  have hw₁ (u : ℝ) (hu : u ∈ Icc L.I.a L.I.b) : |w u| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr hu.2) hh.le)]
    exact (div_le_one hh).mpr ((sub_le_sub_left hu.1 _).trans ht.length)
  have hpr := hprice hn F L h.env h.time ht houter b
  have h₁ (J) := hpr J w hw hw₁
  have h₂ (J) := hpr J (fun _ => 1) continuous_const (by simp)
  constructor
  · exact fun J => (h₁ J).1.add (h₂ J).1
  · intro J X Y he
    funext x
    exact congrArg₂ (· + ·) (out_o_excess_dep F L b χ w J X Y he x)
      (out_o_excess_dep F L b χ (fun _ => 1) J X Y he x)
  · intro J Z x
    obtain ⟨hl,hu⟩ := (h₁ J).2.1 Z x
    obtain ⟨hl',hu'⟩ := (h₂ J).2.1 Z x
    exact ⟨add_nonneg hl hl', (add_le_add hu hu').trans_eq (by ring)⟩
  intro J
  have : IsProbabilityMeasure (RepulsiveChaos.markLaw F.E.f (L.I.from' b)) :=
    (dns_markLaw_facts h.env.data.toDensData _ (miss_padded h.env ht (miss_from_mem ht b))).1
  have hp : 1 ≤ likelihoodScale N := Real.one_le_rpow hn₁ (by norm_num [eta])
  have hA : 0 ≤ C*logScale N^3*L.sq :=
    mul_nonneg (mul_nonneg hC.le (pow_nonneg (zero_le_one.trans (st_logScale_one h.two)) _))
      (Real.sqrt_nonneg _)
  exact out_o_join_mean hp zero_le_one hA hA _ _ (out_o_impulse_row F L b χ J)
    ((h₁ J).1.add (h₂ J).1) (h₁ J).1
    (fun Z x => ⟨((h₁ J).2.1 Z x).1,((h₂ J).2.1 Z x).1,(one_mul _).symm.le⟩)
    (h₁ J).2.2 (h₂ J).2.2 (by ring_nf; exact le_rfl)

end ChaosF.Proofs
