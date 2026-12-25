module

public import ChaosF.Section7.Proofs.OutOReceiver
public import ChaosF.Section7.Proofs.OutONearPoint
public import ChaosF.Section7.Proofs.OutODrow

/-! # Two receiver prices with deterministic first moments -/

@[expose] public section
namespace ChaosF.Proofs
open Set S6 S7 Classical MeasureTheory
open scoped ENNReal

noncomputable def out_o_near_row : out_o_Family :=
  fun F L b Λ J Z x => (max 1 Λ)⁻¹ * out_o_near F L b J (max 1 Λ) Z x

theorem out_o_near_control (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ)
    (hκ : 1 ≤ κ) (ha : 0 < a) :
    OnArray P Bs T pad Cf cf a fun F L b Z Λ A _ _ S => L.Outer →
      out_o_Control F L b Z κ S (out_o_near_row F L b Λ) A := by
  obtain ⟨C,hC,hmean⟩ := out_o_near_price pad Cf cf
  obtain ⟨n,hwin⟩ := arr_window_setup P Bs T pad Cf cf
  obtain ⟨m,hpad⟩ := arr_probe_window P Bs T pad Cf cf
  refine out_o_receiver P hP Bs T pad Cf cf κ a hκ ha _ C hC (n+m) ?_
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
  suffices ∀ G : Set (Config N), (∀ Z, Z ∈ G) → SampleGood (a+1+1024+1+1) 1 (productLaw F.E.f (L.I.from' b) N) G from this _ hall
  intro G hG
  rw [Set.eq_univ_of_forall hG]
  exact ⟨MeasurableSet.univ,by simp⟩

theorem out_o_drow_control (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ)
    (hκ : 1 ≤ κ) (ha : 0 < a) :
    OnArray P Bs T pad Cf cf a fun F L b Z _ A _ _ S => L.Outer →
      out_o_Control F L b Z κ S (out_o_drow F L b) A := by
  obtain ⟨C,hC,n,hmean⟩ := out_o_drow_price pad Cf cf
  refine out_o_receiver P hP Bs T pad Cf cf κ a hκ ha (fun F L b _ => out_o_drow F L b) C hC n ?_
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
  suffices ∀ G : Set (Config N), (∀ Z, Z ∈ G) → SampleGood (a+1+1024+1+1) 1 (productLaw F.E.f (L.I.from' b) N) G from this _ hall
  intro G hG
  rw [Set.eq_univ_of_forall hG]
  exact ⟨MeasurableSet.univ,by simp⟩

end ChaosF.Proofs
