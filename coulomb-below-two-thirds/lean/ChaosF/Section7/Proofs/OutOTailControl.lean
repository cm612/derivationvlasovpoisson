module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.OutOTailPrice

/-! # The two components of the impulse on one retained set -/

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set S6 S7

theorem out_o_impulse_control (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (hκ : 1 ≤ κ) (ha : 0 < a) :
    OnArray P Bs T pad Cf cf a fun F L b Z _ A _ _ S => L.Outer →
      out_o_Control F L b Z κ S (out_o_impulse_row F L b χ) A := by
  obtain ⟨C,hC,n,hprice⟩ := out_o_tail_price χ hχ T pad Cf cf (a+1+1024+1+1+1) (by linarith)
  refine out_o_receiver P hP Bs T pad Cf cf κ a hκ ha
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
