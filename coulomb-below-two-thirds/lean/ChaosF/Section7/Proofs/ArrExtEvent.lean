module

public import ChaosF.Section7.Proofs.ArrExtFixed
public import ChaosF.Section7.Proofs.ArrExtRecover

/-! # The common array event for the external-source estimates -/

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7 Classical

def arr_ExtEvent {N : ℕ} (F : Pred) (L : Restart N) (b : Bool) (χ : ℝ → ℝ)
    (Z : Config N) (κ A : ℝ) (S : Finset (Fin N)) : Prop :=
  ∃ C ∈ Ioc 0 A, ∃ X ∈ Ioc 0 A, ∃ (B : arr_ExtColour N → Prop)
    (D : arr_ExtColour N → Finset (Fin N)),
    (∀ c, ¬B c → arr_ExtFixed F L b χ κ C X (arr_ext_J c) (arr_ext_K c) Z (D c)) ∧
    ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, (∑ c, if B c ∨ i ∈ D c ∨ j ∈ D c ∨ k ∈ D c
      then (1:ℝ) else 0) ≤ (Fintype.card (arr_ExtColour N):ℝ)/256

theorem arr_ext_event (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (hκ : 0 < κ) (ha : 0 < a) :
    OnArray P Bs T pad Cf cf a fun F L b Z _ A _ _ S =>
      arr_ExtEvent F L b χ Z κ A S := by
  obtain ⟨C,D,B,hC,hD,hB,m,n,hfix⟩ := arr_ext_fixed P hP Bs T pad Cf cf κ
    (a+1024) χ hχ hκ (by linarith)
  obtain ⟨_,_,hμ⟩ := arr_probe_density P Bs T pad Cf cf
  intro Cl ml Ct mt
  let R := 1024*(C+D)+D*B
  refine ⟨R,1,by unfold R; positivity,one_pos,m+14,n,?_⟩
  intro F N L b hn h ho
  haveI : IsProbabilityMeasure (RepulsiveChaos.markLaw F.E.f (L.I.from' b)) :=
    (hμ F N _ h).2.2.2
  let ν := productLaw F.E.f (L.I.from' b) N
  haveI : IsProbabilityMeasure ν := by
    change IsProbabilityMeasure (Measure.pi fun _ : Fin N => RepulsiveChaos.markLaw F.E.f (L.I.from' b))
    infer_instance
  let l := logScale N
  have hl : 1 ≤ l := st_logScale_one h.two
  have hll := zero_lt_one.trans_le hl
  have hp := (tut_log_le_p N (by have := h.two; omega)).2
  have hp' : 0 < likelihoodScale N := zero_lt_one.trans_le hp
  obtain ⟨G,hG,hg⟩ := arr_ext_palette ν a hp ((C*l^m+D)*likelihoodScale N) (by positivity)
    (fun c : arr_ExtColour N => arr_ExtFixed F L b χ κ (C*l^m) (D*(B*l^14))
      (arr_ext_J c) (arr_ext_K c))
    (fun c => hfix F N L b hn h ⟨_,ho⟩ _ _ (by
      apply Finset.disjoint_left.mpr
      intro i hi hk
      exact Bool.false_ne_true ((Finset.mem_filter.mp hk).2.1.symm.trans (Finset.mem_filter.mp hi).2)))
  refine ⟨G,hG,?_⟩
  intro Z hZ S₀ _ _
  obtain ⟨O,hO,Bad,Del,hd,hs⟩ := hg Z hZ
  have hu : 1024*(C*l^m+D) ≤ R*l^(m+14) := by
    calc
      _ ≤ 1024*(C*l^(m+14)+D*l^(m+14)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl (by omega)) hC.le)
          (le_mul_of_one_le_right hD.le (one_le_pow₀ hl))
      _ = 1024*(C+D)*l^(m+14) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
  refine ⟨O,hO.trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hu hp'.le),?_⟩
  intro S hS
  have hc : C*l^m ≤ R*l^(m+14) := by
    exact le_trans (by nlinarith [show 0 < C*l^m by positivity]) hu
  have hx : D*(B*l^14) ≤ R*l^(m+14) := by
    rw [← mul_assoc]
    exact mul_le_mul (le_add_of_nonneg_left (by positivity)) (pow_le_pow_right₀ hl (by omega))
      (by positivity) (by unfold R; positivity)
  refine ⟨_,⟨by positivity,hc⟩,_,⟨by positivity,hx⟩,Bad,Del,hd,?_⟩
  exact fun i hi j hj k hk => hs i (Finset.mem_sdiff.mp (hS hi)).2
    j (Finset.mem_sdiff.mp (hS hj)).2 k (Finset.mem_sdiff.mp (hS hk)).2

end ChaosF.Proofs
