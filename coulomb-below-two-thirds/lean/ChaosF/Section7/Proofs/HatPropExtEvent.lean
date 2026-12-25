module

public import ChaosF.Section7.Proofs.HatPropExtFixed
public import ChaosF.Section7.Proofs.HatPropExtPalette
public import ChaosF.Section7.Proofs.ArrExtRecover

/-! # The common array event for the external-source estimates -/

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7 Classical

def w2_hat_ExtEvent {N : ℕ} (F : Pred) (L : Restart N) (b : Bool) (χ : ℝ → ℝ)
    (Z : Config N) (Y : Fin N → Fin N → ℝ → Pos) (κ A : ℝ) (S : Finset (Fin N)) : Prop :=
  ∃ C ∈ Ioc 0 A, ∃ X ∈ Ioc 0 A, ∃ (B : arr_ExtColour N → Prop)
    (D : arr_ExtColour N → Finset (Fin N)),
    (∀ c, ¬B c → w2_hat_ExtFixed F L b χ κ C X (arr_ext_J c) (arr_ext_K c) Z Y (D c)) ∧
    ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, (∑ c, if B c ∨ i ∈ D c ∨ j ∈ D c ∨ k ∈ D c
      then (1:ℝ) else 0) ≤ (Fintype.card (arr_ExtColour N):ℝ)/256

theorem w2_hat_ext_event (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (hκ : 1 ≤ κ) (ha : 0 < a) :
    arr_hat_On P Bs T pad Cf cf a χ fun F L Z Y _ A _ _ S =>
      w2_hat_ExtEvent F L false χ Z Y κ A S := by
  obtain ⟨C,D,B,hC,hD,hB,m,n,hfix⟩ := w2_hat_ext_fixed P hP Bs T pad Cf cf κ
    (2*a+1024) χ hχ hκ (by linarith)
  obtain ⟨_,_,nD,hDens⟩ := offset_density_proof P hP Bs T pad Cf cf
  obtain ⟨_,_,hμ⟩ := arr_probe_density P Bs T pad Cf cf
  intro Cl ml Ct mt
  let R := 1024*(C+D)+D*B
  refine ⟨R,1,by unfold R; positivity,one_pos,m+14,n+nD+3,?_⟩
  intro F N L hn h ho
  let b := false
  obtain ⟨hhat,hprob,_,hden⟩ := hDens F N L.I.a (by omega) h
  haveI : IsProbabilityMeasure (curJointLaw F N L.I.a) := by
    let f : arr_hat_Space N → Config N := fun p => shift p.1 p.2
    have hf : Measurable f := by unfold f shift; fun_prop
    have hmap := (cur_joint_array_maps L.I.a P hP Bs T pad Cf cf h hhat hprob (fun z => (hden z).1)).2
    letI : IsProbabilityMeasure (RepulsiveChaos.markLaw F.E.f L.I.a) := (hμ F N _ h).2.2.2
    constructor
    rw [← Set.preimage_univ (f := f),← Measure.map_apply hf MeasurableSet.univ,hmap]
    exact measure_univ (μ := Measure.pi fun _ : Fin N => RepulsiveChaos.markLaw F.E.f L.I.a)
  let ν := curJointLaw F N L.I.a
  let l := logScale N
  have hl : 1 ≤ l := st_logScale_one h.two
  have hll := zero_lt_one.trans_le hl
  have hp := (tut_log_le_p N (by have := h.two; omega)).2
  have hp' : 0 < likelihoodScale N := zero_lt_one.trans_le hp
  obtain ⟨G,hG,hg⟩ := w2_hat_ext_palette ν (2*a) hp ((C*l^m+D)*likelihoodScale N) (by positivity)
    (fun c : arr_ExtColour N => fun p : arr_hat_Space N => w2_hat_ExtFixed F L false χ κ (C*l^m) (D*(B*l^14))
      (arr_ext_J c) (arr_ext_K c) (shift p.1 p.2) (arr_hat_y F L χ p.1 (shift p.1 p.2)))
    (fun c => hfix F N L (by omega) h ⟨_,ho⟩ _ _ (by
      apply Finset.disjoint_left.mpr
      intro i hi hk
      exact Bool.false_ne_true ((Finset.mem_filter.mp hk).2.1.symm.trans (Finset.mem_filter.mp hi).2)))
  refine cur_offgood_of_joint L.I.a a P hP Bs T pad Cf cf h hhat hprob Gᶜ hG.1.compl _ ?_ ?_
  swap
  · simpa only [neg_mul] using hG.2
  intro Zh ξ hG'
  dsimp only
  intro S₀ _ _
  obtain ⟨O,hO,Bad,Del,hd,hs⟩ := hg (Zh,ξ) (by simpa using hG')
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
