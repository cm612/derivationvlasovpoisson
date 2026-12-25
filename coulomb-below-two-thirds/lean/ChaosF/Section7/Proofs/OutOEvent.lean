module

public import ChaosF.Section7.Proofs.OutOFixed
public import ChaosF.Section7.Proofs.ArrExtRecover

/-! # The common array event for the receiver prices -/

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7 Classical

open scoped ENNReal

abbrev out_o_Row (N : ℕ) := Finset (Fin N) → Config N → Phase → ℝ

structure out_o_Good {N : ℕ} (F : Pred) (L : Restart N) (b : Bool) (R : out_o_Row N) (a E : ℝ) : Prop where
  meas : ∀ J, Measurable (Function.uncurry (R J))
  dep : ∀ J X Y, (∀ i ∈ J, X i = Y i) → R J X = R J Y
  cap : ∀ J Z x, 0 ≤ R J Z x ∧ R J Z x ≤ (N:ℝ)^3
  mean : ∀ J, SampleGood a 1 (productLaw F.E.f (L.I.from' b) N)
    {Z | (∫⁻ x, ENNReal.ofReal (R J Z x) ∂RepulsiveChaos.markLaw F.E.f (L.I.from' b)) ≤
      ENNReal.ofReal (E*logScale N^3*L.sq)}

def out_o_Event {N : ℕ} (F : Pred) (L : Restart N) (b : Bool) (Y : out_o_Row N)
    (Z : Config N) (κ A : ℝ) (S : Finset (Fin N)) : Prop :=
  ∃ C ∈ Ioc 0 A, ∃ X ∈ Ioc 0 A, ∃ (B : arr_ExtColour N → Prop)
    (D : arr_ExtColour N → Finset (Fin N)),
    (∀ c, ¬B c → out_o_Fixed F L b (Y (arr_ext_J c) Z) κ C X (arr_ext_J c) (arr_ext_K c) Z (D c)) ∧
    ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, (∑ c, if B c ∨ i ∈ D c ∨ j ∈ D c ∨ k ∈ D c
      then (1:ℝ) else 0) ≤ (Fintype.card (arr_ExtColour N):ℝ)/256

theorem out_o_event (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ)
    (E : ℝ) (hE : 0<E) (hκ : 0 < κ) (ha : 0 < a) :
    ∃ R : ℝ, 0<R ∧ ∃ m n : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N) (b : Bool), n ≤ N →
      F.Setup (L.I.from' b) P Bs T pad Cf cf N → (∃ A, L.Ok F A) →
      ∀ Y : out_o_Row N, out_o_Good F L b Y (a+1024+1+1) E →
        ∃ G : Set (Config N), SampleGood a 1 (productLaw F.E.f (L.I.from' b) N) G ∧
          ∀ Z ∈ G, ∃ O : Finset (Fin N), (O.card:ℝ) ≤ R*logScale N^m*likelihoodScale N ∧
            ∀ S : Finset (Fin N), (∀ i ∈ S, i ∉ O) → out_o_Event F L b Y Z κ (R*logScale N^m) S := by
  obtain ⟨C,D,B,hC,hD,hB,m,n,hfix⟩ := out_o_fixed P hP Bs T pad Cf cf κ
    (a+1024) E hE hκ (by linarith)
  obtain ⟨_,_,hμ⟩ := arr_probe_density P Bs T pad Cf cf
  let R := 1024*(C+D)+D*B
  refine ⟨R,by unfold R; positivity,m+14,n,?_⟩
  intro F N L b hn h ho Y hY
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
    (fun (c : arr_ExtColour N) Z => out_o_Fixed F L b (Y (arr_ext_J c) Z) κ (C*l^m) (D*(B*l^14))
      (arr_ext_J c) (arr_ext_K c) Z)
    (fun c => hfix F N L b hn h ho _ _ (by
      apply Finset.disjoint_left.mpr
      intro i hi hk
      exact Bool.false_ne_true ((Finset.mem_filter.mp hk).2.1.symm.trans (Finset.mem_filter.mp hi).2)) _
      (hY.meas _) (hY.dep _) (hY.cap _) (hY.mean _))
  refine ⟨G,hG,?_⟩
  intro Z hZ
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
  exact fun i hi j hj k hk => hs i (hS i hi)
    j (hS j hj) k (hS k hk)

end ChaosF.Proofs
