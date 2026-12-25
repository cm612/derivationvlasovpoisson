module

public import ChaosF.Section7.Proofs.ArrDirectLarge
public import ChaosF.Section7.Proofs.ArrDirectMiddle
public import ChaosF.Section7.Proofs.ArrDirectSmall

/-! # Joint boundary classes, with or without a third label -/

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7 Classical
open scoped ENNReal

theorem arr_direct_prob (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ : ℝ)
    (hκ : 0 < κ) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N) (b : Bool),
      n₀ ≤ N → F.Setup (L.I.from' b) P Bs T pad Cf cf N → (∃ A, L.Ok F A) →
      ∀ (X : (Fin (n+2) → Phase) → ℝ) (M : ℝ),
      arr_DFactor N (RepulsiveChaos.markLaw F.E.f (L.I.from' b)) X M →
      ∀ p, arr_DValid N F p → arr_DProb F L b κ X p M C := by
  obtain ⟨A,hA,n₁,h₁⟩ := arr_direct_large P hP Bs T pad Cf cf κ hκ n
  obtain ⟨B,hB,n₂,h₂⟩ := arr_direct_middle P hP Bs T pad Cf cf κ hκ n
  obtain ⟨C,hC,n₃,h₃⟩ := arr_direct_small P hP Bs T pad Cf cf κ hκ n
  refine ⟨A+B+C,by positivity,n₁+n₂+n₃,?_⟩
  intro F N L b hn h ho X M hx p hp
  obtain ⟨hz,hu,hy,ht⟩ := arr_dvalid_pos h.two hp
  have hM := hx.1
  have hm : 0 ≤ arr_DMass N p M := by unfold arr_DMass; positivity
  have hmono (D : ℝ) (hd : 0 < D) (hd' : D ≤ A+B+C)
      (he : arr_DProb F L b κ X p M D) : arr_DProb F L b κ X p M (A+B+C) :=
    arr_dprob_of_le (mul_nonneg hd.le hm) (mul_le_mul_of_nonneg_right hd' hm) he
  rcases le_total (scRf N) p.2.1 with hl|hl
  · exact hmono A hA (by linarith) (h₁ F N L b (by omega) h ho X M hx p hp hl)
  rcases le_or_gt p.1.1 p.2.1 with hs|hs
  · exact hmono B hB (by linarith) (h₂ F N L b (by omega) h ho X M hx p hp hs hl)
  exact hmono C hC (by linarith) (h₃ F N L b (by omega) h ho X M hx p hp hs)

def arr_DCount {n N : ℕ} (F : Pred) (L : Restart N) (b : Bool) (Z : Config N)
    (O : Finset (Fin N)) (κ C : ℝ) (X : (Fin (n+2) → Phase) → ℝ) (M : ℝ)
    (K : Finset arr_Scales) : Prop :=
  ∀ p ∈ K, ∀ U : Finset (Fin (n+2) → Fin N), (∀ e ∈ U, ∀ i, e i ∉ O) →
    (∀ e ∈ U, Function.Injective e ∧ arr_DHit F L b κ X p e Z) →
    ∀ D : ℕ, (∀ v, (U.filter fun e => ∃ i, e i = v).card ≤ D) →
    (U.card:ℝ) ≤ C * arr_DMass N p M * D

theorem arr_direct_class (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ)
    (hκ : 0 < κ) (ha : 0 < a) (n : ℕ) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∃ m n₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N) (b : Bool),
      n₀ ≤ N → F.Setup (L.I.from' b) P Bs T pad Cf cf N → (∃ R, L.Ok F R) →
      ∀ (X : (Fin (n+2) → Phase) → ℝ) (M : ℝ),
      arr_DFactor N (RepulsiveChaos.markLaw F.E.f (L.I.from' b)) X M →
      ∃ G : Set (Config N), SampleGood a 1 (productLaw F.E.f (L.I.from' b) N) G ∧
        ∀ Z ∈ G, ∃ O : Finset (Fin N), (O.card:ℝ) ≤ A*logScale N^m*likelihoodScale N ∧
          ∃ K, arr_DGrid N F.E K ∧ (K.card:ℝ) ≤ B*logScale N^4 ∧
            arr_DCount F L b Z O κ A X M K := by
  obtain ⟨B,hB,n₁,hgrid⟩ := arr_direct_grid
  obtain ⟨R,hR,n₂,hprob⟩ := arr_direct_prob P hP Bs T pad Cf cf κ hκ n
  obtain ⟨C,hC,m,n₃,hclass⟩ := stg_class_z n a ha 22 B 4
  obtain ⟨_,_,hμ⟩ := arr_probe_density P Bs T pad Cf cf
  refine ⟨C+C*R,B,by positivity,hB,m,n₁+n₂+n₃,?_⟩
  intro F N L b hn h ho X M hx
  obtain ⟨K,hg,hcard,hpoly⟩ := hgrid N (by omega) _ h.env.beta
  haveI : IsProbabilityMeasure (RepulsiveChaos.markLaw F.E.f (L.I.from' b)) :=
    (hμ F N _ h).2.2.2
  let μ := productLaw F.E.f (L.I.from' b) N
  haveI : IsProbabilityMeasure μ := by
    change IsProbabilityMeasure (Measure.pi fun _ : Fin N => RepulsiveChaos.markLaw F.E.f (L.I.from' b))
    infer_instance
  let W (p : ↥K) := arr_DHit F L b κ X p.val
  let Y (p : ↥K) := R*arr_DMass N p.val M
  have hm (p : ↥K) : 0 ≤ arr_DMass N p.val M := by
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hg.valid _ p.property
    have ht := hx.1
    have hu : 0 ≤ scBf N := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hr : 0 ≤ scRdir N := by unfold scRdir scRf powScale; positivity
    have hv := hr.trans h₃
    have hw := (div_nonneg hu (by norm_num : (0:ℝ) ≤ 4)).trans h₂.1
    unfold arr_DMass
    positivity
  obtain ⟨G,hG,hgood⟩ := hclass N μ (by omega) (↥K)
    (by simpa only [Fintype.card_coe] using hpoly)
    (by simpa only [Fintype.card_coe] using hcard) W Y (fun p => by
      obtain ⟨h₁,h₂,h₃,h₄⟩ := hg.valid _ p.property
      exact ⟨mul_nonneg hR.le (hm p),hprob F N L b (by omega) h ho X M hx p.val
        ⟨h₁,h₂.1,h₃,h₄⟩⟩)
  refine ⟨G,hG,?_⟩
  intro Z hZ
  obtain ⟨O,hO,hcount,_⟩ := hgood Z hZ
  have hn₁ : (1:ℝ) ≤ N := by exact_mod_cast (show 1≤N by have := h.two; omega)
  have hl := Real.log_nonneg hn₁
  have hl' : Real.log N ≤ logScale N := Real.log_le_log (by linarith)
    (by linarith : (N:ℝ) ≤ 2*N)
  have hp : 0 ≤ likelihoodScale N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  refine ⟨O,hO.trans ?_,K,hg,hcard.trans (by gcongr),?_⟩
  · have hc : C ≤ C+C*R := le_add_of_nonneg_right (by positivity)
    gcongr
  intro p h₁ U havoid hU D hd
  refine (hcount ⟨p,h₁⟩ U havoid hU D hd).trans ?_
  have hv : 0 ≤ arr_DMass N p M := hm ⟨p,h₁⟩
  change C*(R*arr_DMass N p M)*D ≤ _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left hC.le) hv) (Nat.cast_nonneg _)

end ChaosF.Proofs
