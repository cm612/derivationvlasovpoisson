module

public import ChaosF.Section7.Proofs.ArrSparseMatch
public import ChaosF.Section7.Proofs.ArrSparseBatch

/-! # Common deletions for the sparse matching tests -/

@[expose] public section
namespace ChaosF.Proofs
open Set S6 S7 MeasureTheory Classical

def arr_SparseTests {N : ℕ} (F : Pred) (L : Restart N) (b : Bool) (Z : Config N)
    (κ K : ℝ) (S : Finset (Fin N)) : Prop :=
  ∃ D : Finset (Fin N), (∀ i ∈ S, i ∉ D) ∧
    ∀ z ∈ Icc (F.E.ε N) (scRho N), ∀ y ∈ Icc (scRf N) (scTau N), ∀ u ∈
      Icc (y/scTau N) (8*logScale N^2), arr_SparseAt F L b Z D κ K z y u

theorem arr_sparse_event (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ)
    (hκ : 1 ≤ κ) (ha : 0 < a) :
    OnArray P Bs T pad Cf cf a fun F L b Z _ Λ _ _ S => arr_SparseTests F L b Z κ Λ S := by
  intro Cl ml Ct mt
  obtain ⟨B,hB,r,N₁,hbatch⟩ := arr_sparse_batch P hP Bs T pad Cf cf κ (a+1)
    hκ (by linarith) Cl ml
  obtain ⟨J,hJ,N₂,hgrid⟩ := arr_tube_grid
  obtain ⟨N₃,hcomb⟩ := arr_grid_combine a 15
  let C := B*(J+256)
  refine ⟨C,1,by dsimp [C]; positivity,one_pos,r+3,N₁+N₂+N₃,?_⟩
  intro F N L b hN h hok
  let μ := productLaw F.E.f (L.I.from' b) N
  let l := logScale N
  let p := likelihoodScale N
  have hl : 1 ≤ l := st_logScale_one h.two
  have hp : 0 ≤ p := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hh : 0 ≤ L.I.h := by
    rcases hok.level with ho|hi
    · rw [ho.1]; unfold sch1 powScale; positivity
    · rw [hi.1]; unfold scH powScale; positivity
  obtain ⟨K,hK,hK',hpar,hcover⟩ := hgrid N (by omega) h.two F.E h.env.beta
  let R := K.filter fun q => q.2.1 ≤ scTau N ∧ q.2.2 ≤ 16*l^2
  have hR : (R.card:ℝ) ≤ K.card := Nat.cast_le.mpr (Finset.card_filter_le _ _)
  let Q (q : ℝ × ℝ × ℝ) (Z : Config N) (D : Finset (Fin N)) :=
    arr_SparseAt F L b Z D κ (B*l^r) q.1 q.2.1 q.2.2
  have he (q : ℝ × ℝ × ℝ) (hq : q ∈ R) :
      ∃ G : Set (Config N), SampleGood (a+1) 1 μ G ∧ ∀ Z ∈ G,
        ∃ D : Finset (Fin N), (D.card:ℝ) ≤ B*l^r*p ∧ Q q Z D := by
    obtain ⟨hk,ht,hv⟩ := Finset.mem_filter.mp hq
    obtain ⟨hz,hy,hu⟩ := hpar q hk
    exact hbatch F N L b (by omega) h hok _ hz _ _ hy.1 ht hu hv
  obtain ⟨G,hG,hgood⟩ := hcomb N (by omega) _ R (hR.trans hK') μ (B*l^r*p) Q he
  refine ⟨G,hG,?_⟩
  intro Z hZ S₀ _ _
  obtain ⟨D,hD,hD'⟩ := hgood Z hZ
  refine ⟨D,hD.trans ?_,?_⟩
  · change _ ≤ C*l^(r+3)*p
    calc
      _ ≤ J*l^3*(B*l^r*p) := mul_le_mul_of_nonneg_right (hR.trans hK) (by positivity)
      _ = (B*J)*l^(r+3)*p := by rw [pow_add]; ring
      _ ≤ _ := by dsimp [C]; gcongr; linarith
  intro S hS
  refine ⟨D,fun _ hi => (Finset.mem_sdiff.mp (hS hi)).2,?_⟩
  intro z hz y hy u hu
  have hn : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by have := h.two; omega)
  have ht : scTau N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num [eta])
  have hy₀ := (show 0 ≤ scRf N from Real.rpow_nonneg (Nat.cast_nonneg _) _).trans hy.1
  have hz₀ := (show 0 ≤ F.E.ε N from Real.rpow_nonneg (Nat.cast_nonneg _) _).trans hz.1
  have hu₀ := (div_nonneg hy₀ (hy₀.trans hy.2)).trans hu.1
  obtain ⟨q,hq,hz₁,hz₂,hy₁,hy₂,hu₁,hu₂,hcut⟩ :=
    hcover z hz y ⟨hy.1,hy.2.trans (ht.trans hn)⟩ u hu.1 (hu.2.trans (le_max_right _ _))
  have hq' : q ∈ R := Finset.mem_filter.mpr ⟨hq,hcut hy.2,hu₂.trans (by
    change 2*u ≤ 16*logScale N^2
    linarith only [hu.2])⟩
  obtain ⟨D',hd,hm⟩ := hD' q hq'
  have hle : 256*(B*l^r) ≤ C*l^(r+3) := by
    rw [← mul_assoc]
    exact mul_le_mul (by dsimp [C]; nlinarith) (pow_le_pow_right₀ hl (by omega))
      (by positivity) (by dsimp [C]; positivity)
  exact arr_sparse_round hm hd (by linarith) (by change 0 ≤ B*l^r; positivity) hle hh
    hz₀ hz₁ hz₂ hy₀ hu₀ hy₁ hy₂ hu₁ hu₂ (hcut hy.2)

end ChaosF.Proofs
