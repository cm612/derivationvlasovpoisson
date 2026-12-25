module

public import ChaosF.Section7.Proofs.ArrVisitTrim

/-! # Trimming rare visit bins -/

@[expose] public section

namespace ChaosF.Proofs

open Set S6 S7 Classical

private theorem arr_visit_bin_ceil {C p x y : ℝ} (hC : 0 < C)
    (hpy : p ≤ y) (hxy : x ≤ y) (hy : 1 ≤ y) :
    (2 : ℝ) * (⌈C * (p + x)⌉₊ : ℝ) ≤ (4*C+2)*y := by
  have hnon : 0 ≤ C * (2*y) := by positivity
  have hm := Nat.ceil_le_ceil (mul_le_mul_of_nonneg_left (add_le_add hpy hxy) hC.le)
  have hm' : (⌈C*(p+x)⌉₊ : ℝ) ≤ (⌈C*(2*y)⌉₊ : ℝ) := by
    exact_mod_cast (show ⌈C*(p+x)⌉₊ ≤ ⌈C*(2*y)⌉₊ from by
      simpa only [two_mul] using hm)
  nlinarith only [hm', Nat.ceil_lt_add_one hnon, hy]

theorem arr_visit_bins {N : ℕ} (F : Pred) (L : Restart N) (back : Bool)
    (Z : Config N) (κ C : ℝ) (hC : 0<C) (hN : 2≤N) (K : Finset (ℝ × ℝ))
    (hk : ∀ p ∈ K, Z ∉ arr_visit_bad F L back κ p.1 p.2
      ⌈C*(likelihoodScale N + (N:ℝ)^2*scTau N*p.1^2*p.2^4)⌉₊) :
    ∃ O : Finset (Fin N), (O.card:ℝ) ≤ K.card * (4*C+2) * likelihoodScale N ∧
      ∀ S ⊆ Oᶜ, ∀ p ∈ K,
      let A := (S ×ˢ S).filter fun e =>
        Fine F L back Z (ypos F L back Z) κ p.1 (Icc L.I.b L.T') e.1 e.2 ∧
          spd F L back Z e.1 e.2 ≤ 2*p.2
      ∀ D : ℕ, (∀ i, (A.filter fun e => e.1=i ∨ e.2=i).card ≤ D) →
        (A.card:ℝ) ≤ (4*C+2)*((N:ℝ)^2*scTau N*p.1^2*p.2^4)*D := by
  let P := likelihoodScale N
  let x (p : ℝ × ℝ) := (N:ℝ)^2*scTau N*p.1^2*p.2^4
  let k (p : ℝ × ℝ) := ⌈C*(P+x p)⌉₊
  let A (S : Finset (Fin N)) (p : ℝ × ℝ) := (S ×ˢ S).filter fun e =>
    Fine F L back Z (ypos F L back Z) κ p.1 (Icc L.I.b L.T') e.1 e.2 ∧
      spd F L back Z e.1 e.2 ≤ 2*p.2
  have hP : 1 ≤ P := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ N by omega))
    (by norm_num [eta])
  have htrim (p : ℝ × ℝ) (hp : p ∈ K) :
      ∃ O : Finset (Fin N), O.card ≤ 2*k p ∧
        ∀ e ∈ A Finset.univ p, e.1 ∈ O ∨ e.2 ∈ O :=
    (arr_visit_trim F L back Z κ p.1 p.2 (k p) (hk p hp) Finset.univ).1
  let B := K.filter fun p => x p ≤ P
  have hselect (p : ℝ × ℝ) (hp : p ∈ B) := htrim p (Finset.mem_filter.mp hp).1
  choose Q hQcard hQcover using hselect
  let O := B.attach.biUnion fun p => Q p p.property
  refine ⟨O, ?_, ?_⟩
  · calc
      (O.card:ℝ) ≤ ∑ p ∈ B.attach, ((Q p p.property).card : ℝ) := by
        exact_mod_cast (Finset.card_biUnion_le (s := B.attach) (t := fun p => Q p p.property))
      _ ≤ ∑ _ ∈ B.attach, (4*C+2)*P := Finset.sum_le_sum fun p _ => by
        have hQ : ((Q p p.property).card:ℝ) ≤ 2 * (k p : ℝ) := by
          exact_mod_cast hQcard p p.property
        exact hQ.trans (arr_visit_bin_ceil hC le_rfl (Finset.mem_filter.mp p.property).2 hP)
      _ = B.card * (4*C+2) * P := by
        simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_attach]
        ring
      _ ≤ K.card * (4*C+2) * P := by
        have hBK : (B.card:ℝ) ≤ K.card := by
          exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _ : B ⊆ K)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBK (by positivity))
          (by linarith)
  · intro S hS p hp A₀ D hD
    change ((A S p).card:ℝ) ≤ (4*C+2)*x p*D
    by_cases hs : x p ≤ P
    · have hpB : p ∈ B := Finset.mem_filter.mpr ⟨hp,hs⟩
      have hempty : A S p = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro e he
        obtain ⟨hprod,hfine⟩ := Finset.mem_filter.mp he
        obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp hprod
        have heU : e ∈ A Finset.univ p :=
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_univ _⟩,hfine⟩
        have hsub : Q p hpB ⊆ O := fun i hi =>
          Finset.mem_biUnion.mpr ⟨⟨p,hpB⟩,Finset.mem_attach _ _,hi⟩
        rcases hQcover p hpB e heU with hi | hi
        · exact Finset.mem_compl.mp (hS h₁) (hsub hi)
        · exact Finset.mem_compl.mp (hS h₂) (hsub hi)
      rw [hempty, Finset.card_empty, Nat.cast_zero]
      dsimp [x]
      have hτ : 0 ≤ scTau N := by unfold scTau powScale; positivity
      positivity
    · have hx : P ≤ x p := le_of_lt (lt_of_not_ge hs)
      have ht := (arr_visit_trim F L back Z κ p.1 p.2 (k p) (hk p hp) S).2 D hD
      have ht' : ((A S p).card:ℝ) ≤ 2 * (k p : ℝ) * D := by exact_mod_cast ht
      exact ht'.trans (mul_le_mul_of_nonneg_right
        (arr_visit_bin_ceil hC hx le_rfl (hP.trans hx)) (Nat.cast_nonneg D))

end ChaosF.Proofs
