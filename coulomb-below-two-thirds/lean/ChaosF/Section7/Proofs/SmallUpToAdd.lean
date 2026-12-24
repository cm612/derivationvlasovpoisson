module
public import ChaosF.Section7.RestartDefs
public import Mathlib.Tactic

@[expose] public section
namespace ChaosF.Proofs
open Set Finset
open ChaosF.S6 ChaosF.S7
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

theorem sum_filter_union_le_nonneg {ι : Type*} (s : Finset ι) (p q : ι→Prop)
    [DecidablePred p] [DecidablePred q] (f : ι→ℝ) (hf : ∀ i∈s,0≤f i) :
    ∑ i∈s.filter (fun i => p i∨q i),f i≤∑ i∈s.filter p,f i+∑ i∈s.filter q,f i := by
  rw [Finset.sum_filter,Finset.sum_filter,Finset.sum_filter,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  by_cases hp : p i <;> by_cases hq : q i <;> simp [hp,hq,hf i hi]

theorem tiny_half (n : ℝ) (hn : 1≤n) (c c' M : ℝ) (hM : 0≤M)
    (hc : 2*c≤c') (h2 : 2≤n^c) : n^(-c')*M≤(n^(-c)*M)/2 := by
  have hn0 : 0<n := by linarith
  have hsmall : n^(-c)≤1/2 := by
    rw [Real.rpow_neg hn0.le]
    exact inv_le_comm₀ (by positivity) (by norm_num) |>.2 (by simpa using h2)
  have hh : n^(-c')≤n^(-c)*n^(-c) := by
    rw [←Real.rpow_add hn0]
    exact Real.rpow_le_rpow_of_exponent_le hn (by linarith)
  calc
    _ ≤ (n^(-c)*n^(-c))*M := mul_le_mul_of_nonneg_right hh hM
    _ ≤ (n^(-c)*(1/2))*M := by gcongr
    _ = _ := by ring

theorem smallUpTo_add_proof {F : Pred} {N : ℕ} {L : Restart N} {Z : ℝ → Config N} {U : Fin N → ℝ → Pos} {κ K c' Λ Λ' c c₁ c₂ : ℝ} {S : Finset (Fin N)} {X X' : Bool → ℝ → Fin N → Fin N → ℝ}
    (hN : 1 ≤ N) (hh : 0 ≤ L.I.h) (hP : 0 ≤ L.I.P) (hs : 0 ≤ sStar2 F.E N) (hΛ : 0 ≤ Λ) (hΛ' : 0 ≤ Λ') (hc₁ : 2 * c ≤ c₁) (hc₂ : 2 * c ≤ c₂) (h2 : 2 ≤ (N : ℝ) ^ c)
    (hmu : ∀ back, ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 0 ≤ mu F L Z back i j * mk F L Z back i j) (hX : ∀ back z, ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 0 ≤ X back z i j) (hX' : ∀ back z, ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 0 ≤ X' back z i j)
    (h₁ : SmallUpTo F L Z U κ K c' Λ c₁ S X) (h₂ : SmallUpTo F L Z U κ K c' Λ' c₂ S X') : SmallUpTo F L Z U κ K c' (Λ + Λ') c S fun back z i j => X back z i j + X' back z i j := by
  classical
  obtain ⟨Q₁,hQ₁,hcheap₁,hsum₁⟩ := h₁
  obtain ⟨Q₂,hQ₂,hcheap₂,hsum₂⟩ := h₂
  let Q := fun i j => Q₁ i j∨Q₂ i j
  have hn : (1:ℝ)≤N := by exact_mod_cast hN
  have hp : 0≤likelihoodScale N := by unfold likelihoodScale; positivity
  have htiny₁ : tiny L c₁≤tiny L c/2 := tiny_half N hn c c₁ _ (mul_nonneg hp hh) hc₁ h2
  have htiny₂ : tiny L c₂≤tiny L c/2 := tiny_half N hn c c₂ _ (mul_nonneg hp hh) hc₂ h2
  refine ⟨Q,fun i j h => h.elim (fun h => Or.inl (hQ₁ i j h)) (fun h => Or.inr (hQ₂ i j h)),?_,?_⟩
  · intro back
    let f := fun i j => mu F L Z back i j*mk F L Z back i j*|pairWork F L Z U back i j|
    have hnon (i : Fin N) (hi : i∈S) (j : Fin N) (hj : j∈S.erase i) : 0≤f i j := by
      exact mul_nonneg (hmu back i hi j (mem_of_mem_erase hj) (fun h => (ne_of_mem_erase hj) h.symm)) (abs_nonneg _)
    have heq : ∑ i∈S, ∑ j∈(S.erase i).filter (Q i), f i j ≤
        (∑ i∈S, ∑ j∈(S.erase i).filter (Q₁ i),f i j) +
          ∑ i∈S, ∑ j∈(S.erase i).filter (Q₂ i),f i j := by
      rw [←Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i hi
      exact sum_filter_union_le_nonneg _ _ _ _ (hnon i hi)
    change ∑ i∈S, ∑ j∈@Finset.filter _ (Q i) (fun a => Classical.propDecidable (Q i a)) (S.erase i), f i j ≤ _
    have hfilt (i : Fin N) : @Finset.filter _ (Q i) (fun a => Classical.propDecidable (Q i a)) (S.erase i) = (S.erase i).filter (Q i) := Finset.filter_congr_decidable _ _ _
    simp_rw [hfilt]
    refine heq.trans ?_
    have h1 := hcheap₁ back
    have h2' := hcheap₂ back
    change (∑ i∈S, ∑ j∈(S.erase i).filter (Q₁ i),f i j)≤Λ*(L.I.P*sStar2 F.E N)+tiny L c₁ at h1
    change (∑ i∈S, ∑ j∈(S.erase i).filter (Q₂ i),f i j)≤Λ'*(L.I.P*sStar2 F.E N)+tiny L c₂ at h2'
    linarith
  · intro back z hz
    let Kp := Kept F L Z K c' S Q
    let Kp₁ := Kept F L Z K c' S Q₁
    let Kp₂ := Kept F L Z K c' S Q₂
    let W := fun i j => Ww F L back (Z (L.I.from' back)) (yv F L Z U back) κ z (Icc L.I.b L.T') i j
    have hW (i j : Fin N) : 0≤W i j := by
      unfold W Ww RepulsiveChaos.charge
      split <;> positivity
    have hsub₁ (i : Fin N) : (S.erase i).filter (Kp i) ⊆ (S.erase i).filter (Kp₁ i) := by
      intro j hj
      obtain ⟨hj,hk⟩ := Finset.mem_filter.mp hj
      refine Finset.mem_filter.mpr ⟨hj,?_,hk.2.1,hk.2.2⟩
      exact fun h => hk.1 (Or.inl h)
    have hsub₂ (i : Fin N) : (S.erase i).filter (Kp i) ⊆ (S.erase i).filter (Kp₂ i) := by
      intro j hj
      obtain ⟨hj,hk⟩ := Finset.mem_filter.mp hj
      refine Finset.mem_filter.mpr ⟨hj,?_,hk.2.1,hk.2.2⟩
      exact fun h => hk.1 (Or.inr h)
    have hsum₁' : ∑ i∈S,∑ j∈(S.erase i).filter (Kp i),W i j*X back z i j ≤ tiny L c₁ := by
      refine (Finset.sum_le_sum fun i hi => Finset.sum_le_sum_of_subset_of_nonneg (hsub₁ i)
        (fun j hj _ => mul_nonneg (hW i j) (hX back z i hi j (mem_of_mem_erase (Finset.mem_filter.mp hj).1)
          (fun h => (ne_of_mem_erase (Finset.mem_filter.mp hj).1) h.symm)))).trans (hsum₁ back z hz)
    have hsum₂' : ∑ i∈S,∑ j∈(S.erase i).filter (Kp i),W i j*X' back z i j ≤ tiny L c₂ := by
      refine (Finset.sum_le_sum fun i hi => Finset.sum_le_sum_of_subset_of_nonneg (hsub₂ i)
        (fun j hj _ => mul_nonneg (hW i j) (hX' back z i hi j (mem_of_mem_erase (Finset.mem_filter.mp hj).1)
          (fun h => (ne_of_mem_erase (Finset.mem_filter.mp hj).1) h.symm)))).trans (hsum₂ back z hz)
    change ∑ i∈S,∑ j∈(S.erase i).filter (Kp i),W i j*(X back z i j+X' back z i j)≤tiny L c
    simp_rw [mul_add,Finset.sum_add_distrib]
    linarith

end ChaosF.Proofs
