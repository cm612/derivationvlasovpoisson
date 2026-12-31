module

public import RieszChaos.ProofsB.Cut.AsmRefMoments
public import RieszChaos.ProofsB.Cut.AsmRefRemainder

@[expose] public section
namespace RieszChaos.ProofsB

open Set Filter
open scoped BigOperators

/-- A fixed polynomial bound of the raw shell on its two marked states
suffices to control arbitrarily high powers in the reference cutoff tail. -/
def cut_asm_ref_raw_envelope (D : CutTrial) : Prop :=
  ∃ k : ℕ, ∃ A e : ℝ, 0 ≤ A ∧
    ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T, ∀ n : ℕ, 0 < n →
      ∀ i j : Fin N, i ≠ j → ∀ u ∈ Icc 0 (signH D.row N), ∀ Z : Config N,
        |cut_raw D n N s i j u Z| ≤ A*(N:ℝ)^e*
          (japaneseBracket (Z i)^k+japaneseBracket (Z j)^k)

set_option maxHeartbeats 650000 in
/-- Polynomial domination of the exact weighted edge tail. A large
relative speed forces at least one large initial bracket. -/
theorem cut_asm_ref_tail_point (D : CutTrial) (hg : SgcPath D.α D.T D.g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 2 ≤ N → ∀ s ∈ profileTimeInterval D.T,
      ∀ R : ℝ, 0 < R → ∀ n k p : ℕ, ∀ A : ℝ, 0 ≤ A →
        ∀ (i j : Fin N) (u : ℝ) (Z : Config N),
          |cut_raw D n N s i j u Z| ≤ A*(japaneseBracket (Z i)^k+japaneseBracket (Z j)^k) →
          cut_asm_ref_tail_weight D n N s R i j u Z ≤
            12*C*A*(N:ℝ)/(R/2)^p * (∑ l : Fin N, japaneseBracket (Z l)^(k+p+1)) := by
  obtain ⟨C,hC,H⟩ := cut_asm_visit_multiplier_bound D hg
  refine ⟨C,hC,?_⟩
  intro N hN s hs R hR n k p A hA i j u Z hL
  let E := cut_twoVisitFactors i j
  let J (l : Fin N) := japaneseBracket (Z l)
  have hNE : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0,by omega⟩,Finset.mem_univ _⟩
  obtain ⟨q,_,hq⟩ := Finset.exists_max_image Finset.univ J hNE
  let M := J q
  have hM (l : Fin N) : J l ≤ M := hq l (Finset.mem_univ _)
  have hM₁ : 1 ≤ M := RieszChaos.Proofs.pr_jb_one_le _
  have hM₀ : 0 ≤ M := zero_le_one.trans hM₁
  have hR₀ : 0 < (R/2)^p := by positivity
  let tail (e : Fin N × Bool) :=
    |cut_asm_visit_multiplier D N s (Z (cut_twoVisitMark i j e.2)) (Z e.1) -
        cut_asm_visit_clip D N s R (Z (cut_twoVisitMark i j e.2)) (Z e.1)|
  have htail (e : Fin N × Bool) : tail e ≤ 3*C*M*(M^p/(R/2)^p) := by
    let z := Z (cut_twoVisitMark i j e.2)
    let w := Z e.1
    let W := ‖velocity z-velocity w‖
    have hW : W ≤ 2*M := by
      exact (norm_sub_le _ _).trans (by
        have h₁ := (cut_asm_velocity_bracket z).trans (hM (cut_twoVisitMark i j e.2))
        have h₂ := (cut_asm_velocity_bracket w).trans (hM e.1)
        linarith only [h₁,h₂])
    have hS : switchS D.row N z w ∈ Icc (0:ℝ) 1 := by unfold switchS; split_ifs <;> norm_num
    change |cut_asm_visit_multiplier D N s z w-cut_asm_visit_clip D N s R z w| ≤ _
    unfold cut_asm_visit_clip
    change |cut_asm_visit_multiplier D N s z w-
      (if W ≤ R then cut_asm_visit_multiplier D N s z w else 0)| ≤ _
    by_cases hv : W ≤ R
    · rw [if_pos hv,sub_self,abs_zero]
      positivity
    · rw [if_neg hv,sub_zero]
      have hp : 1 ≤ M^p/(R/2)^p := by
        rw [le_div_iff₀ hR₀,one_mul]
        exact pow_le_pow_left₀ (by positivity) (by linarith [lt_of_not_ge hv]) _
      calc
        _ ≤ C*switchS D.row N z w*(1+W) := H N hN s hs z w
        _ ≤ C*1*(3*M) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left hS.2 hC)
            (by linarith only [hW,hM₁]) (by positivity) (by positivity)
        _ = 3*C*M := by ring
        _ ≤ _ := le_mul_of_one_le_right (by positivity) hp
  have hL' : |cut_raw D n N s i j u Z| ≤ 2*A*M^k := by
    refine hL.trans ?_
    change A*(J i^k+J j^k) ≤ _
    calc
      _ ≤ A*(M^k+M^k) := mul_le_mul_of_nonneg_left
        (add_le_add (pow_le_pow_left₀ (by positivity [japaneseBracket_pos (Z i)]) (hM i) _)
          (pow_le_pow_left₀ (by positivity [japaneseBracket_pos (Z j)]) (hM j) _)) hA
      _ = _ := by ring
  have hcE : (E.card:ℝ) ≤ 2*N := by
    have hc : E.card ≤ 2*N := (Finset.card_le_univ E).trans (by simp [Nat.mul_comm])
    exact_mod_cast hc
  have hsum : (∑ e ∈ E, tail e) ≤ (2*(N:ℝ))*(3*C*M*(M^p/(R/2)^p)) := by
    calc
      _ ≤ ∑ _e ∈ E, 3*C*M*(M^p/(R/2)^p) := Finset.sum_le_sum fun e _ => htail e
      _ = (E.card:ℝ)*(3*C*M*(M^p/(R/2)^p)) := by simp [nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hcE (by positivity)
  have hPow : M^(k+p+1) ≤ ∑ l : Fin N, J l^(k+p+1) := by
    exact Finset.single_le_sum (fun l _ => pow_nonneg (japaneseBracket_pos (Z l)).le _) (Finset.mem_univ q)
  change |cut_raw D n N s i j u Z| * (∑ e ∈ E, tail e) ≤
    12*C*A*(N:ℝ)/(R/2)^p * (∑ l : Fin N, J l^(k+p+1))
  calc
    _ ≤ (2*A*M^k)*((2*(N:ℝ))*(3*C*M*(M^p/(R/2)^p))) :=
      mul_le_mul hL' hsum (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
    _ = 12*C*A*(N:ℝ)/(R/2)^p*M^(k+p+1) := by rw [pow_add,pow_add,pow_one]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hPow (by positivity)

end RieszChaos.ProofsB
