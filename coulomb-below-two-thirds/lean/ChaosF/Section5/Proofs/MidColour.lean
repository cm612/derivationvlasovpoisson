module
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic

@[expose] public section
namespace ChaosF.Proofs
open Finset Classical

/-- Uniform Boolean colours satisfy any assignment on a fixed
finite set with probability 2^(-card S). -/
theorem mid_colour_count {ι : Type} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (a : ι→Bool) :
    (∑ c : ι→Bool,if ∀ i∈S,c i=a i then (1:ℝ) else 0)=2^(Fintype.card ι-S.card) := by
  let φ := fun (i : ι) (b : Bool)=>if i∈S then (if b=a i then (1:ℝ) else 0) else 1
  have hprod (c : ι→Bool) : (if ∀ i∈S,c i=a i then (1:ℝ) else 0)=∏ i,φ i (c i) := by
    by_cases hc : ∀ i∈S,c i=a i
    · rw [if_pos hc]
      symm
      exact prod_eq_one fun i _=>by by_cases hi : i∈S <;> simp [φ,hi,hc i]
    · rw [if_neg hc]
      push_neg at hc
      obtain ⟨i,hi,hne⟩ := hc
      symm
      exact prod_eq_zero (mem_univ i) (by simp [φ,hi,hne])
  have hsum : ∑ c : ι→Bool,∏ i,φ i (c i)=∏ i,∑ b : Bool,φ i b := by
    have h := Finset.prod_univ_sum (fun _ : ι=>(univ : Finset Bool)) (fun i b=>φ i b)
    simp only [Fintype.piFinset_univ] at h
    exact h.symm
  have he (i : ι) : (∑ b : Bool,φ i b)=if i∈S then 1 else 2 := by
    by_cases hi : i∈S <;> cases ha : a i <;> simp [φ,hi,ha]
  simp_rw [hprod,hsum,he]
  rw [←prod_filter_mul_prod_filter_not univ (fun i=>i∈S) (fun i=>if i∈S then (1:ℝ) else 2)]
  have h₁ : (∏ i∈univ.filter (fun i=>i∈S),if i∈S then (1:ℝ) else 2)=1 :=
    prod_eq_one fun i hi=>if_pos (mem_filter.mp hi).2
  have h₂ : (∏ i∈univ.filter (fun i=>i∉S),if i∈S then (1:ℝ) else 2)=2^(Fintype.card ι-S.card) := by
    calc
      _ = ∏ _i∈univ.filter (fun i=>i∉S),(2:ℝ) := prod_congr rfl fun i hi=>if_neg (mem_filter.mp hi).2
      _ = _ := by
        rw [prod_const]
        congr 1
        have heq : univ.filter (fun i=>i∉S)=Sᶜ := by ext i; simp
        rw [heq,card_compl]
  rw [h₁,h₂,one_mul]

/-- Three distinct marked labels have probability 1/8 of the
prescribed receiver/source/fresh-mark colour pattern. -/
theorem mid_colour_three_count {N : ℕ} (i j k : Fin N)
    (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
    (∑ c : Fin N→Bool,if c i=true ∧ c k=true ∧ c j=false then (1:ℝ) else 0)=2^(N-3) := by
  let S : Finset (Fin N) := {i,j,k}
  let a := fun l : Fin N=>if l=j then false else true
  have hc : S.card=3 := by simp [S,hij,hik,hjk]
  have he (c : Fin N→Bool) : (c i=true ∧ c k=true ∧ c j=false)↔∀ l∈S,c l=a l := by
    simp [S,a,hij,hjk.symm,hik,and_comm,and_left_comm]
  have hh := mid_colour_count S a
  rw [Fintype.card_fin,hc] at hh
  refine Eq.trans ?_ hh
  apply sum_congr rfl
  intro c _
  by_cases h : ∀ l∈S,c l=a l
  · rw [if_pos ((he c).2 h),if_pos h]
  · rw [if_neg (fun hc=>(h ((he c).1 hc))),if_neg h]

/-- The exact signed colouring identity for distinct triples. -/
theorem mid_colour_three_identity {N : ℕ} (hN : 3≤N)
    (F : Fin N→Fin N→Fin N→ℝ) :
    (∑ i,∑ j,∑ k,if i≠j ∧ i≠k ∧ j≠k then F i j k else 0)=
      8*((2:ℝ)^N)⁻¹*(∑ c : Fin N→Bool,∑ i,∑ j,∑ k,
        if i≠j ∧ i≠k ∧ j≠k ∧ c i=true ∧ c k=true ∧ c j=false then F i j k else 0) := by
  let G := fun (c : Fin N→Bool) i j k=>if i≠j ∧ i≠k ∧ j≠k ∧ c i=true ∧ c k=true ∧ c j=false then F i j k else 0
  have hs : (∑ c,∑ i,∑ j,∑ k,G c i j k)=∑ i,∑ j,∑ k,∑ c,G c i j k := by
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    exact sum_comm
  have hcount (i j k : Fin N) : (∑ c,G c i j k)=2^(N-3)*(if i≠j ∧ i≠k ∧ j≠k then F i j k else 0) := by
    by_cases h : i≠j ∧ i≠k ∧ j≠k
    · have he (c : Fin N→Bool) : G c i j k=(if c i=true ∧ c k=true ∧ c j=false then (1:ℝ) else 0)*F i j k := by
        unfold G
        by_cases hc : c i=true ∧ c k=true ∧ c j=false <;> simp [h.1,h.2.1,h.2.2,hc]
      rw [sum_congr rfl (fun c _=>he c),←sum_mul,mid_colour_three_count i j k h.1 h.2.1 h.2.2,if_pos h]
    · have he (c : Fin N→Bool) : G c i j k=0 := if_neg (fun hh=>h ⟨hh.1,hh.2.1,hh.2.2.1⟩)
      simp [he,h]
  change _=8*((2:ℝ)^N)⁻¹*(∑ c,∑ i,∑ j,∑ k,G c i j k)
  rw [hs]
  simp_rw [hcount,←mul_sum]
  have he : (2:ℝ)^N=8*2^(N-3) := by rw [←show (2:ℝ)^3*2^(N-3)=2^N from by rw [←pow_add]; congr 1; omega]; norm_num
  rw [he]
  field_simp

end ChaosF.Proofs
