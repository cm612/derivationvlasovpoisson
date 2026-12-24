module
public import ChaosF.Section4.Proofs.PriceImpulseConditional

@[expose] public section
namespace ChaosF.Proofs
open Finset Classical
set_option backward.isDefEq.respectTransparency false

/-- Three specified colours occupy exactly one eighth of the colourings. -/
theorem price_colour_three_count (N : ℕ) (i j k : Fin N)
    (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
    ∑ c : Fin N → Bool,(if c i=true ∧ c j=false ∧ c k=true then (1:ℝ) else 0) =
      2^(N-3) := by
  let φ : Fin N → Bool → ℝ := fun l b =>
    if l=i then (if b=true then 1 else 0) else if l=j then (if b=false then 1 else 0)
      else if l=k then (if b=true then 1 else 0) else 1
  have hj : j∈univ.erase i := mem_erase.mpr ⟨hij.symm,mem_univ _⟩
  have hk : k∈(univ.erase i).erase j := mem_erase.mpr ⟨hjk.symm,mem_erase.mpr ⟨hik.symm,mem_univ _⟩⟩
  have hp (c : Fin N → Bool) :
      (if c i=true ∧ c j=false ∧ c k=true then (1:ℝ) else 0)=∏ l,φ l (c l) := by
    rw [←mul_prod_erase univ _ (mem_univ i),←mul_prod_erase (univ.erase i) _ hj,
      ←mul_prod_erase ((univ.erase i).erase j) _ hk]
    have hrest : ∏ l∈((univ.erase i).erase j).erase k,φ l (c l)=1 := by
      apply prod_eq_one
      intro l hl
      obtain ⟨hnk,hl⟩ := mem_erase.mp hl
      obtain ⟨hnj,hl⟩ := mem_erase.mp hl
      obtain ⟨hni,_⟩ := mem_erase.mp hl
      simp [φ,hni,hnj,hnk]
    rw [hrest,mul_one]
    by_cases hi : c i=true <;> by_cases hj' : c j=false <;> by_cases hk' : c k=true <;>
      simp [φ,hij,hij.symm,hik,hik.symm,hjk,hjk.symm,hi,hj',hk']
  rw [sum_congr rfl (fun c _ => hp c)]
  have hsum : ∑ c : Fin N → Bool,∏ l,φ l (c l)=∏ l,∑ b : Bool,φ l b := by
    have h := prod_univ_sum (fun _ : Fin N => (univ : Finset Bool)) φ
    simpa only [Fintype.piFinset_univ] using h.symm
  rw [hsum]
  have hw (l : Fin N) : (∑ b : Bool,φ l b)=if l=i ∨ l=j ∨ l=k then 1 else 2 := by
    by_cases hi : l=i
    · simp [φ,hi]
    by_cases hj : l=j
    · simp [φ,hi,hj]
    by_cases hk : l=k
    · simp [φ,hi,hj,hk]
    · simp [φ,hi,hj,hk]
  simp only [hw]
  rw [←mul_prod_erase univ _ (mem_univ i),←mul_prod_erase (univ.erase i) _ hj,
    ←mul_prod_erase ((univ.erase i).erase j) _ hk]
  have hrest : ∏ l∈((univ.erase i).erase j).erase k, (if l=i ∨ l=j ∨ l=k then (1:ℝ) else 2)=2^(N-3) := by
    rw [prod_congr rfl (fun l hl => ?_),prod_const]
    · congr 1
      rw [card_erase_of_mem hk,card_erase_of_mem hj,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]
      omega
    · obtain ⟨hnk,hl⟩ := mem_erase.mp hl
      obtain ⟨hnj,hl⟩ := mem_erase.mp hl
      obtain ⟨hni,_⟩ := mem_erase.mp hl
      simp [hni,hnj,hnk]
  rw [hrest]
  simp

/-- Vector-valued colour average, with two endpoints fixed in different
classes. The average uses the full colour source set except the receiver;
the omitted summand j is therefore absent automatically. -/
theorem price_colour_vector {N : ℕ} (hN : 3≤N) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (i j : Fin N) (hij : i≠j) (F : Fin N → V)
    (A : (Fin N → Bool) → ℝ)
    (hA : ∀ c, c i=true → c j=false →
      ‖∑ k∈(univ.erase i).filter (fun k => c k=true),F k‖≤A c) :
    ‖∑ k∈(univ.erase i).erase j,F k‖ ≤
      8*((2:ℝ)^N)⁻¹*(∑ c : Fin N → Bool,if c i=true ∧ c j=false then A c else 0) := by
  classical
  let C := fun c : Fin N → Bool => if c i=true ∧ c j=false then
    ∑ k∈(univ.erase i).filter (fun k => c k=true),F k else 0
  have hC (c : Fin N → Bool) : C c=
      ∑ k∈(univ.erase i).erase j, if c i=true ∧ c j=false ∧ c k=true then F k else 0 := by
    unfold C
    by_cases hc : c i=true ∧ c j=false
    · rw [if_pos hc,sum_filter]
      simp only [hc.1,hc.2,true_and]
      rw [←sum_erase_add _ _ (mem_erase.mpr ⟨hij.symm,mem_univ j⟩)]
      simp [hc.2]
    · rw [if_neg hc]
      apply Eq.symm
      apply sum_eq_zero
      intro k _
      split_ifs with h
      · exact False.elim (hc ⟨h.1,h.2.1⟩)
      · rfl
  have hsum : (∑ c : Fin N → Bool,C c)=(2:ℝ)^(N-3) • (∑ k∈(univ.erase i).erase j,F k) := by
    simp_rw [hC]
    rw [sum_comm,smul_sum]
    apply sum_congr rfl
    intro k hk
    have hk' := mem_erase.mp hk
    have hik := (mem_erase.mp hk'.2).1.symm
    have hjk := hk'.1.symm
    calc
      _ = ∑ c : Fin N → Bool,(if c i=true ∧ c j=false ∧ c k=true then (1:ℝ) else 0) • F k := by
        apply sum_congr rfl
        intro c _
        split_ifs <;> simp
      _ = _ := by rw [←sum_smul,price_colour_three_count N i j k hij hik hjk]
  have hsum_norm : ‖∑ c : Fin N → Bool,C c‖≤∑ c : Fin N → Bool,if c i=true ∧ c j=false then A c else 0 := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun c _ => ?_)
    unfold C
    split_ifs with hc
    · exact hA c hc.1 hc.2
    · simp
  rw [hsum,norm_smul,Real.norm_of_nonneg (by positivity : 0≤(2:ℝ)^(N-3))] at hsum_norm
  have hpow : (2:ℝ)^N=8*(2:ℝ)^(N-3) := by
    rw [←show (2:ℝ)^3=8 by norm_num,←pow_add]
    congr 1
    omega
  rw [hpow]
  have h2 : 0<(2:ℝ)^(N-3) := by positivity
  apply (mul_le_mul_iff_right₀ h2).mp
  convert hsum_norm using 1
  field_simp
end ChaosF.Proofs
