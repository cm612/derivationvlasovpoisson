module
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic

@[expose] public section

open Set
namespace ChaosF.Proofs
universe u

theorem colour_card {ι : Type u} [Fintype ι] [DecidableEq ι] (τ : Finset ι) (v : ι) (hv : v∉τ) :
    ((Finset.univ.filter (fun c : ι→Bool=>(∀ i∈τ,c i=true)∧c v=false)).card:ℝ) *
      2^(τ.card+1) = Fintype.card (ι→Bool) := by
  classical
  let S : ι→Finset Bool := fun i=>if i=v then {false} else if i∈τ then {true} else Finset.univ
  have hS : Finset.univ.filter (fun c : ι→Bool=>(∀ i∈τ,c i=true)∧c v=false)=Fintype.piFinset S := by
    ext c
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Fintype.mem_piFinset]
    constructor
    · rintro ⟨hc,hv'⟩ i
      by_cases hi : i=v
      · subst i; simp [S,hv']
      · by_cases hi' : i∈τ
        · simp [S,hi,hi',hc i hi']
        · simp [S,hi,hi']
    · intro hc
      refine ⟨fun i hi=>?_,?_⟩
      · have hne : i≠v := fun h=>hv (h ▸ hi)
        simpa [S,hne,hi] using hc i
      · simpa [S] using hc v
  rw [hS,Fintype.card_piFinset]
  let U : Finset ι := insert v τ
  have hcU : U.card=τ.card+1 := Finset.card_insert_of_notMem hv
  have hprod : ∏ i : ι,(S i).card = 2^(Fintype.card ι-U.card) := by
    have hsub : U⊆Finset.univ := Finset.subset_univ _
    rw [←Finset.prod_sdiff hsub]
    have hU : ∏ i∈U,(S i).card=1 := by
      apply Finset.prod_eq_one
      intro i hi
      by_cases h : i=v
      · simp [S,h]
      · have hi' : i∈τ := by simpa [U,h] using hi
        simp [S,h,hi']
    have hUc : ∏ i∈Finset.univ\U,(S i).card=2^(Fintype.card ι-U.card) := by
      calc _=∏ _i∈Finset.univ\U,2 := by
              apply Finset.prod_congr rfl
              intro i hi
              have h : i∉U := (Finset.mem_sdiff.mp hi).2
              have hne : i≠v := fun he=>h (by simp [U,he])
              have hnt : i∉τ := fun ht=>h (Finset.mem_insert_of_mem ht)
              simp [S,hne,hnt]
        _=_ := by rw [Finset.prod_const,Finset.card_sdiff_of_subset hsub,Finset.card_univ]
    rw [hU,hUc,mul_one]
  rw [hprod,hcU]
  have hle : τ.card+1≤Fintype.card ι := hcU ▸ Finset.card_le_univ U
  simp only [Nat.cast_pow,Nat.cast_ofNat,Fintype.card_pi,Fintype.card_bool,Finset.prod_const,Finset.card_univ]
  rw [←pow_add,Nat.sub_add_cancel hle]

theorem colour_decoupling_proof {ι : Type u} [Fintype ι] [DecidableEq ι] (Φ : ℝ → ℝ)
    (hΦ : ConvexOn ℝ Set.univ Φ) (h0 : Φ 0 = 0) (τ : Finset ι) (ξ : ι → ℝ) (hξ : ∀ v ∈ τ, ξ v = 0) :
    Φ (∑ v, ξ v) ≤
      ((Fintype.card (ι → Bool) : ℝ))⁻¹ *
        ∑ c : ι → Bool, if (∀ i ∈ τ, c i = true) then
          Φ (2 ^ (τ.card + 1) * ∑ v ∈ Finset.univ.filter (fun v => c v = false), ξ v) else 0 := by
  classical
  let K := (Fintype.card (ι→Bool):ℝ)
  have hK : 0<K := by
    dsimp [K]
    exact_mod_cast Fintype.card_pos_iff.mpr (show Nonempty (ι→Bool) from ⟨fun _=>false⟩)
  let A := fun c : ι→Bool=>∀ i∈τ,c i=true
  let Y := fun c : ι→Bool=>if A c then 2^(τ.card+1)*∑ v∈Finset.univ.filter (fun v=>c v=false),ξ v else 0
  have he (c : ι→Bool) : Y c=2^(τ.card+1)*∑ v:ι,if A c∧c v=false then ξ v else 0 := by
    by_cases h : A c
    · simp only [Y,h,if_true,true_and,Finset.sum_filter]
    · simp [Y,h]
  have hsum : (∑ c : ι→Bool,Y c) = K*∑ v,ξ v := by
    simp_rw [he]
    rw [←Finset.mul_sum,Finset.sum_comm,Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v hv
    by_cases h : v∈τ
    · simp [hξ v h]
    · rw [←Finset.sum_filter,Finset.sum_const, nsmul_eq_mul]
      have hc := colour_card τ v h
      change (↑(Finset.univ.filter (fun c : ι→Bool=>A c∧c v=false)).card:ℝ)*2^(τ.card+1)=K at hc
      calc 2^(τ.card+1)*(↑(Finset.univ.filter (fun c : ι→Bool=>A c∧c v=false)).card*ξ v) =
          ((↑(Finset.univ.filter (fun c : ι→Bool=>A c∧c v=false)).card:ℝ)*2^(τ.card+1))*ξ v := by ring
        _ = _ := by rw [hc]
  have hw : ∑ _c : ι→Bool,K⁻¹=1 := by
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    change K*K⁻¹=1
    exact mul_inv_cancel₀ hK.ne'
  have hj := hΦ.map_sum_le (t:=Finset.univ) (w:=fun _c : ι→Bool=>K⁻¹) (p:=Y)
    (fun _ _=>inv_nonneg.mpr hK.le) hw (fun _ _=>mem_univ _)
  simp only [smul_eq_mul,←Finset.mul_sum] at hj
  rw [hsum,←mul_assoc,inv_mul_cancel₀ hK.ne',one_mul] at hj
  have hΦY (c : ι→Bool) : Φ (Y c)=if A c then Φ (2^(τ.card+1)*∑ v∈Finset.univ.filter (fun v=>c v=false),ξ v) else 0 := by
    by_cases hc : A c <;> simp [Y,hc,h0]
  simp_rw [hΦY] at hj
  exact hj
end ChaosF.Proofs
