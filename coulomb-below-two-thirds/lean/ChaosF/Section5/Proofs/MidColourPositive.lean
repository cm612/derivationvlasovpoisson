module
public import ChaosF.Section5.Proofs.MidColour

@[expose] public section
namespace ChaosF.Proofs
open Finset Classical

/-- Probability of the two fixed distinguished colours. -/
theorem mid_colour_pair_count {N : ℕ} (i j : Fin N) (hij : i≠j) :
    (∑ c : Fin N→Bool,if c i=true ∧ c j=false then (1:ℝ) else 0)=2^(N-2) := by
  let S : Finset (Fin N) := {i,j}
  let a := fun l : Fin N=>if l=j then false else true
  have hc : S.card=2 := by simp [S,hij]
  have he (c : Fin N→Bool) : (c i=true ∧ c j=false)↔∀ l∈S,c l=a l := by simp [S,a,hij]
  have hh := mid_colour_count S a
  rw [Fintype.card_fin,hc] at hh
  refine Eq.trans ?_ hh
  apply sum_congr rfl
  intro c _
  by_cases h : ∀ l∈S,c l=a l
  · rw [if_pos ((he c).2 h),if_pos h]
  · rw [if_neg (fun hc=>(h ((he c).1 hc))),if_neg h]

/-- Complement only the colours other than the receiver and the
fresh observation mark. -/
def midColourFlip {N : ℕ} (i j : Fin N) (c : Fin N→Bool) (k : Fin N) : Bool :=
  if k=i ∨ k=j then c k else !c k

theorem mid_colour_flip_involutive {N : ℕ} (i j : Fin N) :
    Function.Involutive (midColourFlip i j) := by
  intro c
  funext k
  by_cases hk : k=i ∨ k=j <;> simp [midColourFlip,hk]

noncomputable def midColourPartial {V : Type} [AddCommMonoid V] {N : ℕ}
    (i j : Fin N) (a : Fin N→V) (c : Fin N→Bool) : V :=
  ∑ k∈((univ.erase i).erase j).filter (fun k=>c k=true),a k

/-- The partial sums of the complementary colours reconstruct the
full row after excluding the two distinguished labels. -/
theorem mid_colour_partial_add {V : Type} [AddCommMonoid V] {N : ℕ}
    (i j : Fin N) (a : Fin N→V) (c : Fin N→Bool) :
    midColourPartial i j a c+midColourPartial i j a (midColourFlip i j c)=∑ k∈(univ.erase i).erase j,a k := by
  unfold midColourPartial
  have he : (((univ.erase i).erase j).filter (fun k=>midColourFlip i j c k=true))=
      ((univ.erase i).erase j).filter (fun k=>¬c k=true) := by
    ext k
    by_cases hk : k∈(univ.erase i).erase j
    · have hki := (mem_erase.mp (mem_erase.mp hk).2).1
      have hkj := (mem_erase.mp hk).1
      simp [hk,midColourFlip,hki,hkj]
    · simp [hk]
  rw [he]
  exact sum_filter_add_sum_filter_not _ _ _

/-- The nonlinear two-colour comparison. The only required algebra
is the subadditivity majorant H(x+y)≤H'(x)+H'(y). The factor eight
accounts for fixing the distinguished colours and the complement. -/
theorem mid_colour_positive_pair {V : Type} [AddCommMonoid V] {N : ℕ} (hN : 2≤N)
    (i j : Fin N) (hij : i≠j) (a : Fin N→V) (H H' : V→ℝ)
    (hH : ∀ x y,H (x+y)≤H' x+H' y) :
    H (∑ k∈(univ.erase i).erase j,a k)≤
      8*((2:ℝ)^N)⁻¹*(∑ c : Fin N→Bool,if c i=true ∧ c j=false then H' (midColourPartial i j a c) else 0) := by
  let total := ∑ k∈(univ.erase i).erase j,a k
  let F := fun c : Fin N→Bool=>if c i=true ∧ c j=false then H' (midColourPartial i j a c) else 0
  let flip := midColourFlip i j
  let e : (Fin N→Bool) ≃ (Fin N→Bool) :=
    ⟨flip,flip,mid_colour_flip_involutive i j,mid_colour_flip_involutive i j⟩
  have hflip (c : Fin N→Bool) : (flip c i=true ∧ flip c j=false)↔(c i=true ∧ c j=false) := by
    simp [flip,midColourFlip]
  have hpt (c : Fin N→Bool) : (if c i=true ∧ c j=false then H total else 0)≤F c+F (flip c) := by
    unfold F
    by_cases hc : c i=true ∧ c j=false
    · rw [if_pos hc,if_pos hc,if_pos ((hflip c).2 hc)]
      change H (∑ k∈(univ.erase i).erase j,a k)≤_
      rw [←mid_colour_partial_add i j a c]
      exact hH _ _
    · rw [if_neg hc,if_neg hc,if_neg (fun hc'=>hc ((hflip c).1 hc'))]
      exact le_of_eq (by ring)
  have hsum := sum_le_sum (s:=univ) (fun c _=>hpt c)
  have hecount : (∑ c : Fin N→Bool,if c i=true ∧ c j=false then H total else 0)=2^(N-2)*H total := by
    calc
      _ = ∑ c : Fin N→Bool,(if c i=true ∧ c j=false then (1:ℝ) else 0)*H total := by
        apply sum_congr rfl
        intro c _
        split <;> simp
      _ = _ := by rw [←sum_mul,mid_colour_pair_count i j hij]
  have hswap : (∑ c : Fin N→Bool,F (flip c))=∑ c,F c := e.sum_comp F
  rw [hecount,sum_add_distrib,hswap] at hsum
  have hpow : (2:ℝ)^N=4*2^(N-2) := by
    rw [←show (2:ℝ)^2*2^(N-2)=2^N from by rw [←pow_add]; congr 1; omega]
    norm_num
  change H total≤8*((2:ℝ)^N)⁻¹*(∑ c,F c)
  rw [hpow]
  rw [show 8*((4:ℝ)*2^(N-2))⁻¹*(∑ c,F c)=(8*∑ c,F c)/(4*2^(N-2)) by ring]
  apply (le_div_iff₀ (show 0<(4:ℝ)*2^(N-2) by positivity)).mpr
  convert mul_le_mul_of_nonneg_left hsum (show (0:ℝ)≤4 by norm_num) using 1 <;> ring

end ChaosF.Proofs
