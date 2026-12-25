module

public import ChaosF.Section5.Proofs.MidColour
public import RepulsiveChaos.Infra.Product.P5

/-! # Separating two receivers, one intermediate label and the remaining sources -/

@[expose] public section
namespace ChaosF.Proofs
open Finset Classical

abbrev arr_ExtColour (N : ℕ) := (Fin N → Bool) × (Fin N → Bool)

def arr_ext_J {N : ℕ} (c : arr_ExtColour N) : Finset (Fin N) :=
  univ.filter fun l => c.1 l = true

def arr_ext_K {N : ℕ} (c : arr_ExtColour N) : Finset (Fin N) :=
  univ.filter fun l => c.1 l = false ∧ c.2 l = true

def arr_ext_match {N : ℕ} (i j k : Fin N) (c : arr_ExtColour N) : Prop :=
  (∀ l ∈ ({i,j,k} : Finset (Fin N)), c.1 l = false) ∧
    ∀ l ∈ ({i,j,k} : Finset (Fin N)), c.2 l = decide (l = k)

def arr_ext_flip {N : ℕ} (i j k : Fin N) (c : arr_ExtColour N) : arr_ExtColour N :=
  (fun l => if l ∈ ({i,j,k} : Finset (Fin N)) then c.1 l else !(c.1 l),c.2)

theorem arr_ext_flip_inv {N : ℕ} (i j k : Fin N) : Function.Involutive (arr_ext_flip i j k) := by
  intro c
  apply Prod.ext
  · funext l
    simp only [arr_ext_flip]
    split <;> simp
  · rfl

theorem arr_ext_match_count {N : ℕ} (hn : 3 ≤ N) (i j k : Fin N)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (∑ c : arr_ExtColour N, if arr_ext_match i j k c then (1:ℝ) else 0) =
      (Fintype.card (arr_ExtColour N):ℝ)/64 := by
  let S : Finset (Fin N) := {i,j,k}
  have hS : S.card = 3 := by simp [S,hij,hik,hjk]
  let f (a c : Fin N → Bool) := if ∀ l ∈ S, c l = a l then (1:ℝ) else 0
  have hf (a : Fin N → Bool) : (∑ c, f a c) = 2^(N-3) := by
    have h := mid_colour_count S a
    rw [hS,Fintype.card_fin] at h
    refine Eq.trans (Finset.sum_congr rfl ?_) h
    intro c _
    unfold f
    by_cases hh : ∀ l ∈ S, c l = a l <;> simp [hh]
  let a : Fin N → Bool := fun _ => false
  let b : Fin N → Bool := fun l => decide (l = k)
  have he (c : arr_ExtColour N) : (if arr_ext_match i j k c then (1:ℝ) else 0) =
      f a c.1 * f b c.2 := by
    have aux (P Q : Prop) [Decidable P] [Decidable Q] [Decidable (P ∧ Q)] :
        (if P ∧ Q then (1:ℝ) else 0) = (if P then (1:ℝ) else 0)*(if Q then (1:ℝ) else 0) := by
      by_cases p : P <;> by_cases q : Q <;> simp [p,q]
    exact @aux (∀ l ∈ S, c.1 l = a l) (∀ l ∈ S, c.2 l = b l) _ _ (Classical.propDecidable _)
  simp_rw [he]
  rw [Fintype.sum_prod_type]
  simp only [← mul_sum,← sum_mul,hf,arr_ExtColour,Fintype.card_prod,Fintype.card_fun,
    Fintype.card_fin,Fintype.card_bool,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [show (2:ℝ)^N = 2^(N-3)*2^3 by rw [← pow_add, Nat.sub_add_cancel hn]]
  ring

theorem arr_ext_cover {N : ℕ} (hn : 3 ≤ N) (i j k : Fin N)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (B : arr_ExtColour N → Prop) (f : arr_ExtColour N → ℝ) (x : ℝ)
    (hx : 0 ≤ x) (hf : ∀ c, 0 ≤ f c)
    (hb : (∑ c, if B c then (1:ℝ) else 0) ≤ (Fintype.card (arr_ExtColour N):ℝ)/256)
    (hp : ∀ c, arr_ext_match i j k c → ¬ B c → ¬ B (arr_ext_flip i j k c) →
      x ≤ f c + f (arr_ext_flip i j k c)) :
    (Fintype.card (arr_ExtColour N):ℝ)*x ≤ 256 * ∑ c, f c := by
  let e : Equiv.Perm (arr_ExtColour N) :=
    ⟨arr_ext_flip i j k,arr_ext_flip i j k,arr_ext_flip_inv i j k,arr_ext_flip_inv i j k⟩
  let g c := if B c then (1:ℝ) else 0
  have hg (c) : 0 ≤ g c := by unfold g; split <;> norm_num
  have h (c) : (if arr_ext_match i j k c then (1:ℝ) else 0) * x ≤
      f c + f (e c) + (g c + g (e c))*x := by
    have h₁ := add_nonneg (hf c) (hf (e c))
    have h₂ := mul_nonneg (add_nonneg (hg c) (hg (e c))) hx
    split
    next hc =>
      rw [one_mul]
      by_cases h : B c ∨ B (e c)
      · have ht : 1 ≤ g c + g (e c) := by
          rcases h with h|h
          · exact (show 1 = g c by simp [g,h]).le.trans (le_add_of_nonneg_right (hg _))
          · exact (show 1 = g (e c) by simp [g,h]).le.trans (le_add_of_nonneg_left (hg _))
        exact (le_mul_of_one_le_left hx ht).trans (le_add_of_nonneg_left h₁)
      exact (hp c hc (not_or.mp h).1 (not_or.mp h).2).trans (le_add_of_nonneg_right h₂)
    next => rw [zero_mul]; exact add_nonneg h₁ h₂
  have hs := sum_le_sum (s:=univ) fun c _ => h c
  rw [← sum_mul,arr_ext_match_count hn i j k hij hik hjk,sum_add_distrib,sum_add_distrib,
    ← sum_mul,sum_add_distrib,Equiv.sum_comp e f,Equiv.sum_comp e g] at hs
  change (∑ c, g c) ≤ _ at hb
  linarith [mul_le_mul_of_nonneg_right hb hx]

end ChaosF.Proofs
