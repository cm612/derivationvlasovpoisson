module
public import Mathlib.Tactic
public import Mathlib.Data.Finset.Card

@[expose] public section
namespace ChaosF.Proofs
open Finset Classical

/-- A common deletion budget can absorb any fixed polynomial increase
in the logarithmic weights without changing the likelihood power. -/
theorem w1_hat_raise_budget (A D u : ℝ) (k n r : ℕ)
    (hA : 0<A) (hD : 0≤D) (hu : 1≤u) :
    let B := A+D*(1+A)^n
    let m := k+k*n+r
    0<B ∧ A*u^k≤B*u^m ∧ D*(1+A*u^k)^n*u^r≤B*u^m := by
  intro B m
  have hB : 0<B := by unfold B; positivity
  refine ⟨hB,?_,?_⟩
  · exact mul_le_mul (le_add_of_nonneg_right (by positivity))
      (pow_le_pow_right₀ hu (by unfold m; omega)) (by positivity) hB.le
  · have hadd : 1+A*u^k≤(1+A)*u^k := by
      rw [add_mul,one_mul]
      exact add_le_add_left (one_le_pow₀ hu) _
    calc
      _ ≤ D*((1+A)*u^k)^n*u^r := by gcongr
      _ = D*(1+A)^n*u^(k*n+r) := by rw [pow_add,pow_mul,mul_pow]; ring
      _ ≤ B*u^m := mul_le_mul (le_add_of_nonneg_left hA.le)
        (pow_le_pow_right₀ hu (by unfold m; omega)) (by positivity) hB.le

/-- Three deleted sets, including the expansion through the unchanged
past-neighbour list. The expansion grows the logarithmic constant
only, and leaves the common retained set available to all tests. -/
theorem w1_hat_past_union_budget {ι : Type*} [DecidableEq ι]
    (Oe Oe' Oi : Finset ι) (M p u : ℝ) (hM : 1≤M) (hp : 0≤p) (hu : 1≤u)
    (he : (Oe.card:ℝ)≤M*p) (hi : (Oi.card:ℝ)≤M*p)
    (he' : (Oe'.card:ℝ)≤(1+M)*(M*p)) :
    (((Oe∪Oe')∪Oi).card:ℝ)≤4*M^2*u*p := by
  have h₁ : ((Oe∪Oe').card:ℝ)≤(Oe.card:ℝ)+Oe'.card := by exact_mod_cast card_union_le Oe Oe'
  have h₂ : (((Oe∪Oe')∪Oi).card:ℝ)≤((Oe∪Oe').card:ℝ)+Oi.card := by exact_mod_cast card_union_le (Oe∪Oe') Oi
  have h₃ : (((Oe∪Oe')∪Oi).card:ℝ)≤(3+M)*M*p := by
    nlinarith only [h₁,h₂,he,hi,he']
  refine h₃.trans (mul_le_mul_of_nonneg_right ?_ hp)
  exact (by nlinarith : (3+M)*M≤4*M^2).trans
    (le_mul_of_one_le_right (by positivity) hu)

end ChaosF.Proofs
