module

public import Mathlib.Analysis.Asymptotics.Basic
public import Mathlib.Data.Fin.Embedding
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Logic.Equiv.Fintype

@[expose] public section

open Asymptotics Filter Set
open scoped Asymptotics

namespace RieszChaos.ProofsB

/-- Sublinear block sizes allow an unbounded number of disjoint blocks. -/
theorem varSup_block_indices (k : ℕ → ℕ)
    (h : (fun n => (k n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ))) :
    ∃ m : ℕ → ℕ, Tendsto m atTop atTop ∧ ∀ n, m n * k n ≤ n := by
  refine ⟨fun n => n / (k n + 1), tendsto_atTop.2 fun b => ?_, fun n => ?_⟩
  · have hb := (isLittleO_iff_nat_mul_le.mp h) (2 * b)
    filter_upwards [hb, eventually_ge_atTop (2 * b)] with n hn hnb
    have hkn : (2 * b) * k n ≤ n := by
      simp only [Real.norm_natCast] at hn
      exact_mod_cast hn
    apply (Nat.le_div_iff_mul_le (Nat.succ_pos (k n))).2
    change b * (k n + 1) ≤ n
    rw [mul_add, mul_one]
    rw [mul_assoc, two_mul] at hkn
    rw [two_mul] at hnb
    omega
  · calc
      n / (k n + 1) * k n ≤ n / (k n + 1) * (k n + 1) :=
        Nat.mul_le_mul_left _ (Nat.le_succ _)
      _ ≤ n := Nat.div_mul_le_self _ _

/-- A product of finite index sets embeds blockwise with pairwise disjoint ranges. -/
theorem varSup_block_embeddings {m k N : ℕ} (h : m*k ≤ N) :
    ∃ e : Fin m → (Fin k ↪ Fin N), ∀ i j, i ≠ j →
      Disjoint (Set.range (e i)) (Set.range (e j)) := by
  let F : Fin m × Fin k ↪ Fin N := finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb h)
  let e (i : Fin m) : Fin k ↪ Fin N :=
    ⟨fun a => F (i,a), fun a b hab => congrArg Prod.snd (F.injective hab)⟩
  refine ⟨e, fun i j hij => Set.disjoint_left.mpr ?_⟩
  rintro y ⟨a, ha⟩ ⟨b, hb⟩
  exact hij (congrArg Prod.fst (F.injective (show F (i,a) = F (j,b) from ha.trans hb.symm)))

/-- Every block embedding is the standard inclusion followed by a permutation. -/
theorem varSup_block_extend {k N : ℕ} (hk : k ≤ N) (e : Fin k ↪ Fin N) :
    ∃ π : Equiv.Perm (Fin N), ∀ i : Fin k, π (Fin.castLE hk i) = e i :=
  Equiv.Perm.exists_extending_pair (Fin.castLE hk) e (Fin.castLEEmb hk).injective e.injective

end RieszChaos.ProofsB
