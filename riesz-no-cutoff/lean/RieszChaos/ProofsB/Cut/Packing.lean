module

public import RieszChaos.Setting.Prelude

@[expose] public section
namespace RieszChaos.ProofsB
open Finset

variable {ι : Type*} {N : ℕ} (p : ι → ℝ) (B : ι → Finset (Fin N))

/-- Blocks still available after selecting a block. -/
def cut_free (A : Finset ι) (a : ι) := A.filter fun e => Disjoint (B a) (B e)

/-- The signed sum over ordered disjoint blocks, with the empty product at zero. -/
noncomputable def cut_pack : ℕ → Finset ι → ℝ
  | 0, _ => 1
  | n+1, A => ∑ e ∈ A, p e * cut_pack n (cut_free B A e)

theorem cut_free_comm (A : Finset ι) (a b : ι) :
    cut_free B (cut_free B A a) b = cut_free B (cut_free B A b) a := by
  ext e
  simp only [cut_free, mem_filter]
  tauto

variable [DecidableEq ι]

/-- An ordered packing using the added block has one choice of its position
and an ordered packing of the remaining blocks in its complement. -/
theorem cut_pack_insert (hB : ∀ e, (B e).Nonempty) (n : ℕ) (A : Finset ι)
    (a : ι) (ha : a ∉ A) :
    cut_pack p B (n+1) (insert a A) = cut_pack p B (n+1) A +
      ((n:ℝ)+1) * p a * cut_pack p B n (cut_free B A a) := by
  induction n generalizing A with
  | zero => simp [cut_pack, sum_insert ha, add_comm]
  | succ n ih =>
    have hd : ¬ Disjoint (B a) (B a) := by
      obtain ⟨i,hi⟩ := hB a
      exact fun h => disjoint_left.mp h hi hi
    have haa : cut_free B (insert a A) a = cut_free B A a := by
      simp only [cut_free,filter_insert,ite_eq_right hd]
    have h (e : ι) :
        p e * cut_pack p B (n+1) (cut_free B (insert a A) e) =
          p e * cut_pack p B (n+1) (cut_free B A e) +
            (if Disjoint (B a) (B e) then
              ((n:ℝ)+1)*p a*(p e * cut_pack p B n (cut_free B (cut_free B A a) e))
             else 0) := by
      have he : a ∉ cut_free B A e := fun h => ha (mem_filter.mp h).1
      by_cases hdis : Disjoint (B a) (B e)
      · have hc : cut_free B (insert a A) e = insert a (cut_free B A e) := by
          simp only [cut_free,filter_insert,ite_eq_left hdis.symm]
        rw [hc, ih _ he, ite_eq_left hdis, cut_free_comm B A e a]
        ring
      · have hc : cut_free B (insert a A) e = cut_free B A e := by
          simp only [cut_free,filter_insert,ite_eq_right (fun hh : Disjoint (B e) (B a) => hdis hh.symm)]
        rw [hc, ite_eq_right hdis, add_zero]
    have hrec (U : Finset ι) : cut_pack p B (n+1+1) U =
        ∑ e ∈ U, p e * cut_pack p B (n+1) (cut_free B U e) := by rw [cut_pack]
    rw [hrec, sum_insert ha, haa, hrec]
    simp_rw [h]
    rw [sum_add_distrib, ← sum_filter, ← mul_sum]
    change p a * cut_pack p B (n+1) (cut_free B A a) +
      (_ + _ * cut_pack p B (n+1) (cut_free B A a)) = _
    push_cast
    ring

end RieszChaos.ProofsB
