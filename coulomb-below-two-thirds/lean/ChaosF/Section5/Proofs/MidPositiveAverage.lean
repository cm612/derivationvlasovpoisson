module
public import ChaosF.Section5.Proofs.MidColourPositive
public import ChaosF.Section5.Proofs.MidColourGood
public import ChaosF.Section5.Proofs.CentralCubeSum

@[expose] public section
namespace ChaosF.Proofs
open Finset Classical

noncomputable def midColourPairTotal {N : ℕ} (W : Fin N→Fin N→ℝ)
    (A : Fin N→Fin N→Phase×ℝ) (S : Finset (Fin N)) (c : Fin N→Bool) (H : (Phase×ℝ)→ℝ) : ℝ :=
  centralOffSum S (fun i j=>if c i=true ∧ c j=false then W i j*H (midColourSum A c i) else 0)

theorem mid_colour_pair_partial_eq {N : ℕ} (A : Fin N→Fin N→Phase×ℝ) (hA : ∀ i,A i i=0)
    (c : Fin N→Bool) (i j : Fin N) (hij : i≠j) (hc : c j=false) :
    midColourPartial i j (A i) c=midColourSum A c i := by
  unfold midColourPartial midColourSum
  rw [sum_filter]
  let f := fun k=>if c k=true then A i k else 0
  have hfi : f i=0 := by simp [f,hA]
  have hfj : f j=0 := by simp [f,hc]
  have hi := sum_erase_add univ f (mem_univ i)
  have hj := sum_erase_add (univ.erase i) f (mem_erase.mpr ⟨hij.symm,mem_univ j⟩)
  rw [hfi,add_zero] at hi
  rw [hfj,add_zero] at hj
  exact hj.trans hi

/-- The positive colour average, with the same retained receiver
list for all colours and all true-colour sources kept. -/
theorem mid_positive_colour_average {N : ℕ} (hN : 2≤N) (W : Fin N→Fin N→ℝ)
    (hW : ∀ i j,0≤W i j) (A : Fin N→Fin N→Phase×ℝ) (hA : ∀ i,A i i=0)
    (S : Finset (Fin N)) (H H' : (Phase×ℝ)→ℝ)
    (hH : ∀ x y,H (x+y)≤H' x+H' y) :
    centralOffSum S (fun i j=>W i j*H (∑ k∈(univ.erase i).erase j,A i k))≤
      8*((2:ℝ)^N)⁻¹*(∑ c : Fin N→Bool,midColourPairTotal W A S c H') := by
  calc
    _ ≤ centralOffSum S (fun i j=>8*((2:ℝ)^N)⁻¹*(∑ c : Fin N→Bool,
      if c i=true ∧ c j=false then W i j*H' (midColourSum A c i) else 0)) := by
        apply central_off_le
        intro i hi j hj
        have hij := (mem_erase.mp hj).1.symm
        have h := mid_colour_positive_pair hN i j hij (A i) H H' hH
        have he : (W i j*(∑ c : Fin N→Bool,if c i=true ∧ c j=false then H' (midColourPartial i j (A i) c) else 0))=
          ∑ c : Fin N→Bool,if c i=true ∧ c j=false then W i j*H' (midColourSum A c i) else 0 := by
          rw [mul_sum]
          apply sum_congr rfl
          intro c _
          by_cases hc : c i=true ∧ c j=false
          · rw [if_pos hc,if_pos hc,mid_colour_pair_partial_eq A hA c i j hij hc.2]
          · simp [hc]
        exact (mul_le_mul_of_nonneg_left h (hW i j)).trans_eq (by rw [←he]; ring)
    _ = _ := by rw [central_off_mul,central_off_finset_sum]; rfl

theorem mid_positive_colour_from_good {N : ℕ} (hN : 2≤N) (W : Fin N→Fin N→ℝ)
    (hW : ∀ i j,0≤W i j) (A : Fin N→Fin N→Phase×ℝ) (hA : ∀ i,A i i=0)
    (S : Finset (Fin N)) (H H' : (Phase×ℝ)→ℝ) (hH : ∀ x y,H (x+y)≤H' x+H' y)
    (good : (Fin N→Bool)→Prop) (L M ε : ℝ) (hL : 0≤L) (hM : 0≤M) (hε : 0≤ε)
    (hgood : ∀ c,good c→midColourPairTotal W A S c H'≤L)
    (hall : ∀ c,midColourPairTotal W A S c H'≤M)
    (hbad : ((univ.filter (fun c=>¬good c)).card:ℝ)≤ε*2^N) :
    centralOffSum S (fun i j=>W i j*H (∑ k∈(univ.erase i).erase j,A i k))≤8*(L+ε*M) := by
  let P := fun c=>midColourPairTotal W A S c H'
  let I := univ.filter good
  let J := univ.filter (fun c=>¬good c)
  have hI : (I.card:ℝ)≤(2:ℝ)^N := by
    have h := card_filter_le univ good
    rw [card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] at h
    exact_mod_cast h
  have hsum : (∑ c : Fin N→Bool,P c)≤(2:ℝ)^N*(L+ε*M) := by
    calc
      _ = (∑ c∈I,P c)+(∑ c∈J,P c) := (sum_filter_add_sum_filter_not univ good P).symm
      _ ≤ (∑ _c∈I,L)+(∑ _c∈J,M) :=
        add_le_add (sum_le_sum fun c hc=>hgood c (mem_filter.mp hc).2) (sum_le_sum fun c _=>hall c)
      _ = (I.card:ℝ)*L+(J.card:ℝ)*M := by simp
      _ ≤ (2:ℝ)^N*L+(ε*(2:ℝ)^N)*M := add_le_add (mul_le_mul_of_nonneg_right hI hL) (mul_le_mul_of_nonneg_right hbad hM)
      _ = _ := by ring
  refine (mid_positive_colour_average hN W hW A hA S H H' hH).trans ?_
  exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by field_simp)

end ChaosF.Proofs
