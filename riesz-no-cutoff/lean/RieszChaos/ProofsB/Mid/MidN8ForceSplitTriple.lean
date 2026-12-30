module
public import RieszChaos.ProofsB.Mid.MidN8ConditionalForceActual
public import RieszChaos.ProofsB.IndDSplit
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.Proofs MeasureTheory Finset
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
/-- Exact decomposition of the physical force discrepancy when
i,j,k are frozen. There are three missing mean contributions,
not two, since the self-force is absent as well. -/
theorem mid_N8_force_split_triple {N : ℕ} {α : ℝ} {f : ℝ→Phase→ℝ} {s : ℝ}
    (Z : Config N) (i j k : Fin N) (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
    let S : Finset (Fin N) := {i,j,k}
    let E := rieszField α f s (position (Z i))
    let K (m : Fin N) := rieszKernel α (position (Z i)-position (Z m))
    rieszAcceleration α Z i-E =
      (N:ℝ)⁻¹•(∑ m∈Finset.univ \ S,(K m-E))+
      (N:ℝ)⁻¹•(K j+K k-3•E) := by
  intro S E K
  have hN : 0<N := Nat.zero_lt_of_lt i.isLt
  have hn : (N:ℝ)≠0 := by exact_mod_cast hN.ne'
  have hS : S.card=3 := by simp [S,hij,hik,hjk]
  have hNS : 3≤N := by simpa [hS] using S.card_le_univ
  have hcomp : (Finset.univ \ S).card=N-3 := by rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,hS]
  have hpart : (∑ m∈Finset.univ.erase i,K m)=(∑ m∈Finset.univ \ S,K m)+K j+K k := by
    have he : Finset.univ.erase i=(Finset.univ \ S) ∪ {j,k} := by
      ext m
      simp [S]
      constructor
      · intro hi
        by_cases hj : m=j
        · exact Or.inl hj
        · by_cases hk : m=k
          · exact Or.inr (Or.inl hk)
          · exact Or.inr (Or.inr ⟨hi,hj,hk⟩)
      · rintro (rfl | rfl | h)
        · exact hij.symm
        · exact hik.symm
        · exact h.1
    rw [he,sum_union]
    · rw [sum_insert (by simpa using hjk), sum_singleton]
      abel
    · apply disjoint_left.mpr
      intro m hm hm'
      simp only [mem_sdiff,mem_univ,true_and] at hm
      simp only [mem_insert,mem_singleton] at hm'
      exact hm (by simp [S,hm'])
  unfold rieszAcceleration
  change (N:ℝ)⁻¹•(∑ m∈Finset.univ.erase i,K m)-E=_
  rw [hpart,sum_sub_distrib,sum_const,hcomp]
  have hcard : ((N-3:ℕ):ℝ)=(N:ℝ)-3 := by exact Nat.cast_sub hNS
  rw [←Nat.cast_smul_eq_nsmul ℝ, hcard]
  simp only [smul_sub,smul_add,smul_smul]
  have he : (N:ℝ)⁻¹*((N:ℝ)-3)+(N:ℝ)⁻¹*3=1 := by field_simp; ring
  calc _ = (N:ℝ)⁻¹•(∑ m∈Finset.univ \ S,K m)+(N:ℝ)⁻¹•K j+(N:ℝ)⁻¹•K k-E := by simp only [smul_add]
      _ = (N:ℝ)⁻¹•(∑ m∈Finset.univ \ S,K m)+(N:ℝ)⁻¹•K j+(N:ℝ)⁻¹•K k-
          (((N:ℝ)⁻¹*((N:ℝ)-3)+(N:ℝ)⁻¹*3)•E) := by rw [he,one_smul]
      _ = _ := by rw [add_smul, ←Nat.cast_smul_eq_nsmul ℝ 3 E, smul_smul]; norm_num; abel
end RieszChaos.ProofsB
