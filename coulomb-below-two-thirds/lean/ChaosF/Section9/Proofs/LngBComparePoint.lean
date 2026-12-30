module

public import ChaosF.Section9.Proofs.LngBCompareBlock
public import ChaosF.Section9.Proofs.LngBCompareLift
public import ChaosF.Section9.Proofs.LngAExtDeferred
public import ChaosF.Gen.EnvVel

/-! # Pointwise comparison of the old and long scores -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries sc)
open S9 MeasureTheory Set Classical

variable {N : ℕ}

noncomputable def lngB_compare_reverse_row (E : Env) (Z : Config N)
    (A B : Finset (Fin N)) : ℝ := ∑ i ∈ B \ A, ∑ j ∈ B, Fω E Z i j

lemma lngB_compare_rev_cont {N : ℕ} (hN : 2 ≤ N) (E : Env) (hζ : Cutoff E.ζ)
    (Z : ℝ → Config N) (hz : E.Solution Z) (A B : Finset (Fin N)) :
    Continuous (fun u => lngB_compare_reverse_row E (Z u) A B) := by
  have hZ : Continuous Z := continuous_iff_continuousAt.mpr fun t => (hz.2 t).continuousAt
  have hmark (i : Fin N) : Continuous (fun t => Z t i) := (continuous_apply i).comp hZ
  have hε : 0 < E.ε N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
  unfold lngB_compare_reverse_row
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  by_cases hij : i = j
  · subst j
    simp [Fω, continuous_const]
  have hX : Continuous (fun t => (Z t i).1 - (Z t j).1) := (hmark i).fst.sub (hmark j).fst
  have hV : Continuous (fun t => (Z t i).2 - (Z t j).2) := (hmark i).snd.sub (hmark j).snd
  have hk : Continuous (fun t => E.K N ((Z t i).1 - (Z t j).1)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (coreForce_contAt hζ.smooth.continuousOn hε
      (sub_ne_zero.mpr (hz.1 t i j hij))).comp (f := fun t => (Z t i).1 - (Z t j).1) hX.continuousAt
  exact (continuous_const.mul hk.norm).mul (continuous_const.inf' (hX.norm.add hV.norm))

theorem lngB_compare_point (hN : 2 ≤ N) {pad Cf cf : ℝ} {r : RunConst} {E : Env}
    {R : Run N} {Z : ℝ → Config N} {te : ℝ} {g : ℕ} {D : Block N}
    (ho : Over pad Cf cf r E R Z te g D) (H : Entries N) (A : Finset (Fin N))
    {u : ℝ} (ht : D.t₀ + u ∈ Icc 0 E.T) :
    let B := before D H H.len
    |charge N * pairSum A (pairS E.s (E.K N) (D.t₀ + u)) (D.γ u) -
      charge N * pairSum B (pairS E.s (E.K N) (D.t₀ + u)) (D.γ u)| ≤
      2 * Cf * (lngB_compare_cost E (D.γ u) (sc xb N) (grp D) A B +
        (∑ i ∈ A \ cur D H u, ∑ l ∈ Finset.univ.filter
          (fun l => l ∉ grp D i ∧ D.r u i l ≤ sc xb N), D.F u i l) +
          lngB_compare_reverse_row E (D.γ u) A B) := by
  intro B
  have hd : 0 < sc xb N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
  refine (lngB_compare_both hN E ho.good ht _ A B).trans ?_
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (by have := ho.good.data.C_pos; positivity)
  refine (lngB_compare_cost_split hN E ho.good.cut _ _ hd (grp D) (lngA_grp_self D) A B).trans ?_
  refine add_le_add le_rfl ?_
  have hsub : cur D H u ⊆ B := by
    intro i hi
    simp only [B, before, cur, Finset.mem_union, Finset.mem_biUnion, min_self, Finset.mem_filter] at hi ⊢
    rcases hi with hi | ⟨j,hj,h⟩
    · exact Or.inl hi
    exact Or.inr ⟨j,hj.1,h⟩
  have hs : A \ B ⊆ A \ cur D H u := by
    intro i hi
    obtain ⟨ha,hb⟩ := Finset.mem_sdiff.mp hi
    exact Finset.mem_sdiff.mpr ⟨ha,fun h => hb (hsub h)⟩
  have he (i : Fin N) : lngB_compare_near E (D.γ u) (sc xb N) (grp D) i =
      ∑ l ∈ Finset.univ.filter (fun l => l ∉ grp D i ∧ D.r u i l ≤ sc xb N), D.F u i l := by
    rw [ho.eq]
    unfold lngB_compare_near
    refine Finset.sum_congr ?_ fun l _ => rfl
    apply Finset.filter_congr
    intro l _
    exact Iff.rfl
  simp_rw [he]
  exact Finset.sum_le_sum_of_subset_of_nonneg hs
    fun i _ _ => Finset.sum_nonneg fun j _ => rg_F_nonneg D u i j

end ChaosF.Proofs
