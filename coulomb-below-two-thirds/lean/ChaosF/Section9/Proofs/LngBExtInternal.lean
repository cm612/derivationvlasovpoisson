module

public import ChaosF.Section9.Proofs.LngBExtVelocity
public import ChaosF.Section9.Proofs.LngBExtProject

/-! # Part F, Section 9: fast internal pairs in an old block (L10182–10204) -/

@[expose] public section

namespace ChaosF.Proofs

open S3
open S9 (xr)
open Set MeasureTheory Classical

noncomputable def lngB_old_fast {N : ℕ} (D : Block N) (H : Entries N) (i : Fin N) :
    Finset (Fin N) :=
  (D.grp i).filter fun j => j ∉ H.before D H.len ∧ ∃ u ∈ Icc 0 D.tf, sc xr N ≤ D.w u i j

theorem lngB_ext_internal (T pad Cf cf : ℝ) (hp : 0 < pad) (hc : 0 < Cf) (r : RunConst) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N → ∀ f (D : Block N),
      D.Ready T pad Cf cf r.m₀ r.m₁ r.K r.CR f → ∀ H : Entries N, H.IsHistory D →
      H.RegularBounds D f r.C r.c r.m → ∀ S : Finset (Fin N), Disjoint S (H.before D H.len) →
      (∫ u in (0 : ℝ)..D.tf, ∑ i ∈ S, ∑ j ∈ lngB_old_fast D H i, D.F u i j) ≤
        (S.card : ℝ) * (r.m₀ * (32 * Real.pi * (charge N / D.ε) / sc xr N)) := by
  obtain ⟨N₀, hvel⟩ := lngB_ext_velocity T pad Cf cf hp hc
  refine ⟨N₀, ?_⟩
  intro N hN' hN f D hR H hh hreg S hS
  let U := H.before D H.len
  let M := 32 * Real.pi * (charge N / D.ε) / sc xr N
  have hM : 0 ≤ M := by
    unfold M charge Block.ε coreRadius sc
    positivity
  have hD := hR.physical
  have hvel' := hvel N hN' hN f hR.data D hD H hh r.C r.c r.m hreg
  have hcont (i j : Fin N) : ContinuousOn (fun u => D.F u i j) (Icc 0 D.tf) :=
    phys_F D hD hN i j
  have hrow (i : Fin N) (hi : i ∈ S) :
      (∫ u in (0 : ℝ)..D.tf, ∑ j ∈ lngB_old_fast D H i, D.F u i j) ≤ r.m₀ * M := by
    have hiU : i ∉ U := fun h => Finset.disjoint_left.mp hS hi h
    have hsize : (lngB_old_fast D H i).card ≤ r.m₀ := by
      have hiO : i ∉ D.O := fun h => hiU (Finset.mem_union_left _ h)
      exact (Finset.card_filter_le _ _).trans (hR.ref.size i hiO)
    rw [intervalIntegral.integral_finsetSum
      (f := fun j u => D.F u i j) (fun j _ => (hcont i j).intervalIntegrable_of_Icc hD.range.1)]
    calc
      _ ≤ ∑ _j ∈ lngB_old_fast D H i, M := by
        refine Finset.sum_le_sum fun j hj => ?_
        obtain ⟨_, hjU, hfast⟩ := Finset.mem_filter.mp hj
        exact lngB_ext_project hN D hD i j (hvel' i hiU) (hvel' j hjU) hfast
      _ = ((lngB_old_fast D H i).card : ℝ) * M := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hsize) hM
  rw [intervalIntegral.integral_finsetSum (f := fun i u => ∑ j ∈ lngB_old_fast D H i, D.F u i j)
    (fun i _ => (continuousOn_finsetSum _ fun j _ => hcont i j).intervalIntegrable_of_Icc hD.range.1)]
  calc
    _ ≤ ∑ _i ∈ S, r.m₀ * M := Finset.sum_le_sum hrow
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

#print axioms lngB_ext_internal

end ChaosF.Proofs
