module
public import ChaosF.Section4.Proofs.RatioPrefix

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
set_option backward.isDefEq.respectTransparency false

theorem fdiff_other_inner {N : ℕ} (I : Step N) (E : Env) (Z : ℝ → Config N)
    {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) (ht : I.InTime E.T) (hZ : E.Solution Z)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (he : 0<E.ε N) (hd : 0<I.d) (hh : 0≤I.h)
    (hed : E.ε N≤I.d/16) (hnear : I.d≤dPlus I.h N)
    (S : Finset (Fin N)) (Λ δ : ℝ) (m₁ : ℕ) (hlist : I.IsContactList E Z δ Λ m₁ S) (hδ : δ≤I.d/8)
    (back : Bool) (t : ℝ) (ht₁ : t∈Icc I.a I.b)
    (hhalf : ratioHalf I E Z S back t)
    (hdwell : ∀ l∈S,∀ k∈S,
      (∫ v in Icc I.a I.b,charge N/(ratioRho I E back (Z (I.from' back) l) (Z (I.from' back) k) v)^2)≤
        16*I.pb E back (Z (I.from' back) l) (Z (I.from' back) k))
    (i j : Fin N) (hi : i∈S) :
    ‖∑ k∈(univ.erase i).erase j,ratioIntegral χ I E Z back t i k‖≤
      ∑ k∈((S.erase i).erase j).filter (fun k=>I.pr E back (Z (I.from' back) i) (Z (I.from' back) k)≤I.d),
        128*I.h*I.pb E back (Z (I.from' back) i) (Z (I.from' back) k) := by
  classical
  let C := ((S.erase i).erase j).filter (fun k => I.pr E back (Z (I.from' back) i) (Z (I.from' back) k)≤I.d)
  let F := fun k => ratioIntegral χ I E Z back t i k
  let z := Z (I.from' back) i
  have hsub := uIcc_subset_Icc (miss_from_mem ht back) ht₁
  have hC : C⊆(univ.erase i).erase j := by
    intro k hk
    have hk' := mem_erase.mp (mem_filter.mp hk).1
    exact mem_erase.mpr ⟨hk'.1,mem_erase.mpr ⟨(mem_erase.mp hk'.2).1,mem_univ _⟩⟩
  have hzero (k : Fin N) (hk : k∈(univ.erase i).erase j) (hk' : k∉C) : F k=0 := by
    have hk₀ := mem_erase.mp (mem_erase.mp hk).2
    apply ratio_integral_zero I E Z χ hχ hd hed hnear S Λ δ m₁ hlist hδ back t i k hi hk₀.1.symm hsub
    intro hk''
    exact hk' (mem_filter.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp hk).1,mem_erase.mpr ⟨hk₀.1,hk''.1⟩⟩,hk''.2⟩)
  have hsum : ∑ k∈(univ.erase i).erase j,F k=∑ k∈C,F k := (sum_subset hC hzero).symm
  have hkb (k : Fin N) (hk : k∈C) : ‖F k‖≤128*I.h*I.pb E back z (Z (I.from' back) k) := by
    have hk' := mem_filter.mp hk
    have hki := mem_erase.mp (mem_erase.mp hk'.1).2
    have hb := ratio_integral_cap I E Z hE ht hZ χ hχ he back t ht₁ i k hki.1.symm
      (fun v hv=>hhalf v hv i hi k hki.2 hki.1.symm (hk'.2.trans hnear))
    refine hb.trans ?_
    calc
      _ ≤ 8*(I.h*(∫ v in Icc I.a I.b,charge N/(ratioRho I E back z (Z (I.from' back) k) v)^2)) :=
        mul_le_mul_of_nonneg_left (ratio_weight_le_h I E hE ht he hh back z _ t ht₁) (by norm_num)
      _ ≤ 8*(I.h*(16*I.pb E back z (Z (I.from' back) k))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hdwell i hi k hki.2) hh) (by norm_num)
      _ = _ := by ring
  change ‖∑ k∈(univ.erase i).erase j,F k‖≤_
  rw [hsum]
  exact (norm_sum_le _ _).trans (sum_le_sum hkb)
end ChaosF.Proofs
