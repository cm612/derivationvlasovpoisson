module

public import ChaosF.Section9.Proofs.LngCPartProject
public import ChaosF.Section9.Proofs.LngCShellMax

/-! Sum the projected pair-impulse bounds over the possible partners. -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block)
open Set MeasureTheory Classical

lemma lngC_part_stop {t b : ℝ} (ht : 0 ≤ t) (hb : 0 ≤ b) (g : ℝ → ℝ) :
    (∫ u in (0:ℝ)..t, if u ≤ b then g u else 0) = ∫ u in (0:ℝ)..min t b, g u := by
  simpa only [max_eq_right hb] using lngC_shell_cutoff_integral ht (c := b) g

lemma lngC_part_cover_sum {ι α : Type} [Fintype ι] (V : Finset ι) (G : Finset α)
    (F : α → Finset ι) (ok : ι → Prop) (g : ι → ℝ)
    (hg : ∀ j, 0 ≤ g j) (h : ∀ j ∈ V, ok j ∧ ∃ x ∈ G, j ∈ F x) :
    ∑ j ∈ V, g j ≤ ∑ x ∈ G, ∑ j ∈ F x, (if ok j then g j else 0) := by
  have heq (S : Finset ι) (f : ι → ℝ) :
      ∑ j ∈ S, f j = ∑ j : ι, if j ∈ S then f j else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext j
    simp
  rw [heq V]
  have heq' : ∑ x ∈ G, ∑ j ∈ F x, (if ok j then g j else 0) =
      ∑ x ∈ G, ∑ j : ι, if j ∈ F x then (if ok j then g j else 0) else 0 :=
    Finset.sum_congr rfl fun x _ => heq (F x) _
  rw [heq', Finset.sum_comm]
  apply Finset.sum_le_sum
  intro j _
  have hnon (x : α) (_ : x ∈ G) :
      0 ≤ if j ∈ F x then (if ok j then g j else 0) else 0 := by
    split_ifs <;> first | exact hg j | exact le_rfl
  by_cases hj : j ∈ V
  · obtain ⟨hok, x, hx, hf⟩ := h j hj
    simpa only [if_pos hj, if_pos hf, if_pos hok] using Finset.single_le_sum hnon hx
  · rw [if_neg hj]
    exact Finset.sum_nonneg hnon

theorem lngC_part_integral {N : ℕ} (hN : 2≤N) {T pad : ℝ} {f : ℝ → Phase → ℝ}
    (D : Block N) (hD : S9.Physical D T pad f) (i : Fin N) (t : ℝ) (ht : t ∈ Icc 0 D.tf)
    (V : ℝ → Finset (Fin N)) (e : Fin N → ℝ) (he : ∀ j, 0 ≤ e j) (G : Finset ℝ)
    (F : ℝ → Finset (Fin N)) (X : ℝ → ℝ) (hX : ∀ x∈G, 0<X x)
    (hs : ∀ u∈Icc 0 t, ∀ j∈V u, u≤e j ∧ ∃ x∈G, j∈F x)
    (hi : ∀ x∈G, ∀ u∈Icc 0 t, ‖(D.γ u i).2-(D.γ 0 i).2‖ ≤ X x / 8)
    (hj : ∀ x∈G, ∀ j∈F x, ∀ u∈Icc 0 (min t (e j)), ‖(D.γ u j).2-(D.γ 0 j).2‖ ≤ X x / 8)
    (hh : ∀ x∈G, ∀ j∈F x, ∃ u∈Icc 0 (min t (e j)), X x ≤ D.w u i j) :
    (∫ u in (0:ℝ)..t, ∑ j∈V u, D.F u i j) ≤
      ∑ x∈G, ((F x).card:ℝ)*(32*Real.pi*(charge N/D.ε)/X x) := by
  let g (j : Fin N) (u : ℝ) := if u ≤ e j then D.F u i j else 0
  have hjint (j : Fin N) : IntervalIntegrable (g j) volume 0 t := by
    have h : IntervalIntegrable (fun u => D.F u i j) volume 0 t := ((lngA_phys_F D hD hN i j).mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1] at h ⊢
    exact lngC_shell_cutoff_integrable h
  have hxint (x : ℝ) : IntervalIntegrable (fun u => ∑ j ∈ F x, g j u) volume 0 t := by
    simpa only [Finset.sum_fn] using IntervalIntegrable.sum (F x) (fun j _ => hjint j)
  have hsum : IntervalIntegrable (fun u => ∑ x ∈ G, ∑ j ∈ F x, g j u) volume 0 t := by
    simpa only [Finset.sum_fn] using IntervalIntegrable.sum G (fun x _ => hxint x)
  by_cases hint : IntervalIntegrable (fun u => ∑ j∈V u, D.F u i j) volume 0 t
  · calc
      _ ≤ ∫ u in (0:ℝ)..t, ∑ x ∈ G, ∑ j ∈ F x, g j u := by
        refine intervalIntegral.integral_mono_on ht.1 hint hsum fun u hu => ?_
        refine lngC_part_cover_sum (V u) G F (fun j => u ≤ e j) (D.F u i) (fun j => ?_) (hs u hu)
        unfold Block.F Sparse.pairF
        exact mul_nonneg (by unfold charge; positivity) (norm_nonneg _)
      _ = ∑ x ∈ G, ∑ j ∈ F x, ∫ u in (0:ℝ)..t, g j u := by
        rw [intervalIntegral.integral_finsetSum (fun x _ => hxint x)]
        exact Finset.sum_congr rfl fun x _ => intervalIntegral.integral_finsetSum fun j _ => hjint j
      _ ≤ _ := by
        refine Finset.sum_le_sum fun x hx => ?_
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_le_sum fun j hmem => ?_
        dsimp only [g]
        rw [lngC_part_stop ht.1 (he j)]
        exact lngC_part_project hN D hD i j (hX x hx)
          ⟨le_min ht.1 (he j), (min_le_left _ _).trans ht.2⟩
          (fun u hu => hi x hx u (Icc_subset_Icc_right (min_le_left _ _) hu))
          (hj x hx j hmem) (hh x hx j hmem)
  · rw [intervalIntegral.integral_undef hint]
    have hε : 0 < D.ε := lngB_eps_pos D.β (by omega)
    have hq : 0 ≤ charge N := by unfold charge; positivity
    exact Finset.sum_nonneg fun x hx => by have := hX x hx; positivity

end ChaosF.Proofs
