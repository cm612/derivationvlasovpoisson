module
public import ChaosF.Section6.Proofs.CoarseTupleMean
public import ChaosF.Section6.Proofs.CoarseTupleTest
public import ChaosF.Section6.Proofs.CoarseChain

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Classical
open scoped ENNReal

noncomputable def coarseChainDistinct {I : Type*} {d : ℕ} (K : Fin d → I → I → ℝ) (t : Fin (d+1) → I) :=
  if Function.Injective t then coarseChain K t else 0

/-- Positive chain test for pair, triple and quadruple weights. Each
adaptive edge kernel is bounded by the corresponding fixed kernel,
and both its row and column sums are controlled. -/
theorem coarse_chain_test {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (N d n : ℕ) (hn : 1 ≤ n) (f : Fin d → α → α → ℝ)
    (hf : ∀ j, Measurable (Function.uncurry (f j)))
    (B M : Fin d → ℝ) (hB : ∀ j, 0 ≤ B j) (hM : ∀ j, 0 ≤ M j)
    (hcap : ∀ j x y, 0 ≤ f j x y ∧ f j x y ≤ B j)
    (hmean : ∀ j x, ∫⁻ y, ENNReal.ofReal (f j x y) ∂μ ≤ ENNReal.ofReal (M j)) :
    ∃ G : Set (Fin N → α), MeasurableSet G ∧
      (Measure.pi fun _ : Fin N => μ) Gᶜ ≤ ENNReal.ofReal (Real.exp (-(n:ℝ))) ∧
      ∀ Z ∈ G, ∀ K : Fin d → Fin N → Fin N → ℝ,
        (∀ j i k, 0 ≤ K j i k ∧ K j i k ≤ f j (Z i) (Z k)) →
        ∀ L : Fin d → ℝ, (∀ j, 0 ≤ L j) →
          (∀ j i, ∑ k, K j i k ≤ L j) → (∀ j k, ∑ i, K j i k ≤ L j) →
          (∑ t : Fin (d+1) → Fin N, coarseChainDistinct K t) ≤
            2*Real.exp 1*((N:ℝ)^(d+1)*∏ j, M j)+2*(n:ℝ)*(d+1)^2*∏ j, L j := by
  classical
  let F := coarseChain f
  have hF : Measurable F := Finset.measurable_prod _ fun j _ => by
    change Measurable (Function.uncurry (f j) ∘ fun Z : Fin (d+1) → α => (Z j.castSucc,Z j.succ))
    exact (hf j).comp ((measurable_pi_apply _).prodMk (measurable_pi_apply _))
  have hFcap (z : Fin (d+1) → α) : 0 ≤ F z ∧ F z ≤ ∏ j, B j :=
    ⟨coarseChain_nonneg f (fun j x y => (hcap j x y).1) z,
      Finset.prod_le_prod₀ (fun j _ => (hcap j _ _).1) fun j _ => (hcap j _ _).2⟩
  have hFmean : ∫ z, F z ∂(Measure.pi fun _ : Fin (d+1) => μ) ≤ ∏ j, M j :=
    coarse_tree_product_real μ Fin.castSucc (fun j => by simp) f hf B M hB hM hcap hmean
  obtain ⟨G,hG,hP,hG'⟩ := coarse_tuple_test μ N (d+1) n (by omega) hn F hF _ (Finset.prod_nonneg fun j _ => hB j)
    hFcap _ (Finset.prod_nonneg fun j _ => hM j) hFmean
  refine ⟨G,hG,hP,?_⟩
  intro Z hZ K hK L hL hr hc
  let W := fun t : Fin (d+1) → Fin N => coarseChainDistinct K t
  let V := fun t : Fin (d+1) → Fin N => coarseTupleValue F t Z
  have hWV (t : Fin (d+1) → Fin N) : 0 ≤ W t ∧ W t ≤ V t := by
    unfold W V coarseChainDistinct coarseTupleValue
    split_ifs
    · exact ⟨coarseChain_nonneg K (fun j x y => (hK j x y).1) t,
        Finset.prod_le_prod₀ (fun j _ => (hK j _ _).1) (fun j _ => (hK j _ _).2)⟩
    · exact ⟨le_rfl,le_rfl⟩
  let w := fun t => if V t=0 then 0 else W t/V t
  have hw (t : Fin (d+1) → Fin N) : 0 ≤ w t ∧ w t ≤ 1 := by
    have h := hWV t
    unfold w
    split_ifs with hz
    · exact ⟨le_rfl,zero_le_one⟩
    · have hv : 0 < V t := lt_of_le_of_ne (h.1.trans h.2) (Ne.symm hz)
      exact ⟨div_nonneg h.1 hv.le,(div_le_iff₀ hv).mpr (by simpa using h.2)⟩
  have he (t : Fin (d+1) → Fin N) : w t*V t=W t := by
    unfold w
    split_ifs with ht
    · have hh := hWV t
      rw [ht] at hh
      rw [zero_mul,le_antisymm hh.2 hh.1]
    · field_simp
  have hinc (i : Fin N) : ∑ t ∈ Finset.univ.filter (fun t : Fin (d+1) → Fin N => i ∈ Finset.univ.image t),
      w t*V t ≤ (d+1:ℝ)*∏ j, L j := by
    simp_rw [he]
    have hbound : ∑ t ∈ Finset.univ.filter (fun t : Fin (d+1) → Fin N => i ∈ Finset.univ.image t), coarseChain K t ≤
        (d+1:ℝ)*∏ j, L j := by
      convert coarseChain_incidence K L (fun j i k => (hK j i k).1) hL hr hc i using 1
      congr 1
      ext t
      simp
    refine (Finset.sum_le_sum fun t _ => ?_).trans hbound
    unfold W coarseChainDistinct
    split_ifs
    · exact le_rfl
    · exact coarseChain_nonneg K (fun j x y => (hK j x y).1) t
  have hh := hG' Z hZ w hw ((d+1:ℝ)*∏ j, L j) (mul_nonneg (by positivity) (Finset.prod_nonneg fun j _ => hL j)) hinc
  change ∑ t, w t*V t ≤ _ at hh
  simp_rw [he] at hh
  refine hh.trans_eq ?_
  push_cast
  ring
end ChaosF.Proofs
