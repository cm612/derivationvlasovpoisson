module
public import ChaosF.Section6.Proofs.CoarseTreeEvent

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Classical
open scoped ENNReal

/-- High confidence bound on the number of vertices of oversized
components of the original graph (before omission). -/
theorem coarse_forest_event (a : ℝ) (ha : 0 < a) {α : Type*} [MeasurableSpace α] :
    ∃ C : ℝ, 0 < C ∧ ∃ k N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N →
      ∀ (μ : Measure α) [IsProbabilityMeasure μ] (E : α → α → Prop),
      MeasurableSet {p : α × α | E p.1 p.2} → (∀ x y, E x y ↔ E y x) →
      (∀ x, μ {y | E x y} ≤ ENNReal.ofReal (coarseEdgeBound N)) →
      ∃ H : Set (Fin N → α), MeasurableSet H ∧
        (Measure.pi fun _ : Fin N => μ) Hᶜ ≤ ENNReal.ofReal (2*Real.exp (-a*likelihoodScale N)) ∧
        ∀ Z ∈ H,
          ((Finset.univ.filter fun i : Fin N => 2000 < (coarseGraphComp (SimpleGraph.fromRel fun i j => E (Z i) (Z j)) i).card).card:ℝ) ≤ C*logScale N^k*likelihoodScale N := by
  classical
  obtain ⟨C₁,hC₁,k,N₁,h₁⟩ := coarse_degree_event a ha (α:=α)
  obtain ⟨C₂,hC₂,N₂,h₂⟩ := coarse_tree_event a ha (α:=α)
  let C := (C₁+C₂)*(1+2000*(C₁+1))
  refine ⟨C,by unfold C; positivity,k+k,max N₁ N₂,?_⟩
  intro N hN hN2 μ hprob E hE hsym hmean
  letI := hprob
  obtain ⟨H₁,hH₁,hP₁,hD₁⟩ := h₁ N (by omega) hN2 μ E hE hsym hmean
  obtain ⟨H₂,hH₂,hP₂,hD₂⟩ := h₂ N (by omega) hN2 μ E hE hsym hmean
  refine ⟨H₁ ∩ H₂,hH₁.inter hH₂,?_,?_⟩
  · rw [compl_inter]
    refine (measure_union_le _ _).trans ((add_le_add hP₁ hP₂).trans_eq ?_)
    rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  · intro Z hZ
    obtain ⟨D₁,hD₁c,hD₁r⟩ := hD₁ Z hZ.1
    obtain ⟨D₂,hD₂c,hD₂r⟩ := hD₂ Z hZ.2
    let D := D₁ ∪ D₂
    let G := SimpleGraph.fromRel fun i j => E (Z i) (Z j)
    let L := logScale N
    let p := likelihoodScale N
    let Δ := ⌈C₁*L^k⌉₊
    have ⟨_,_,_,_,_,_,_,_,_,_,_,hL,_⟩ := coarse_scale_bounds N hN2
    have hLk : 1 ≤ L^k := one_le_pow₀ hL
    have hLk0 : 0 ≤ L^k := zero_le_one.trans hLk
    have hn1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    have hp : 1 ≤ p := Real.one_le_rpow hn1 (by norm_num [eta])
    have hD : (D.card:ℝ) ≤ (C₁+C₂)*L^k*p := by
      have hcc : (D.card:ℝ) ≤ D₁.card+D₂.card := by exact_mod_cast Finset.card_union_le D₁ D₂
      change (D₁.card:ℝ) ≤ C₁*L^k*p at hD₁c
      change (D₂.card:ℝ) ≤ C₂*p at hD₂c
      calc
        _ ≤ C₁*L^k*p+C₂*p := hcc.trans (add_le_add hD₁c hD₂c)
        _ ≤ C₁*L^k*p+C₂*L^k*p := add_le_add le_rfl (mul_le_mul_of_nonneg_right (by simpa using mul_le_mul_of_nonneg_left hLk hC₂.le) (by linarith))
        _ = _ := by ring
    have hΔ : (Δ:ℝ) ≤ (C₁+1)*L^k := by
      have hh := Nat.ceil_lt_add_one (show 0 ≤ C₁*L^k by positivity)
      nlinarith
    have hdegree (i : Fin N) : ((Dᶜ).filter fun j => G.Adj i j).card ≤ Δ := by
      have hsub : ((Dᶜ).filter fun j => G.Adj i j) ⊆ ((D₁ᶜ).filter fun j => G.Adj i j) := by
        intro j hj
        obtain ⟨hj,hij⟩ := Finset.mem_filter.mp hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr fun hd => (Finset.mem_compl.mp hj) (Finset.mem_union_left _ hd),hij⟩
      refine (Finset.card_le_card hsub).trans ?_
      have hh := (hD₁r i).trans (Nat.le_ceil (C₁*L^k))
      exact_mod_cast hh
    have hcount := coarseGraph_cut_count G D 2000 Δ (hD₂r D Finset.subset_union_right) (fun i => by convert hdegree i using 1; congr 1; ext j; simp)
    have hcount' : ((Finset.univ.filter fun i => 2000 < (coarseGraphComp G i).card).card:ℝ) ≤ (D.card:ℝ)*(1+2000*(Δ:ℝ)) := by exact_mod_cast hcount
    have hD' : 1+2000*(Δ:ℝ) ≤ (1+2000*(C₁+1))*L^k := by nlinarith
    calc
      _ ≤ (D.card:ℝ)*(1+2000*(Δ:ℝ)) := hcount'
      _ ≤ ((C₁+C₂)*L^k*p)*((1+2000*(C₁+1))*L^k) :=
        mul_le_mul hD hD' (by positivity) (by positivity)
      _ = C*L^(k+k)*p := by rw [pow_add]; unfold C; ring
end ChaosF.Proofs
