module
public import ChaosF.Section6.Proofs.CoarseTreeCut
public import RepulsiveChaos.Infra.Product.P2
public import ChaosF.Section6.Proofs.CoarseForestScales

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Classical
open scoped ENNReal

/-- Omit a small set so that the degree into its complement from every
centre is bounded, even for centres that were themselves omitted. -/
theorem coarse_degree_event (a : ℝ) (ha : 0 < a) {α : Type*} [MeasurableSpace α] :
    ∃ C : ℝ, 0 < C ∧ ∃ k N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N →
      ∀ (μ : Measure α) [IsProbabilityMeasure μ] (E : α → α → Prop),
      MeasurableSet {p : α × α | E p.1 p.2} → (∀ x y, E x y ↔ E y x) →
      (∀ x, μ {y | E x y} ≤ ENNReal.ofReal (coarseEdgeBound N)) →
      ∃ H : Set (Fin N → α), MeasurableSet H ∧
      (Measure.pi fun _ : Fin N => μ) Hᶜ ≤ ENNReal.ofReal (Real.exp (-a*likelihoodScale N)) ∧
      ∀ Z ∈ H, ∃ D : Finset (Fin N), (D.card:ℝ) ≤ C*logScale N^k*likelihoodScale N ∧
        ∀ i, (((Dᶜ).filter fun j => (SimpleGraph.fromRel fun i j => E (Z i) (Z j)).Adj i j).card:ℝ) ≤ C*logScale N^k := by
  classical
  obtain ⟨C,hC,k,N₀,hP⟩ := RepulsiveChaos.omit_rows_proof (α:=α) (100315*eta) a 1 0 (by norm_num [eta]) ha zero_lt_one
  refine ⟨C,hC,k,N₀,?_⟩
  intro N hN hN2 μ hprob E hE hsym hmean
  letI := hprob
  let U := fun x y : α => if E x y then (1:ℝ) else 0
  have hUm : Measurable (Function.uncurry U) := by
    exact measurable_const.indicator hE
  have hU (x y : α) : 0 ≤ U x y ∧ U x y ≤ 1 := by unfold U; split_ifs <;> norm_num
  have hn1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1≤N by omega)
  have hn0 : 0 < (N:ℝ) := by linarith
  have hscale : (N:ℝ)*coarseEdgeBound N ≤ 1 := by
    unfold coarseEdgeBound powScale
    conv_lhs => congr; rw [←Real.rpow_one (N:ℝ)]
    rw [←Real.rpow_add hn0]
    exact Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num [eta])
  have hI (x : α) : (N:ℝ)*(∫ y,U x y ∂μ) ≤ 1*RepulsiveChaos.logScale N^0 := by
    have hm : MeasurableSet {y | E x y} := (measurable_const.prodMk measurable_id) hE
    have he : U x = ({y | E x y}).indicator (1 : α → ℝ) := by funext y; by_cases h : E x y <;> simp [U,h]
    rw [he,integral_indicator hm]
    change (N:ℝ)*(∫ y in {y | E x y}, (1:ℝ) ∂μ) ≤ _
    rw [setIntegral_const,smul_eq_mul,mul_one,pow_zero,one_mul]
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hmean x)
    rw [ENNReal.toReal_ofReal (by unfold coarseEdgeBound powScale; positivity)] at hh
    exact (mul_le_mul_of_nonneg_left hh hn0.le).trans hscale
  obtain ⟨D,_,H,hH,hP',hD⟩ := hP N hN hN2 μ U hUm hU hI
  refine ⟨H,hH,hP',?_⟩
  intro Z hZ
  obtain ⟨hcard,hrows⟩ := hD Z hZ
  refine ⟨D Z,by simpa [likelihoodScale,logScale,mul_comm,mul_assoc,mul_left_comm] using hcard,?_⟩
  intro i
  have he : ((D Z)ᶜ.filter fun j => (SimpleGraph.fromRel fun i j => E (Z i) (Z j)).Adj i j).card =
      ((Finset.univ.filter fun j => j ≠ i ∧ j ∉ D Z).filter fun j => E (Z i) (Z j)).card := by
    congr 1
    ext j
    simp only [Finset.mem_filter,Finset.mem_compl,Finset.mem_univ,true_and,SimpleGraph.fromRel_adj]
    rw [←hsym (Z i) (Z j)]
    tauto
  rw [he]
  have hrow := hrows i
  have he' : (∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ j ∉ D Z), U (Z i) (Z j)) =
      (((Finset.univ.filter fun j => j ≠ i ∧ j ∉ D Z).filter fun j => E (Z i) (Z j)).card:ℝ) := by
    rw [Finset.card_eq_sum_ones,Nat.cast_sum]
    simp only [Nat.cast_one,Finset.sum_filter,U]
  rw [he'] at hrow
  exact hrow
end ChaosF.Proofs
