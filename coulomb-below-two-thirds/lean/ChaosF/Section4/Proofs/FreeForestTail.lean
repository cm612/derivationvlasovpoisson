module
public import ChaosF.Section4.Proofs.FreeForestBad
public import RepulsiveChaos.Restart.Pure.Canon
public import ChaosF.Section6.Proofs.PairCapScales

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Finset Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- At a prescribed confidence, the total number of vertices in large
components is at most p, with no polylogarithmic enlargement. -/
theorem free_forest_tail {α : Type*} [MeasurableSpace α] (a b c : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hc : 1 < c) (m : ℕ) (hm : c ≤ b*(1-1/(m+1:ℝ))) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N →
      ∀ (μ : Measure α) [IsProbabilityMeasure μ] (E : α → α → Prop),
      MeasurableSet {q : α × α | E q.1 q.2} → (∀ x y,E x y ↔ E y x) →
      (∀ x, μ {y | E x y} ≤ ENNReal.ofReal ((N:ℝ)^(-b))) →
      ∃ G : Set (Fin N → α), MeasurableSet G ∧ (Measure.pi fun _ : Fin N => μ) Gᶜ ≤ ENNReal.ofReal (Real.exp (-a*likelihoodScale N)) ∧
      ∀ Z∈G, ((univ.filter fun i => m < (coarseGraphComp (SimpleGraph.fromRel fun i j => E (Z i) (Z j)) i).card).card:ℝ) ≤ likelihoodScale N := by
  classical
  obtain ⟨N₁,h₁⟩ := cap_small_power (c-1) (Real.exp (-(a+2))/Real.exp 1) (by linarith) (by positivity)
  obtain ⟨N₂,h₂⟩ := RepulsiveChaos.polylog_le_rpow (100315*eta) 1 (by norm_num [eta]) 1 one_pos.le
  refine ⟨max N₁ N₂,?_⟩
  intro N hN hN2 μ hμ E hE hs hmean
  letI := hμ
  let P := Measure.pi fun _ : Fin N => μ
  let p := likelihoodScale N
  let B := fun k : Fin (N+1) => ⋃ S : {S : Finset (Fin N) // S.card = k.val}, freeSubsetEvent E m S.val
  let Bad := ⋃ k : Fin (N+1), if p < (k.val:ℝ) then B k else ∅
  have hBad : MeasurableSet Bad := by
    apply MeasurableSet.iUnion
    intro k
    split_ifs
    · exact MeasurableSet.iUnion (fun S => free_subset_meas E hE m S.val)
    · exact MeasurableSet.empty
  have hN1 : 1 ≤ N := by omega
  have hNreal : (1:ℝ) ≤ N := by exact_mod_cast hN1
  have hn : (0:ℝ) < N := by linarith
  have hp : 1 ≤ p := Real.one_le_rpow hNreal (by norm_num [eta])
  have hsmall : Real.exp 1*(N:ℝ)*(N:ℝ)^(-c) ≤ Real.exp (-(a+2)) := by
    have hh := h₁ N (by omega)
    calc
      _ = Real.exp 1*(N:ℝ)^(-(c-1)) := by
        rw [mul_assoc]
        nth_rw 1 [←Real.rpow_one (N:ℝ)]
        rw [←Real.rpow_add hn]
        congr 2
        ring
      _ ≤ Real.exp 1*(Real.exp (-(a+2))/Real.exp 1) := mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le
      _ = _ := by field_simp
  have hB (k : Fin (N+1)) : P (B k) ≤ ENNReal.ofReal ((Real.exp 1*(N:ℝ)*(N:ℝ)^(-c))^k.val) := by
    let F := {S : Finset (Fin N) // S.card = k.val}
    have hcard : Fintype.card F = N.choose k.val := by
      let e : F ≃ ↑((univ : Finset (Fin N)).powersetCard k.val) :=
        ⟨fun S => ⟨S.val,mem_powersetCard.mpr ⟨subset_univ _,S.property⟩⟩,
          fun S => ⟨S.val,(mem_powersetCard.mp S.property).2⟩,fun S => Subtype.ext rfl,fun S => Subtype.ext rfl⟩
      rw [Fintype.card_congr e,Fintype.card_coe,card_powersetCard,card_univ,Fintype.card_fin]
    let D := ENNReal.ofReal ((k.val:ℝ)^k.val*((N:ℝ)^(-c))^k.val)
    have hS (S : F) : P (freeSubsetEvent E m S.val) ≤ D := by
      simpa only [S.property,D] using free_subset_bound μ hN1 E hE m b c hb hm hmean S.val
    calc
      _ ≤ ∑ S : F, P (freeSubsetEvent E m S.val) := measure_iUnion_fintype_le _ _
      _ ≤ ∑ _S : F, D := sum_le_sum fun S _ => hS S
      _ = ENNReal.ofReal (((N.choose k.val:ℕ):ℝ)*(k.val:ℝ)^k.val*((N:ℝ)^(-c))^k.val) := by
        simp only [sum_const,card_univ,nsmul_eq_mul,hcard,D]
        rw [←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (free_count_scalar N k.val) (by positivity)
  have hB' (k : Fin (N+1)) : P (if p < (k.val:ℝ) then B k else ∅) ≤
      ENNReal.ofReal (Real.exp (-(a+2)*p)) := by
    split_ifs with hk
    · refine (hB k).trans (ENNReal.ofReal_le_ofReal ?_)
      calc
        _ ≤ (Real.exp (-(a+2)))^k.val := pow_le_pow_left₀ (by positivity) hsmall _
        _ = Real.exp (-(a+2)*(k.val:ℝ)) := by rw [←Real.exp_natCast_mul]; congr 1; ring
        _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith)
    · simp
  have hlog : Real.log ((N+1:ℕ):ℝ) ≤ p := by
    have hle : Real.log ((N+1:ℕ):ℝ) ≤ RepulsiveChaos.logScale N := by
      unfold RepulsiveChaos.logScale
      exact Real.log_le_log (by positivity) (by push_cast; linarith)
    have hh := h₂ N (by omega)
    exact hle.trans (by simpa only [one_mul,pow_one,p,likelihoodScale] using hh)
  have hExp : ((N+1:ℕ):ℝ) ≤ Real.exp p := by
    rw [←Real.exp_log (show (0:ℝ) < (N+1:ℕ) by positivity)]
    exact Real.exp_le_exp.mpr hlog
  refine ⟨Badᶜ,hBad.compl,?_,?_⟩
  · rw [compl_compl]
    refine (measure_iUnion_fintype_le _ _).trans ?_
    have hh := sum_le_sum (s:=univ) (fun k _ => hB' k)
    refine hh.trans ?_
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ Real.exp p*Real.exp (-(a+2)*p) := mul_le_mul_of_nonneg_right hExp (Real.exp_pos _).le
      _ ≤ _ := by rw [←Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith
  · intro Z hZ
    let graph := SimpleGraph.fromRel fun i j => E (Z i) (Z j)
    let S := univ.filter fun i => m < (coarseGraphComp graph i).card
    change (S.card:ℝ) ≤ p
    by_contra! hb
    let k : Fin (N+1) := ⟨S.card,by have := card_le_univ S; simp at this; omega⟩
    let U : {S : Finset (Fin N) // S.card = k.val} := ⟨S,rfl⟩
    have hW := free_bad_witness E hs Z m
    have hZB : Z ∈ B k := mem_iUnion.mpr ⟨U,hW⟩
    exact hZ (mem_iUnion.mpr ⟨k,by rw [if_pos hb]; exact hZB⟩)
end ChaosF.Proofs
