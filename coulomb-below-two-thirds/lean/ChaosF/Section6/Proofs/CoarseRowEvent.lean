module
public import ChaosF.Section6.Proofs.CoarseRowMean
public import ChaosF.Section6.Proofs.CoarseClean
public import RepulsiveChaos.Infra.Product.P2

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory ChaosF.S6 Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- Symmetric omission of full rows; on the resulting retained set,
the column bound follows from the original all-centre omission. -/
theorem coarse_row_event (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf K a : ℝ)
    (hCf : 0 ≤ Cf) (hK : 0 ≤ K) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∃ k N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s : ℝ), N₀ ≤ N →
      ∀ (h : F.Setup s P Bs T pad Cf cf N), scTau N ≤ pad/2 → Cf*scTau N^2 ≤ 1/8 →
      2*Cf*scTau N*(4*scYv N) ≤ (4*scUv N)/4 →
      ∀ (μ : Measure Phase) [IsProbabilityMeasure μ], μ ≤ ENNReal.ofReal K • RepulsiveChaos.markLaw F.E.f s →
      ∃ G : Set (Config N), SampleGood a 1 (Measure.pi fun _ : Fin N => μ) G ∧
      ∀ Z ∈ G, ∃ D : Finset (Fin N), (D.card:ℝ) ≤ C*logScale N^k*likelihoodScale N ∧
        (∀ i ∉ D, ∑ j ∈ Finset.univ.erase i, (F.bplus s Z i j+F.crow s Z i j+F.drow s Z i j) ≤ C*logScale N^k) ∧
        (∀ j, ∑ i ∈ Dᶜ.erase j, (F.bplus s Z i j+F.crow s Z i j+F.drow s Z i j) ≤ C*logScale N^k) := by
  classical
  let B₀ := 32*K*coarseMassK Cf cf+1
  let C₀ := 64*K*coarseMassK Cf cf+32768*K*Cf*RepulsiveChaos.spatialBallConstant^2
  let D₀ := 17^5*(4096*K*(32*Cf*RepulsiveChaos.spatialBallConstant^2+coarseMassK Cf cf)+1)
  have hmass := coarseMassK_nonneg Cf cf hCf
  have hB : 0 < B₀+2*C₀+D₀ := by unfold B₀ C₀ D₀; positivity
  obtain ⟨C,hC,k,N₀,hP⟩ := RepulsiveChaos.omit_rows_proof (α:=Phase) (100315*eta) a (B₀+2*C₀+D₀) 1
    (by norm_num [eta]) ha hB
  refine ⟨6*C,by positivity,k,N₀,?_⟩
  intro F N s hN h hpad hsmall hscale μ hprob hμ
  letI := hprob
  have hm := (coarseRow_meas s P Bs T pad Cf cf h hpad).1
  obtain ⟨D,_,G,hG,hGprob,hD⟩ := hP N hN h.two μ (coarseRow F N s) hm
    (fun z z' => ⟨coarseRow_nonneg F N s z z',coarseRow_le_one F N s z z'⟩)
    (fun z => by simpa only [pow_one,B₀,C₀,D₀,logScale] using coarse_row_mean_bounds s P Bs T pad Cf cf h hpad hsmall hscale μ K hK hμ z)
  refine ⟨G,⟨hG,by simpa only [one_mul,likelihoodScale] using hGprob⟩,?_⟩
  intro Z hZ
  let U := fun i j : Fin N => coarseRow F N s (Z i) (Z j)
  let L := C*logScale N^k
  have ⟨_,_,_,_,_,_,_,_,_,_,_,hlog,_⟩ := coarse_scale_bounds N h.two
  have hL : 0 < L := mul_pos hC (pow_pos (by linarith) _)
  obtain ⟨hcard,hrow⟩ := hD Z hZ
  have hr (i : Fin N) : ∑ j ∈ (D Z)ᶜ.erase i, U i j ≤ L := by
    have he : (D Z)ᶜ.erase i = Finset.univ.filter (fun j => j ≠ i ∧ j ∉ D Z) := by ext j; simp [and_comm]
    rw [he]
    exact hrow i
  obtain ⟨D',hsub,hD',hfull⟩ := coarse_full_rows U (fun i j => coarseRow_nonneg F N s _ _)
    (fun i j => coarseRow_symm F N s _ _) (D Z) L hL hr
  refine ⟨D',?_,?_,?_⟩
  · have hh : (D'.card:ℝ) ≤ 2*((D Z).card:ℝ) := by exact_mod_cast hD'
    have hp : 0 ≤ likelihoodScale N := by unfold likelihoodScale; positivity
    have hl : 0 ≤ logScale N^k := pow_nonneg (by linarith) _
    calc
      _ ≤ 2*(C*likelihoodScale N*logScale N^k) := hh.trans (mul_le_mul_of_nonneg_left hcard zero_le_two)
      _ ≤ 6*C*logScale N^k*likelihoodScale N := by nlinarith [mul_nonneg hC.le (mul_nonneg hl hp)]
  · intro i hi
    simp_rw [coarseRow_eq]
    rw [←Finset.mul_sum]
    have hh := hfull i hi
    change ∑ j ∈ Finset.univ.erase i, coarseRow F N s (Z i) (Z j) ≤ 2*L at hh
    unfold L at hh
    linarith
  · intro j
    simp_rw [coarseRow_eq]
    have he : ∀ i : Fin N, coarseRow F N s (Z i) (Z j) = coarseRow F N s (Z j) (Z i) := fun i => coarseRow_symm F N s _ _
    simp_rw [he]
    rw [←Finset.mul_sum]
    have hsub' : D'ᶜ.erase j ⊆ (D Z)ᶜ.erase j := by
      intro i hi
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hi).1,Finset.mem_compl.mpr fun hd => (Finset.mem_compl.mp (Finset.mem_erase.mp hi).2) (hsub hd)⟩
    have hh := (Finset.sum_le_sum_of_subset_of_nonneg hsub' (fun i _ _ => coarseRow_nonneg F N s (Z j) (Z i))).trans (hr j)
    change ∑ i ∈ D'ᶜ.erase j, coarseRow F N s (Z j) (Z i) ≤ L at hh
    unfold L at hh
    nlinarith
end ChaosF.Proofs
