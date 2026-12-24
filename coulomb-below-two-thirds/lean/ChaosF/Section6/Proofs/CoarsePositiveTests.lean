module
public import ChaosF.Section6.Proofs.CoarseKernelEvents
public import ChaosF.Section6.Proofs.CoarseTupleRows
public import ChaosF.Section6.Proofs.CoarseChainEvent

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset ChaosF.S6 Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

noncomputable def coarseJconst (A K Cf cf : ℝ) := K*coarseMassK Cf cf*(A+1)^3
noncomputable def coarseBconst (K Cf cf : ℝ) := 32*K*coarseMassK Cf cf+1
noncomputable def coarseCconst (K Cf cf : ℝ) := 17^5*(4096*K*(32*Cf*RepulsiveChaos.spatialBallConstant^2+coarseMassK Cf cf)+1)
noncomputable def coarseEconst (A K Cf cf : ℝ) := 16*K*coarseMassK Cf cf*((A+1)^3+(A+1)^2*(1+Cf))

theorem coarse_pair_event {F : Pred} {N : ℕ} (s A a : ℝ) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (hpad : scTau N ≤ pad/2)
    (hsmall : Cf*scTau N^2 ≤ 1/8) (hA : 0 ≤ A) (ha : 0 < a)
    (μ : Measure Phase) [IsProbabilityMeasure μ] (K : ℝ) (hK : 0 ≤ K)
    (hμ : μ ≤ ENNReal.ofReal K • RepulsiveChaos.markLaw F.E.f s) :
    ∃ G : Set (Config N), SampleGood a 1 (Measure.pi fun _ : Fin N => μ) G ∧
      ∀ Z ∈ G, ∀ (S : Finset (Fin N)) (LJ : ℝ), 0 ≤ LJ →
        (∀ i ∈ S, ∑ j ∈ S.erase i, F.Jw s Z (A+1) (F.hor N) i j ≤ LJ) →
        ∑ i ∈ S, ∑ j ∈ S.erase i, F.Jw s Z (A+1) (F.hor N) i j ≤
          2*Real.exp 1*coarseJconst A K Cf cf*(N:ℝ)*scTau N*scRho N+8*(a+1)*likelihoodScale N*LJ := by
  let μJ := coarseJconst A K Cf cf*charge N*scTau N*scRho N
  let f := coarseJ F N s (A+1)
  have hD : CoarseKernelData μ f (8*(A+1)*jStar N) μJ := coarse_J_kernel s A P Bs T pad Cf cf h hpad hsmall hA μ K hK hμ
  obtain ⟨G,hG,hP,hG'⟩ := coarse_chain_event μ N 1 h.two a ha (fun _ => f)
    (fun _ => hD.meas) (fun _ => 8*(A+1)*jStar N) (fun _ => μJ)
    (fun _ => hD.bpos) (fun _ => hD.mpos) (fun _ => hD.cap) (fun _ => hD.mean)
  refine ⟨G,⟨hG,by simpa only [one_mul] using hP⟩,?_⟩
  intro Z hZ S LJ hLJ hr
  let J := fun i j => f (Z i) (Z j)
  let U := coarseMask S S J
  have hsym : ∀ i j, J i j = J j i := fun i j => coarseJ_symm _ _ _ _ _ _
  have hrow := coarseMask_row S S J LJ hLJ hr
  have hcol := coarseMask_col S S J LJ hLJ (fun i hi => by simp_rw [hsym _ i]; exact hr i hi)
  have hh := hG' Z hZ (fun _ => U) (fun _ i j => coarseMask_bounds S S J (fun i j => (hD.cap _ _).1) i j)
    (fun _ => LJ) (fun _ => hLJ) (fun _ => hrow) (fun _ => hcol)
  rw [coarseMask_pair] at hh
  simp only [Fin.prod_univ_one,Nat.reduceAdd,Nat.cast_ofNat] at hh
  obtain ⟨_,_,_,_,_,_,hq,_,_,_,_,_,_⟩ := coarse_scale_bounds N h.two
  have he : (N:ℝ)^2*μJ = coarseJconst A K Cf cf*(N:ℝ)*scTau N*scRho N := by
    unfold μJ
    rw [show (N:ℝ)^2*(coarseJconst A K Cf cf*charge N*scTau N*scRho N) =
      coarseJconst A K Cf cf*(N:ℝ)*((N:ℝ)*charge N)*scTau N*scRho N by ring,hq]
    ring
  rw [he] at hh
  change ∑ i ∈ S, ∑ j ∈ S.erase i, F.Jw s Z (A+1) (F.hor N) i j ≤ _ at hh
  exact hh.trans_eq (by norm_num; ring)

theorem coarse_triple_event {F : Pred} {N : ℕ} (s A a : ℝ) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (hpad : scTau N ≤ pad/2)
    (hsmall : Cf*scTau N^2 ≤ 1/8) (hscale : 2*Cf*scTau N*(4*scYv N) ≤ (4*scUv N)/4)
    (hA : 0 ≤ A) (ha : 0 < a)
    (μ : Measure Phase) [IsProbabilityMeasure μ] (K : ℝ) (hK : 0 ≤ K)
    (hμ : μ ≤ ENNReal.ofReal K • RepulsiveChaos.markLaw F.E.f s) :
    ∃ G : Set (Config N), SampleGood a 1 (Measure.pi fun _ : Fin N => μ) G ∧
      ∀ Z ∈ G, ∀ (S : Finset (Fin N)) (LJ LC : ℝ), 0 ≤ LJ → 0 ≤ LC →
        (∀ i ∈ S, ∑ j ∈ S.erase i, F.Jw s Z (A+1) (F.hor N) i j ≤ LJ) →
        (∀ i ∈ S, ∑ k ∈ univ.erase i, F.crow s Z i k ≤ LC) →
        (∀ k, ∑ i ∈ S.erase k, F.crow s Z i k ≤ LC) →
        ∑ i ∈ S, ∑ j ∈ S.erase i, F.Jw s Z (A+1) (F.hor N) i j*∑ k ∈ (univ.erase i).erase j, F.crow s Z i k ≤
          2*Real.exp 1*(coarseJconst A K Cf cf*coarseCconst K Cf cf)*(N:ℝ)*scTau N*scRho N*
          (gz 16 N*scTau N^2*gg N^3)*logScale N+18*(a+1)*likelihoodScale N*LJ*LC := by
  let μJ := coarseJconst A K Cf cf*charge N*scTau N*scRho N
  let μC := coarseCconst K Cf cf*logScale N*gz 16 N*charge N*scTau N^2*gg N^3
  let f := coarseJ F N s (A+1)
  let g := coarseCrow F N s
  let bJ := 8*(A+1)*jStar N
  have hJ : CoarseKernelData μ f bJ μJ := coarse_J_kernel s A P Bs T pad Cf cf h hpad hsmall hA μ K hK hμ
  have hC : CoarseKernelData μ g 1 μC := coarse_Crow_kernel s P Bs T pad Cf cf h hpad hsmall hscale μ K hK hμ
  have hD : ∀ j : Fin 2, CoarseKernelData μ (![f,g] j) (![bJ,1] j) (![μJ,μC] j) := by
    intro j; fin_cases j <;> assumption
  obtain ⟨G,hG,hP,hG'⟩ := coarse_chain_event μ N 2 h.two a ha ![f,g] (fun j => (hD j).meas)
    ![bJ,1] ![μJ,μC] (fun j => (hD j).bpos) (fun j => (hD j).mpos) (fun j => (hD j).cap) (fun j => (hD j).mean)
  refine ⟨G,⟨hG,by simpa only [one_mul] using hP⟩,?_⟩
  intro Z hZ S LJ LC hLJ hLC hr hcr hcc
  let J := fun i j => f (Z i) (Z j)
  let C := fun i j => g (Z i) (Z j)
  let U := coarseMask S S J
  let V := coarseMask S univ C
  have hsym : ∀ i j, J i j = J j i := fun i j => coarseJ_symm _ _ _ _ _ _
  have hrow := coarseMask_row S S J LJ hLJ hr
  have hcol := coarseMask_col S S J LJ hLJ (fun i hi => by simp_rw [hsym _ i]; exact hr i hi)
  have hrC := coarseMask_row S univ C LC hLC (fun i hi => by simpa only [C,g,←coarseCrow_eq] using hcr i hi)
  have hcC := coarseMask_col S univ C LC hLC (fun i _ => by simpa only [C,g,←coarseCrow_eq] using hcc i)
  have hk : ∀ j : Fin 2, ∀ i k, 0 ≤ (![U,V] j) i k ∧ (![U,V] j) i k ≤ (![f,g] j) (Z i) (Z k) := by
    intro j i k
    fin_cases j
    · exact coarseMask_bounds S S J (fun i j => (hJ.cap _ _).1) i k
    · exact coarseMask_bounds S univ C (fun i j => (hC.cap _ _).1) i k
  have hl : ∀ j : Fin 2, 0 ≤ (![LJ,LC] j) := by intro j; fin_cases j <;> assumption
  have hr' : ∀ j : Fin 2, ∀ i, ∑ k, (![U,V] j) i k ≤ (![LJ,LC] j) := by intro j i; fin_cases j; exact hrow i; exact hrC i
  have hc' : ∀ j : Fin 2, ∀ i, ∑ k, (![U,V] j) k i ≤ (![LJ,LC] j) := by intro j i; fin_cases j; exact hcol i; exact hcC i
  have hh := hG' Z hZ ![U,V] hk ![LJ,LC] hl hr' hc'
  rw [coarseMask_triple S J C hsym] at hh
  simp only [Fin.prod_univ_succ,Fin.prod_univ_zero,Fin.cons_zero,Matrix.cons_val_zero,Matrix.cons_val_succ,mul_one,Nat.reduceAdd,Nat.cast_ofNat] at hh
  obtain ⟨_,_,_,_,_,_,hq,_,_,_,_,_,_⟩ := coarse_scale_bounds N h.two
  have he : (N:ℝ)^3*(μJ*μC) = (coarseJconst A K Cf cf*coarseCconst K Cf cf)*(N:ℝ)*scTau N*scRho N*(gz 16 N*scTau N^2*gg N^3)*logScale N := by
    unfold μJ μC
    rw [show (N:ℝ)^3*((coarseJconst A K Cf cf*charge N*scTau N*scRho N)*
      (coarseCconst K Cf cf*logScale N*gz 16 N*charge N*scTau N^2*gg N^3)) =
      (coarseJconst A K Cf cf*coarseCconst K Cf cf)*(N:ℝ)*((N:ℝ)*charge N)^2*scTau N*scRho N*(gz 16 N*scTau N^2*gg N^3)*logScale N by ring,hq]
    ring
  rw [he] at hh
  simp only [J,C,f,g,←coarseJ_eq,←coarseCrow_eq] at hh
  linarith
end ChaosF.Proofs
