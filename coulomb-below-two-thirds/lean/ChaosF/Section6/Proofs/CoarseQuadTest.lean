module
public import ChaosF.Section6.Proofs.CoarsePositiveTests

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset ChaosF.S6 Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

theorem coarse_quad_event {F : Pred} {N : ℕ} (s A a : ℝ) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (hpad : scTau N ≤ pad/2)
    (hsmall : Cf*scTau N^2 ≤ 1/8) (hscale : 2*Cf*scTau N*(4*scYv N) ≤ (4*scUv N)/4)
    (hA : 0 ≤ A) (ha : 0 < a)
    (μ : Measure Phase) [IsProbabilityMeasure μ] (K : ℝ) (hK : 0 ≤ K)
    (hμ : μ ≤ ENNReal.ofReal K • RepulsiveChaos.markLaw F.E.f s) :
    ∃ G : Set (Config N), SampleGood a 1 (Measure.pi fun _ : Fin N => μ) G ∧
      ∀ Z ∈ G, ∀ (S : Finset (Fin N)) (LJ LB LE : ℝ), 0 ≤ LJ → 0 ≤ LB → 0 ≤ LE →
        (∀ i ∈ S, ‖(Z i).2‖ ≤ logScale N^2) →
        (∀ i ∈ S, ∑ j ∈ S.erase i, F.Jw s Z (A+1) (F.hor N) i j ≤ LJ) →
        (∀ i ∈ S, ∑ k ∈ S.erase i, min 1 (F.Bw s Z (Icc F.α F.θ) i k) ≤ LB) →
        (∀ k ∈ S, ∑ l ∈ S.erase k, coarseAdjReal (F.cgraph s Z A) k l ≤ LE) →
        ∑ i ∈ S, ∑ j ∈ S.erase i, F.Jw s Z (A+1) (F.hor N) i j*
          ∑ k ∈ (S.erase i).erase j, ∑ l ∈ ((S.erase i).erase j).erase k,
            (if (F.cgraph s Z A).Adj k l then min 1 (F.Bw s Z (Icc F.α F.θ) i k) else 0) ≤
          2*Real.exp 1*(coarseJconst A K Cf cf*coarseBconst K Cf cf*coarseEconst A K Cf cf)*(N:ℝ)*scTau N*scRho N*
          (scTau N^2*ff N)*logScale N^3+32*(a+1)*likelihoodScale N*LJ*LB*LE := by
  let μJ := coarseJconst A K Cf cf*charge N*scTau N*scRho N
  let μB := coarseBconst K Cf cf*charge N*scTau N^2*logScale N
  let μE := coarseEconst A K Cf cf*scTau N*scRf N^2*logScale N^2
  let f := coarseJ F N s (A+1)
  let g := coarseBcap F N s
  let e := coarseSlow F N s A Cf
  let bJ := 8*(A+1)*jStar N
  have hJ : CoarseKernelData μ f bJ μJ := coarse_J_kernel s A P Bs T pad Cf cf h hpad hsmall hA μ K hK hμ
  have hB : CoarseKernelData μ g 1 μB := coarse_B_kernel s P Bs T pad Cf cf h hpad hsmall hscale μ K hK hμ
  have hE : CoarseKernelData μ e 1 μE := coarse_Slow_kernel s A P Bs T pad Cf cf h hpad hA μ K hK hμ
  have hD : ∀ j : Fin 3, CoarseKernelData μ (![f,g,e] j) (![bJ,1,1] j) (![μJ,μB,μE] j) := by
    intro j; fin_cases j <;> assumption
  obtain ⟨G,hG,hP,hG'⟩ := coarse_chain_event μ N 3 h.two a ha ![f,g,e] (fun j => (hD j).meas)
    ![bJ,1,1] ![μJ,μB,μE] (fun j => (hD j).bpos) (fun j => (hD j).mpos) (fun j => (hD j).cap) (fun j => (hD j).mean)
  refine ⟨G,⟨hG,by simpa only [one_mul] using hP⟩,?_⟩
  intro Z hZ S LJ LB LE hLJ hLB hLE hv hRowJ hRowB hRowE
  let J := fun i j => f (Z i) (Z j)
  let B := fun i j => g (Z i) (Z j)
  let D := coarseAdjReal (F.cgraph s Z A)
  let U := coarseMask S S J
  let V := coarseMask S S B
  let W := coarseMask S S D
  have hSymJ : ∀ i j, J i j = J j i := fun i j => coarseJ_symm _ _ _ _ _ _
  have hSymB : ∀ i j, B i j = B j i := fun i j => by unfold B g coarseBcap; rw [coarseB_symm F N s (Z i) (Z j)]
  have hSymD : ∀ i j, D i j = D j i := coarseAdjReal_symm (F.cgraph s Z A)
  have hrJ := coarseMask_row S S J LJ hLJ hRowJ
  have hcJ := coarseMask_col S S J LJ hLJ (fun i hi => by simp_rw [hSymJ _ i]; exact hRowJ i hi)
  have hrB := coarseMask_row S S B LB hLB hRowB
  have hcB := coarseMask_col S S B LB hLB (fun i hi => by simp_rw [hSymB _ i]; exact hRowB i hi)
  have hrE := coarseMask_row S S D LE hLE hRowE
  have hcE := coarseMask_col S S D LE hLE (fun i hi => by simp_rw [hSymD _ i]; exact hRowE i hi)
  have hk : ∀ j : Fin 3, ∀ i k, 0 ≤ (![U,V,W] j) i k ∧ (![U,V,W] j) i k ≤ (![f,g,e] j) (Z i) (Z k) := by
    intro j i k
    fin_cases j
    · exact coarseMask_bounds S S J (fun i j => (hJ.cap _ _).1) i k
    · exact coarseMask_bounds S S B (fun i j => (hB.cap _ _).1) i k
    · change 0 ≤ W i k ∧ W i k ≤ e (Z i) (Z k)
      unfold W coarseMask
      split_ifs with hh
      · exact ⟨by unfold D coarseAdjReal; split_ifs <;> norm_num,
          coarseSlow_dominates s A P Bs T pad Cf cf h hpad hA Z i k (hv i hh.1) (hv k hh.2.1)⟩
      · exact ⟨le_rfl,(hE.cap _ _).1⟩
  have hl : ∀ j : Fin 3, 0 ≤ (![LJ,LB,LE] j) := by intro j; fin_cases j <;> assumption
  have hr' : ∀ j : Fin 3, ∀ i, ∑ k, (![U,V,W] j) i k ≤ (![LJ,LB,LE] j) := by intro j i; fin_cases j; exact hrJ i; exact hrB i; exact hrE i
  have hc' : ∀ j : Fin 3, ∀ i, ∑ k, (![U,V,W] j) k i ≤ (![LJ,LB,LE] j) := by intro j i; fin_cases j; exact hcJ i; exact hcB i; exact hcE i
  have hh := hG' Z hZ ![U,V,W] hk ![LJ,LB,LE] hl hr' hc'
  rw [coarseMask_quad S J B D hSymJ] at hh
  simp only [Fin.prod_univ_succ,Fin.prod_univ_zero,Matrix.cons_val_zero,Matrix.cons_val_succ,mul_one,Nat.reduceAdd,Nat.cast_ofNat] at hh
  obtain ⟨_,_,_,_,_,_,hq,_,_,_,_,_,_⟩ := coarse_scale_bounds N h.two
  have he : (N:ℝ)^4*(μJ*(μB*μE)) =
      (coarseJconst A K Cf cf*coarseBconst K Cf cf*coarseEconst A K Cf cf)*(N:ℝ)*scTau N*scRho N*(scTau N^2*ff N)*logScale N^3 := by
    unfold μJ μB μE ff
    rw [show (N:ℝ)^4*((coarseJconst A K Cf cf*charge N*scTau N*scRho N)*
      ((coarseBconst K Cf cf*charge N*scTau N^2*logScale N)*(coarseEconst A K Cf cf*scTau N*scRf N^2*logScale N^2))) =
      (coarseJconst A K Cf cf*coarseBconst K Cf cf*coarseEconst A K Cf cf)*(N:ℝ)^2*((N:ℝ)*charge N)^2*scTau N*scRho N*(scTau N^2*scTau N*scRf N^2)*logScale N^3 by ring,hq]
    ring
  rw [he] at hh
  have he' (i k l : Fin N) : B i k*D k l =
      if (F.cgraph s Z A).Adj k l then min 1 (F.Bw s Z (Icc F.α F.θ) i k) else 0 := by
    unfold D coarseAdjReal B g coarseBcap
    rw [←coarseB_eq]
    split_ifs <;> ring
  simp_rw [he'] at hh
  change ∑ i ∈ S, ∑ j ∈ S.erase i, F.Jw s Z (A+1) (F.hor N) i j * _ ≤ _ at hh
  exact hh.trans_eq (by norm_num; ring)
end ChaosF.Proofs
