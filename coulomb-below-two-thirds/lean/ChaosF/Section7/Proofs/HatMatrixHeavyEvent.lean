module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.HatMatrixFiveSelected
public import ChaosF.Section7.Proofs.MatrixHeavyEvent
public import ChaosF.Section7.Proofs.MatrixFiveEvent
public import ChaosF.Section7.Proofs.MatrixHeavyTrim

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7 Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- Actual heavy five-label bound at a fixed fine radius, with a
deletion on the tested targets only and all near prices on S₀.
The event is independent of the adaptive choice of S₀. -/
theorem hat_matrix_five_heavy_event (P : Prof) (hP : P.Ok) (Bs : ℕ→ℝ) (T pad Cf cf κ Cc Cl : ℝ) (mc ml : ℕ) (hκ : 0<κ) (χ : ℝ→ℝ) (hχ : RadialCutoff χ) :
    ∃ C : ℝ,0<C ∧ ∃ m N₀ : ℕ,∀ (F : Pred) (N : ℕ) (L : Restart N) (third : Bool),N₀≤N→F.Setup L.I.a P Bs T pad Cf cf N→OutRestart P F L (Cl*logScale N^ml)→
      scTau N≤pad/2→∀ z∈Icc (F.E.ε N) (scRho N),∀ k : ℕ,1≤k→
      let μ := curJointLaw F N L.I.a
      ∃ G : Set (Config N×(Fin N→Pos)),MeasurableSet G ∧ μ Gᶜ≤ENNReal.ofReal (Real.exp (-(k:ℝ))) ∧
        ∀ p∈G,∀ (S₀ : Finset (Fin N)) (Λ₀ : ℝ),L.I.Prices F.E false Λ₀ S₀ (shift p.1 p.2)→
          (∀ i,∑ l∈S₀.erase i,min 1 (L.I.Bker F.E false L.I.d ((shift p.1 p.2) i) ((shift p.1 p.2) l))≤Λ₀)→
          ∃ O : Finset (Fin N),(O.card:ℝ)≤(1+(⌈Λ₀⌉₊:ℝ))^2*(5*(2*Real.exp 1+10)*k) ∧
            ∀ S⊆S₀\O,
            ∑ a∈Finset.univ.filter (fun a : Fin 5→Fin N=>
              (∀ q,a q∈S₀) ∧ a 0∈S ∧ a 1∈S ∧ a 2∈S ∧
              (a (if third then 2 else 0)≠a 3 ∧ 1<L.I.Bker F.E false L.I.d ((shift p.1 p.2) (a (if third then 2 else 0))) ((shift p.1 p.2) (a 3))) ∧
              (a 3≠a 4 ∧ L.I.near F.E false ((shift p.1 p.2) (a 3)) ((shift p.1 p.2) (a 4)))),
              hatMatrixFiveActual F L third χ κ z ((250000/gz 2 N)*(Cc*logScale N^mc)) a p≤
                (2*Real.exp 1+10)*(C*logScale N^m*(N*scTau N^3*L.I.h*dPlus L.I.h N)) := by
  classical
  obtain ⟨C,hC,m,N₀,hEvent⟩ := hat_matrix_five_test P hP Bs T pad Cf cf κ Cc Cl mc ml hκ χ hχ
  refine ⟨C,hC,m,N₀,?_⟩
  intro F N L third hN hF hOut hpad z hz k hk μ
  obtain ⟨G,hGm,hGp,hG⟩ := hEvent F N L third hN hF hOut hpad z hz k hk
  refine ⟨G,hGm,hGp,?_⟩
  have hL := hOut.1
  let back := false
  have hs := hF.mem
  let μ₀ := RepulsiveChaos.markLaw F.E.f L.I.a
  letI : IsProbabilityMeasure μ₀ := (dns_markLaw_facts hF.env.data.toDensData L.I.a
    ⟨by linarith [hF.ok.start,hs.1,hF.env.data.pad_pos],by linarith [hF.ok.stop,hs.2,hF.env.data.pad_pos]⟩).1
  obtain ⟨_,hB₀,hBsym,_⟩ := matrix_step_kernel_facts L back P Bs T pad Cf cf _ hF hL hpad (μ:=μ₀) rfl
  intro p hp S₀ Λ₀ hprices hcap
  let Z := shift p.1 p.2
  let B := fun i j=>i≠j ∧ 1<L.I.Bker F.E back L.I.d (Z i) (Z j)
  let P₀ := fun i j=>i≠j ∧ L.I.near F.E back (Z i) (Z j)
  have hsB (i j : Fin N) (h : B i j) : B j i := ⟨Ne.symm h.1,(hBsym _ _).symm ▸ h.2⟩
  have hsP (i j : Fin N) (h : P₀ i j) : P₀ j i := by
    have he : L.I.pr F.E back (Z i) (Z j)=L.I.pr F.E back (Z j) (Z i) := by
      unfold Step.pr
      simp only [norm_sub_rev]
    refine ⟨Ne.symm h.1,?_⟩
    change L.I.pr F.E back (Z j) (Z i)≤dPlus L.I.h N
    rw [←he]
    exact h.2
  have hDB (i : Fin N) (hi : i∈S₀) : (S₀.filter (B i)).card≤⌈Λ₀⌉₊ :=
    matrix_heavy_degree S₀ (fun i j=>L.I.Bker F.E back L.I.d (Z i) (Z j)) (fun i j=>(hB₀ _ _).1) Λ₀ (fun i _=>hcap i) i hi
  have hDP (i : Fin N) (hi : i∈S₀) : (S₀.filter (P₀ i)).card≤⌈Λ₀⌉₊ := by
    have he : S₀.filter (P₀ i)=(S₀.erase i).filter (fun j=>L.I.near F.E back (Z i) (Z j)) := by
      ext j
      simp [P₀,Finset.mem_erase,ne_comm,and_assoc,and_left_comm]
    rw [he]
    exact_mod_cast (hprices.degree i hi).trans (Nat.le_ceil Λ₀)
  let U := fun a : Fin 5→Fin N=>hatMatrixFiveActual F L third χ κ z ((250000/gz 2 N)*(Cc*logScale N^mc)) a p
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by have := hF.two; omega)
  have hq : 0<charge N := by unfold charge; positivity
  have hτ : 0<scTau N := Real.rpow_pos_of_pos hn _
  have hh : 0<L.I.h := by
    obtain ⟨ht,hth,_,_,_,_⟩ := pth_prop_time hF.two L hL.level
    exact ht.trans_le hth
  have hnear := matrix_near_price_nonneg L.I F.E back hh hL.order
  have hΘ (z w : Phase) : 0≤matrixTheta F N (L.I.from' back) z w := by
    have hR : 0≤scRf N := Real.rpow_nonneg hn.le _
    unfold matrixTheta coarseB
    exact le_min zero_le_one (mul_nonneg (mul_nonneg hq.le hτ.le) (integral_nonneg fun _=>by positivity))
  have hU (a : Fin 5→Fin N) : 0≤U a := by
    unfold U hatMatrixFiveActual hatMatrixProbeTuple hatMatrixActualWeight
    split_ifs with ht
    · apply mul_nonneg (div_nonneg hq.le (sq_nonneg _))
      unfold matrixFiveAux matrixFiveWeight
      split_ifs <;> first | exact mul_nonneg (mul_nonneg (hΘ _ _) (hB₀ _ _).1) (hnear _ _) | exact (show (0:ℝ)≤0 from le_rfl)
    · exact le_rfl
  let A := C*logScale N^m*(N*scTau N^3*L.I.h*dPlus L.I.h N)
  have hdp : 0<dPlus L.I.h N := Real.rpow_pos_of_pos (mul_pos hn hh) _
  have hlog : 0<logScale N := zero_lt_one.trans_le (prc_logScale_ge_one hF.two)
  have hA : 0<A := by unfold A; positivity
  have hDB' (i : Fin N) (hi : i∈S₀) : (@Finset.filter _ (B i) (fun a=>Classical.propDecidable (B i a)) S₀).card≤⌈Λ₀⌉₊ := by
    rw [Finset.filter_congr_decidable]
    exact hDB i hi
  have hDP' (i : Fin N) (hi : i∈S₀) : (@Finset.filter _ (P₀ i) (fun a=>Classical.propDecidable (P₀ i a)) S₀).card≤⌈Λ₀⌉₊ := by
    rw [Finset.filter_congr_decidable]
    exact hDP i hi
  obtain ⟨O,hO,hMass⟩ := matrix_heavy_trim S₀ B P₀ hsB hsP ⌈Λ₀⌉₊ ⌈Λ₀⌉₊ hDB' hDP' third U hU A k hA
    (by exact_mod_cast (show 0<k by omega)) (fun w hw J hJ hj=>hG p hp w hw J hJ hj)
  refine ⟨O,hO.trans_eq ?_,?_⟩
  · ring
  · simpa only [B,P₀,U,A] using hMass

end ChaosF.Proofs
