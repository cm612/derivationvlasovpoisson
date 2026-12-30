module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.MatrixFiveEvent
public import ChaosF.Section7.Proofs.MatrixHeavyTrim

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7 Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- Heavy (>1) matrix degrees follow from the capped row on the same
frozen list, without requiring a counting bound for the light edges. -/
theorem matrix_heavy_degree {V : Type*} [DecidableEq V] (S : Finset V)
    (B : V→V→ℝ) (hB : ∀ i j,0≤B i j) (Λ : ℝ)
    (hrow : ∀ i∈S,∑ j∈S.erase i,min 1 (B i j)≤Λ) (i : V) (hi : i∈S) :
    (S.filter fun j=>i≠j ∧ 1<B i j).card≤⌈Λ⌉₊ := by
  let A := S.filter fun j=>i≠j ∧ 1<B i j
  have hsub : A⊆S.erase i := by
    intro j hj
    obtain ⟨hj,hij,_⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_erase.mpr ⟨Ne.symm hij,hj⟩
  have hcard : (A.card:ℝ)≤Λ := by
    calc
      _ = ∑ j∈A,min 1 (B i j) := by
        rw [show (∑ j∈A,min 1 (B i j))=∑ _j∈A,(1:ℝ) from Finset.sum_congr rfl fun j hj=>
          min_eq_left (Finset.mem_filter.mp hj).2.2.le]
        simp
      _ ≤ ∑ j∈S.erase i,min 1 (B i j) := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _=>le_min zero_le_one (hB i j))
      _ ≤ Λ := hrow i hi
  exact_mod_cast hcard.trans (Nat.le_ceil Λ)

/-- Actual heavy five-label bound at a fixed fine radius, with a
deletion on the tested targets only and all near prices on S₀.
The event is independent of the adaptive choice of S₀. -/
theorem matrix_five_heavy_event (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf κ : ℝ) (hκ : 0<κ) :
    ∃ C : ℝ,0<C ∧ ∃ m N₀ : ℕ,∀ (F : Pred) (N : ℕ) (L : Restart N) (back third : Bool)
      (Λ : ℝ),N₀≤N→F.Setup (L.I.from' back) P Bs T pad Cf cf N→L.Ok F Λ→
      scTau N≤pad/2→∀ z∈Icc (F.E.ε N) (scRho N),∀ k : ℕ,1≤k→
      let μ := productLaw F.E.f (L.I.from' back) N
      ∃ G : Set (Config N),MeasurableSet G ∧ μ Gᶜ≤ENNReal.ofReal (Real.exp (-(k:ℝ))) ∧
        ∀ Z∈G,∀ (S₀ : Finset (Fin N)) (Λ₀ : ℝ),L.I.Prices F.E back Λ₀ S₀ Z→
          (∀ i,∑ l∈S₀.erase i,min 1 (L.I.Bker F.E back L.I.d (Z i) (Z l))≤Λ₀)→
          ∃ O : Finset (Fin N),(O.card:ℝ)≤(1+(⌈Λ₀⌉₊:ℝ))^2*(5*(2*Real.exp 1+10)*k) ∧
            ∀ S⊆S₀\O,
            ∑ a∈Finset.univ.filter (fun a : Fin 5→Fin N=>
              (∀ q,a q∈S₀) ∧ a 0∈S ∧ a 1∈S ∧ a 2∈S ∧
              (a (if third then 2 else 0)≠a 3 ∧ 1<L.I.Bker F.E back L.I.d (Z (a (if third then 2 else 0))) (Z (a 3))) ∧
              (a 3≠a 4 ∧ L.I.near F.E back (Z (a 3)) (Z (a 4)))),
              matrixFiveActual F L back third κ z a Z≤
                (2*Real.exp 1+10)*(C*logScale N^m*(N*scTau N^3*L.I.h*dPlus L.I.h N)) := by
  classical
  obtain ⟨C,hC,m,N₀,hEvent⟩ := matrix_five_event P Bs T pad Cf cf κ hκ
  refine ⟨C,hC,m,N₀,?_⟩
  intro F N L back third Λ hN hF hL hpad z hz k hk μ
  obtain ⟨G,hGm,hGp,hG⟩ := hEvent F N L back third Λ hN hF hL hpad z hz k hk
  refine ⟨G,hGm,hGp,?_⟩
  have hs := hF.mem
  let μ₀ := RepulsiveChaos.markLaw F.E.f (L.I.from' back)
  letI : IsProbabilityMeasure μ₀ := (dns_markLaw_facts hF.env.data.toDensData (L.I.from' back)
    ⟨by linarith [hF.ok.start,hs.1,hF.env.data.pad_pos],by linarith [hF.ok.stop,hs.2,hF.env.data.pad_pos]⟩).1
  obtain ⟨_,hB₀,hBsym,_⟩ := matrix_step_kernel_facts L back P Bs T pad Cf cf Λ hF hL hpad (μ:=μ₀) rfl
  intro Z hZ S₀ Λ₀ hprices hcap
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
  let U := fun a : Fin 5→Fin N=>matrixFiveActual F L back third κ z a Z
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
    unfold U matrixFiveActual matrixProbeTuple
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
    (by exact_mod_cast (show 0<k by omega)) (fun w hw J hJ hj=>hG Z hZ w hw J hJ hj)
  refine ⟨O,hO.trans_eq ?_,?_⟩
  · ring
  · simpa only [B,P₀,U,A] using hMass

end ChaosF.Proofs
