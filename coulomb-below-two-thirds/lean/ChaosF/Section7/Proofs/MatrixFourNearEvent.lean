module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.MatrixFourEvent
public import ChaosF.Section7.Proofs.MatrixFourTrim

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7 Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- The four-distinct-label partner near row on the frozen step list. -/
theorem matrix_four_near_event (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf κ : ℝ) (hκ : 0<κ) :
    ∃ C : ℝ,0<C ∧ ∃ m N₀ : ℕ,∀ (F : Pred) (N : ℕ) (L : Restart N) (back : Bool)
      (Λ : ℝ),N₀≤N→F.Setup (L.I.from' back) P Bs T pad Cf cf N→L.Ok F Λ→
      scTau N≤pad/2→∀ z∈Icc (F.E.ε N) (scRho N),∀ k : ℕ,1≤k→
      let μ := productLaw F.E.f (L.I.from' back) N
      ∃ G : Set (Config N),MeasurableSet G ∧ μ Gᶜ≤ENNReal.ofReal (Real.exp (-(k:ℝ))) ∧
        ∀ Z∈G,∀ (S₀ : Finset (Fin N)) (Λ₀ : ℝ),L.I.Prices F.E back Λ₀ S₀ Z→
          ∃ O : Finset (Fin N),(O.card:ℝ)≤(1+(⌈Λ₀⌉₊:ℝ))*(4*(2*Real.exp 1+8)*k) ∧
            ∀ S⊆S₀\O,
            ∑ a∈Finset.univ.filter (fun a : Fin 4→Fin N=>
              (∀ q,a q∈S₀) ∧ a 0∈S ∧ a 1∈S ∧ a 2∈S ∧
              (a 0≠a 3 ∧ L.I.near F.E back (Z (a 0)) (Z (a 3)))),
              matrixFourActual F L back κ z a Z≤
                (2*Real.exp 1+8)*(C*logScale N^m*(N*scTau N^3*L.I.h*dPlus L.I.h N)) := by
  classical
  obtain ⟨C,hC,m,N₀,hEvent⟩ := matrix_four_event P Bs T pad Cf cf κ hκ
  refine ⟨C,hC,m,N₀,?_⟩
  intro F N L back Λ hN hF hL hpad z hz k hk μ
  obtain ⟨G,hGm,hGp,hG⟩ := hEvent F N L back Λ hN hF hL hpad z hz k hk
  refine ⟨G,hGm,hGp,?_⟩
  have hs := hF.mem
  let μ₀ := RepulsiveChaos.markLaw F.E.f (L.I.from' back)
  letI : IsProbabilityMeasure μ₀ := (dns_markLaw_facts hF.env.data.toDensData (L.I.from' back)
    ⟨by linarith [hF.ok.start,hs.1,hF.env.data.pad_pos],by linarith [hF.ok.stop,hs.2,hF.env.data.pad_pos]⟩).1
  intro Z hZ S₀ Λ₀ hprices
  let P₀ := fun i j=>i≠j ∧ L.I.near F.E back (Z i) (Z j)
  have hsP (i j : Fin N) (h : P₀ i j) : P₀ j i := by
    have he : L.I.pr F.E back (Z i) (Z j)=L.I.pr F.E back (Z j) (Z i) := by
      unfold Step.pr
      simp only [norm_sub_rev]
    refine ⟨Ne.symm h.1,?_⟩
    change L.I.pr F.E back (Z j) (Z i)≤dPlus L.I.h N
    rw [←he]
    exact h.2
  have hDP (i : Fin N) (hi : i∈S₀) : (S₀.filter (P₀ i)).card≤⌈Λ₀⌉₊ := by
    have he : S₀.filter (P₀ i)=(S₀.erase i).filter (fun j=>L.I.near F.E back (Z i) (Z j)) := by
      ext j
      simp [P₀,Finset.mem_erase,ne_comm,and_assoc,and_left_comm]
    rw [he]
    exact_mod_cast (hprices.degree i hi).trans (Nat.le_ceil Λ₀)
  let U := fun a : Fin 4→Fin N=>matrixFourActual F L back κ z a Z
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
  have hU (a : Fin 4→Fin N) : 0≤U a := by
    unfold U matrixFourActual matrixProbeTuple
    split_ifs with ht
    · apply mul_nonneg (div_nonneg hq.le (sq_nonneg _))
      unfold matrixFourAux matrixFourWeight
      split_ifs <;> first | exact mul_nonneg (hΘ _ _) (hnear _ _) | exact (show (0:ℝ)≤0 from le_rfl)
    · exact le_rfl
  let A := C*logScale N^m*(N*scTau N^3*L.I.h*dPlus L.I.h N)
  have hdp : 0<dPlus L.I.h N := Real.rpow_pos_of_pos (mul_pos hn hh) _
  have hlog : 0<logScale N := zero_lt_one.trans_le (prc_logScale_ge_one hF.two)
  have hA : 0<A := by unfold A; positivity
  have hDP' (i : Fin N) (hi : i∈S₀) : (@Finset.filter _ (P₀ i) (fun a=>Classical.propDecidable (P₀ i a)) S₀).card≤⌈Λ₀⌉₊ := by
    rw [Finset.filter_congr_decidable]
    exact hDP i hi
  obtain ⟨O,hO,hMass⟩ := matrix_four_trim S₀ P₀ hsP ⌈Λ₀⌉₊ hDP' U hU A k hA
    (by exact_mod_cast (show 0<k by omega)) (fun w hw J hJ hj=>hG Z hZ w hw J hJ hj)
  refine ⟨O,hO.trans_eq ?_,?_⟩
  · ring
  · simpa only [P₀,U,A] using hMass

end ChaosF.Proofs
