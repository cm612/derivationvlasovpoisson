module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.OutOMatFourEvent
public import ChaosF.Section7.Proofs.MatrixFourTrim

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7 Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- The four-distinct-label partner near row on the frozen step list. -/
theorem out_o_mat_four_trim_event (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf κ : ℝ) (hκ : 0<κ) :
    ∃ C : ℝ,0<C ∧ ∃ m N₀ : ℕ,∀ (F : Pred) (N : ℕ) (L : Restart N) (back : Bool)
      (Λ : ℝ),N₀≤N→F.Setup (L.I.from' back) P Bs T pad Cf cf N→L.Ok F Λ→L.Outer→
      scTau N≤pad/2→∀ z∈Icc (F.E.ε N) (scRho N),∀ k : ℕ,1≤k→
      let μ := productLaw F.E.f (L.I.from' back) N
      ∃ G : Set (Config N),MeasurableSet G ∧ μ Gᶜ≤ENNReal.ofReal (Real.exp (-(k:ℝ))) ∧
        ∀ Z∈G,∀ (S₀ : Finset (Fin N)) (Λ₀ : ℝ),L.I.Prices F.E back Λ₀ S₀ Z→
          ∃ O : Finset (Fin N),(O.card:ℝ)≤(1+(⌈Λ₀⌉₊:ℝ))*(4*(2*Real.exp 1+8)*k) ∧
            ∀ S⊆S₀\O,
            ∑ a∈Finset.univ.filter (fun a : Fin 4→Fin N=>
              (∀ q,a q∈S₀) ∧ a 0∈S ∧ a 1∈S ∧ a 2∈S ∧
              (a 0≠a 3 ∧ L.I.pr F.E back (Z (a 0)) (Z (a 3)) ≤ rr L)),
              out_o_mat_four_actual F L back κ z a Z≤
                (2*Real.exp 1+8)*(C*logScale N^m*(N*scTau N^3*L.I.h*rr L)) := by
  classical
  obtain ⟨C,hC,m,N₀,hEvent⟩ := out_o_mat_four_event P Bs T pad Cf cf κ hκ
  refine ⟨C,hC,m,N₀,?_⟩
  intro F N L back Λ hN hF hL hO hpad z hz k hk μ
  obtain ⟨G,hGm,hGp,hG⟩ := hEvent F N L back Λ hN hF hL hO hpad z hz k hk
  refine ⟨G,hGm,hGp,?_⟩
  have hs := hF.mem
  let μ₀ := RepulsiveChaos.markLaw F.E.f (L.I.from' back)
  letI : IsProbabilityMeasure μ₀ := (dns_markLaw_facts hF.env.data.toDensData (L.I.from' back)
    ⟨by linarith [hF.ok.start,hs.1,hF.env.data.pad_pos],by linarith [hF.ok.stop,hs.2,hF.env.data.pad_pos]⟩).1
  intro Z hZ S₀ Λ₀ hprices
  let P₀ := fun i j=>i≠j ∧ L.I.pr F.E back (Z i) (Z j) ≤ rr L
  have hsP (i j : Fin N) (h : P₀ i j) : P₀ j i := by
    have he : L.I.pr F.E back (Z i) (Z j)=L.I.pr F.E back (Z j) (Z i) := by
      unfold Step.pr
      simp only [norm_sub_rev]
    refine ⟨Ne.symm h.1,?_⟩
    change L.I.pr F.E back (Z j) (Z i)≤rr L
    rw [←he]
    exact h.2
  have hDP (i : Fin N) (hi : i∈S₀) : (S₀.filter (P₀ i)).card≤⌈Λ₀⌉₊ := by
    have hN1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by have := hF.two; omega)
    have hrr : rr L ≤ dPlus L.I.h N := by
      unfold rr
      apply div_le_self (Real.rpow_nonneg (mul_nonneg (by positivity : 0 ≤ (N:ℝ)) (by
        obtain ⟨ht,hth,_,_,_,_⟩ := pth_prop_time hF.two L hL.level
        exact (ht.trans_le hth).le)) _)
      exact Real.one_le_rpow hN1 (by norm_num [scLam,powScale,eta])
    have hsub : S₀.filter (P₀ i) ⊆ (S₀.erase i).filter (fun j=>L.I.near F.E back (Z i) (Z j)) := by
      intro j hj
      obtain ⟨hj, hne, hpr⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne.symm,hj⟩,hpr.trans hrr⟩
    have hb : (((S₀.erase i).filter (fun j=>L.I.near F.E back (Z i) (Z j))).card:ℝ) ≤
        (⌈Λ₀⌉₊:ℝ) := (hprices.degree i hi).trans (Nat.le_ceil Λ₀)
    exact (Finset.card_le_card hsub).trans (by exact_mod_cast hb)
  let U := fun a : Fin 4→Fin N=>out_o_mat_four_actual F L back κ z a Z
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by have := hF.two; omega)
  have hq : 0<charge N := by unfold charge; positivity
  have hτ : 0<scTau N := Real.rpow_pos_of_pos hn _
  have hh : 0<L.I.h := by
    obtain ⟨ht,hth,_,_,_,_⟩ := pth_prop_time hF.two L hL.level
    exact ht.trans_le hth
  have hnear := out_o_mat_near_nonneg F L back
  have hΘ (z w : Phase) : 0≤matrixTheta F N (L.I.from' back) z w := by
    have hR : 0≤scRf N := Real.rpow_nonneg hn.le _
    unfold matrixTheta coarseB
    exact le_min zero_le_one (mul_nonneg (mul_nonneg hq.le hτ.le) (integral_nonneg fun _=>by positivity))
  have hU (a : Fin 4→Fin N) : 0≤U a := by
    unfold U out_o_mat_four_actual matrixProbeTuple
    split_ifs with ht
    · apply mul_nonneg (div_nonneg hq.le (sq_nonneg _))
      unfold out_o_mat_four_aux matrixFourWeight
      split_ifs <;> first | exact mul_nonneg (hΘ _ _) (hnear _ _) | exact (show (0:ℝ)≤0 from le_rfl)
    · exact le_rfl
  let A := C*logScale N^m*(N*scTau N^3*L.I.h*rr L)
  have hdp : 0<rr L := (out_o_mat_radius hn L hO) ▸ Real.rpow_pos_of_pos hn _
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
