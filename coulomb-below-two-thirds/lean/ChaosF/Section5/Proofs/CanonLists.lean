module
public import ChaosF.Gen.KernelPiece
public import ChaosF.Section5.Proofs.CanonListSetup

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory CoulombCutoff RepulsiveChaos Classical
open scoped ENNReal

set_option maxHeartbeats 750000 in
theorem canon_lists_proof (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (Bs : ℕ → ℝ) (T pad Cf cf a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∃ m : ℕ, ∀ (C' : ℝ) (m' : ℕ), ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ Kt : Pos → Pos, IsSmoothed Bs (E.K N) (scRho N) Kt → ∃ canon : ℝ → Config N → Finset (Fin N), ∀ t ∈ Icc 0 T,
        ∃ G : Set (Config N), SampleGood a 1 (productLaw E.f t N) G ∧ ∀ Z ∈ G,
          let P := primitivePS E.s E.f E.φ (midK χ Kt N) N (scTau N) t
          let B := primitiveBS E.s E.f E.φ (midK χ Kt N) N (scTau N) t
          (((canon t Z)ᶜ.card : ℝ) ≤ C * logScale N ^ m * likelihoodScale N) ∧ |pairSum (canon t Z) P Z| ≤ (N : ℝ) ^ (-c) * (likelihoodScale N * scTau N) ∧
          (∀ S' ⊆ canon t Z, (S'ᶜ.card : ℝ) ≤ C' * logScale N ^ m' * pPlus (scH N) N → |pairSum S' P Z - pairSum (canon t Z) P Z| ≤ (N : ℝ) ^ (-c) * (likelihoodScale N * scH N)) ∧
          ∀ S' : Finset (Fin N), (S'ᶜ.card : ℝ) ≤ C' * logScale N ^ m' * pPlus (scH N) N → |pairSum S' B Z| ≤ (N : ℝ) ^ (-c) * likelihoodScale N := by
  obtain ⟨C,hC,m,Ns,hSmall⟩ := canon_small_rows χ hχ Bs T pad Cf cf (a+2) (by linarith)
  obtain ⟨cAvg,hAvg,Na,hAvgSum⟩ := avg_sums_proof χ hχ Bs T pad Cf cf (a+1) (by linarith)
  refine ⟨C,hC,m,?_⟩
  intro C' m'
  let A := C+max 0 C'
  let k := max m m'
  have hA : 0<A := add_pos_of_pos_of_nonneg hC (le_max_left _ _)
  obtain ⟨Nl,hLarge⟩ := canon_large_rows χ hχ Bs T pad Cf cf (a+2) A (by linarith) k
  obtain ⟨c,hc,Nb,hAbsorb⟩ := canon_list_absorb C A cAvg (1000*eta) k hC hA hAvg (by norm_num [eta])
  by_cases hp : 0<pad
  · obtain ⟨Nw,hNw⟩ := visit_tau_small (pad/2) (by positivity)
    refine ⟨c,hc,max Ns (max Na (max Nl (max Nb Nw))),?_⟩
    intro E hE hT N hN h2 Kt hKt
    let τ := scTau N
    let p := likelihoodScale N
    let q := charge N
    let h := scH N
    let ε := (N:ℝ)^(-1000*eta)*(h/muPlus h N)
    let L := A*logScale N^k*pPlus h N
    let M := C*q/scRho N
    let K := midK χ Kt N
    let K₁ := radialForce χ K (canonR N)
    let K₂ := fun x=>K x-K₁ x
    let F := fun t b (K' : Pos → Pos) z z'=>q*gen_pcI E.s E.f E.φ K' t τ (canonWeight τ b) z z'
    let Rprop := fun t (Z : Config N) (D : Finset (Fin N))=>
      (D.card:ℝ)≤C*logScale N^m*p ∧ ∀ b : Bool,
        (∀ i,∑ j ∈ Dᶜ.erase i,|F t b K₁ (Z i) (Z j)|≤ε) ∧
        ∀ i j,|F t b K₁ (Z i) (Z j)|≤M
    let canon := fun t Z=>if hd : ∃ D,Rprop t Z D then (Classical.choose hd)ᶜ else Finset.univ
    refine ⟨canon,?_⟩
    intro t ht
    obtain ⟨Gs,hGs,hS⟩ := hSmall E hE hT N (by omega) h2 Kt hKt.smooth hKt.radial hKt.bounds t ht
    obtain ⟨Gl,hGl,hL⟩ := hLarge E hE hT N (by omega) h2 Kt hKt.smooth hKt.radial hKt.bounds t ht
    obtain ⟨Ga,hGa,hAv⟩ := hAvgSum E hE hT N (by omega) h2 Kt hKt t ht
    have hsamp := canon_inter_good h2 (a+1) (productLaw E.f t N) Gs Gl (by convert hGs using 1 <;> ring) (by convert hGl using 1 <;> ring)
    refine ⟨(Gs∩Gl)∩Ga,canon_inter_good h2 a (productLaw E.f t N) (Gs∩Gl) Ga hsamp hGa,?_⟩
    intro Z hZ
    have hd : ∃ D,Rprop t Z D := by
      simpa only [Rprop,F,K₁,K,midK,M,ε,mul_div_assoc] using hS Z hZ.1.1
    let D := Classical.choose hd
    have hD : Rprop t Z D := Classical.choose_spec hd
    have hcanon : canon t Z=Dᶜ := by unfold canon; rw [dif_pos hd]
    have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
    have hτ : 0<τ := Real.rpow_pos_of_pos hn _
    have hp0 : 0<p := Real.rpow_pos_of_pos hn _
    have hq : 0<q := inv_pos.mpr hn
    have hh : 0<h := Real.rpow_pos_of_pos hn _
    have hρ : 0<scRho N := Real.rpow_pos_of_pos hn _
    have hμ : 0<muPlus h N := by unfold muPlus h; rw [canon_hc_exact N h2]; positivity
    have hpPlus : p≤pPlus h N := by unfold pPlus muPlus; exact le_mul_of_one_le_right hp0.le (by linarith [div_nonneg hh.le (show 0≤ChaosF.hc h N by unfold h; rw [canon_hc_exact N h2]; positivity)])
    have hlog : 0≤logScale N := zero_le_one.trans (mid_logScale_one_le N h2)
    have hε : 0≤ε := by positivity
    have hM : 0≤M := by positivity
    have hL0 : 0≤L := by unfold L; exact mul_nonneg (mul_nonneg hA.le (pow_nonneg hlog _)) (hp0.le.trans hpPlus)
    have hτpad : τ≤pad/2 := hNw N (by omega)
    have htW : t∈paddedWindow E.T pad := by rw [hT]; exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have hcov : Icc t (t+τ)⊆paddedWindow E.T pad := by
      intro u hu
      rw [hT]
      exact ⟨by linarith [ht.1,hu.1],by linarith [ht.2,hu.2]⟩
    have hLg (b : Bool) (S : Finset (Fin N)) (hS : (Sᶜ.card:ℝ)≤L) (i : Fin N) :
      |∑ j∈S.erase i,F t b K₂ (Z i) (Z j)|≤ε := hL Z hZ.1.2 b S hS i
    have hDet (b : Bool) := by
      obtain ⟨hEq,hsym₁,hsym₂⟩ := canon_weight_split hE htW N h2 hcov χ hχ Bs Kt hKt b
      exact canon_list_det (F t b K) (F t b K₁) (F t b K₂) hEq hsym₁ hsym₂ Z D M ε L hM hε hL0
        (hD.2 b).2 (hD.2 b).1 (hLg b)
    have hDcard : (D.card:ℝ)≤L := canon_budget_self h2 C C' m m' hC.le D hD.1
    have hScard (S : Finset (Fin N)) (hS : (Sᶜ.card:ℝ)≤C'*logScale N^m'*pPlus h N) :
      ((D∪Sᶜ).card:ℝ)≤L := canon_budget_union h2 C C' m m' hC.le D S hD.1 hS
    have hP (z z' : Phase) : F t false K z z'=primitivePS E.s E.f E.φ K N τ t z z' :=
      (canon_prim_weight E N t hτ false K z z').symm
    have hPfun : F t false K = primitivePS E.s E.f E.φ K N τ t := funext fun z=>funext (hP z)
    have hB (z z' : Phase) : F t true K z z'=τ*primitiveBS E.s E.f E.φ K N τ t z z' :=
      (canon_prim_weight E N t hτ true K z z').symm
    have hBsum (S : Finset (Fin N)) : pairSum S (F t true K) Z=τ*pairSum S (primitiveBS E.s E.f E.φ K N τ t) Z := by
      unfold pairSum
      simp only [hB,Finset.mul_sum]
    have hAbs (b : Bool) : |pairSum Finset.univ (F t b K) Z|≤(N:ℝ)^(-cAvg)*(p*τ) := by
      cases b
      · simpa only [hPfun] using (hAv Z hZ.2).1
      · rw [hBsum,abs_mul,abs_of_pos hτ]
        exact (mul_le_mul_of_nonneg_left (hAv Z hZ.2).2 hτ.le).trans_eq (by ring)
    obtain ⟨hAbs₁,hAbs₂⟩ := hAbsorb N (by omega) h2
    simp only [← neg_mul] at hAbs₁ hAbs₂
    change (N:ℝ)^(-cAvg)*(p*τ)+3*L*ε+2*L^2*M≤(N:ℝ)^(-c)*(p*τ) at hAbs₁
    change L*(2*ε)≤(N:ℝ)^(-c)*(p*h) at hAbs₂
    have hTotal (b : Bool) (S : Finset (Fin N)) (hS : ((D∪Sᶜ).card:ℝ)≤L) :
      |pairSum S (F t b K) Z|≤(N:ℝ)^(-c)*(p*τ) := by
      have hChange := (hDet b).1 S hS
      have htriangle := abs_add_le (pairSum Finset.univ (F t b K) Z) (pairSum S (F t b K) Z-pairSum Finset.univ (F t b K) Z)
      rw [show pairSum Finset.univ (F t b K) Z+(pairSum S (F t b K) Z-pairSum Finset.univ (F t b K) Z)=pairSum S (F t b K) Z by ring] at htriangle
      exact htriangle.trans ((add_le_add (hAbs b) hChange).trans (by
        change (N:ℝ)^(-cAvg)*(p*τ)+(3*L*ε+2*L^2*M)≤_
        linarith only [hAbs₁]))
    rw [hcanon]
    refine ⟨by simpa using hD.1,?_,?_,?_⟩
    · exact (by simpa only [hPfun] using hTotal false Dᶜ (by simpa using hDcard))
    · intro S hSub hS
      have hcard' : (Sᶜ.card:ℝ)≤((D∪Sᶜ).card:ℝ) := by exact_mod_cast Finset.card_le_card (Finset.subset_union_right : Sᶜ⊆D∪Sᶜ)
      have hcard := hcard'.trans (hScard S hS)
      exact (by simpa only [hPfun] using ((hDet false).2 S hSub hcard).trans hAbs₂)
    · intro S hS
      have h := hTotal true S (hScard S hS)
      rw [hBsum,abs_mul,abs_of_pos hτ] at h
      exact le_of_mul_le_mul_left (h.trans_eq (by ring)) hτ
  · exact ⟨1,one_pos,0,fun E hE=>False.elim (hp hE.data.pad_pos)⟩


end ChaosF.Proofs
