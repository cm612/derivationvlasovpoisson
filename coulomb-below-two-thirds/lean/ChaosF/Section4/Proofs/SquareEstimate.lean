module
public import ChaosF.Section4.Proofs.SquarePointwise
public import ChaosF.Section4.Proofs.SquareNearPrice
public import ChaosF.Section4.Proofs.SquareNearForce
public import ChaosF.Section4.Proofs.SquareExteriorRow
public import ChaosF.Section4.Proofs.SquareAssemblyScalars
public import ChaosF.Section4.Proofs.SquareMax
public import ChaosF.Section4.Proofs.MissSum
public import ChaosF.Section4.Proofs.PriceImpulseMean

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000 in
theorem square_estimate_proof (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf Cl : ℝ) (ml m₁ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ I : Step N, I.Scales → I.InTime T → I.P ≤ Cl * logScale N ^ ml * pPlus I.h N →
      ∀ Z : ℝ → Config N, E.Solution Z → ∀ (δ : ℝ) (S : Finset (Fin N)), δ ≤ I.d / 8 → I.IsContactList E Z δ (Cl * logScale N ^ ml) m₁ S → ∀ back,
        I.Prices E back (Cl * logScale N ^ ml) S (Z (I.from' back)) →
        ExteriorImpulseBounds (Cl * logScale N ^ ml) I.h I.d (I.from' back) (I.to' back) (fun u i => outRow (outForce χ E.ζ (E.ε N) I.d) E.f u (I.ref E Z back u) Finset.univ i) →
        (∀ i ∈ S, ∀ j ∈ S, i ≠ j → I.near E back (Z (I.from' back) i) (Z (I.from' back) j) → ∀ u ∈ Icc I.a I.b,
          ‖((Z u i).1 - (Z u j).1) - ((I.ref E Z back u i).1 - (I.ref E Z back u j).1)‖ ≤ max (E.ε N) ‖(I.ref E Z back u i).1 - (I.ref E Z back u j).1‖ / 2) →
          ∃ s : Fin N → ℝ, (∀ i ∈ S, ∀ u ∈ Icc I.a I.b, ‖I.dev E Z back u i‖ ≤ s i) ∧ ∑ i ∈ S, s i ^ 2 ≤ C * logScale N ^ m * I.h := by
  classical
  by_cases hCf : 0<Cf
  swap
  · exact ⟨1,one_pos,0,0,fun E hE => (hCf hE.data.C_pos).elim⟩
  by_cases hCl : 0≤Cl
  swap
  · refine ⟨1,one_pos,0,0,?_⟩
    intro E hE hT N _ hN I hI ht hP Z hZ δ S hδ hlist back hprice hext hhalf
    obtain ⟨A,_,_,hA,_⟩ := hext
    have h0 : 0≤∑ i,A i^2 := sum_nonneg fun _ _=>sq_nonneg _
    obtain ⟨hh,_,_,_,_⟩ := miss_step_scales I hN hI
    have hL : 1≤logScale N := by obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hL,_⟩ := coarse_scale_bounds N hN; exact hL
    have hneg : Cl*logScale N^ml*I.h<0 := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (lt_of_not_ge hCl) (by positivity)) hh
    linarith
  obtain ⟨Cs,hCs,hsec⟩ := square_exterior_secant χ hχ
  obtain ⟨Cm,hCm,mm,n₁,hmiss⟩ := miss_sum_proof χ hχ T pad Cf cf Cl ml m₁
  obtain ⟨n₂,hdwell⟩ := ratio_pair_dwell pad Cf cf hCf
  obtain ⟨n₃,hcore⟩ := miss_core_small
  obtain ⟨n₄,hsmall⟩ := square_feedback_small Cs Cl hCs hCl ml
  let C := 8*(Cl+32768*Cl^2+36*Cm^2*Cl^2)+1
  have hC : 0<C := by unfold C; positivity
  refine ⟨C,hC,2*mm+2*ml+2,max n₁ (max n₂ (max n₃ n₄)),?_⟩
  intro E hE hT N hN hN2 I hI ht hP Z hZ δ S hδ hlist back hprice hext hhalf
  have ht' : I.InTime E.T := hT.symm ▸ ht
  obtain ⟨hh,_,hd,_,_⟩ := miss_step_scales I hN2 hI
  obtain ⟨he,_,_⟩ := price_core_range E hE hN2
  have hed : E.ε N≤I.d/16 := hcore N (by omega) hN2 E.β hE.beta I hI
  let L := logScale N
  let Λ := Cl*L^ml
  have hL : 1≤L := by obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hL,_⟩ := coarse_scale_bounds N hN2; exact hL
  have hΛ : 0≤Λ := by unfold Λ; positivity
  obtain ⟨A,hA,hAmax,hA₂,_,_,_⟩ := hext
  have htend : uIcc (I.from' back) (I.to' back)=Icc I.a I.b := (price_step_ends ht back).2.2.1
  have hA0 (i : Fin N) : 0≤A i := (norm_nonneg _).trans (hA i _ left_mem_uIcc)
  obtain ⟨s,hs0,hs,hsmax⟩ := square_dev_max I E Z hE ht' hZ back
  let B := fun i => ∑ j∈(S.erase i).filter (fun j=>I.near E back (Z (I.from' back) i) (Z (I.from' back) j)),
    128*I.pb E back (Z (I.from' back) i) (Z (I.from' back) j)
  let M := fun i=>I.miss E Z (outForce χ E.ζ (E.ε N) I.d) back S i
  let R := fun i=>Cs*I.h^2*(∑ j∈S,squareKernel I E Z back i j*(s i+s j))
  have hB0 (i : Fin N) : 0≤B i := by
    unfold B
    apply sum_nonneg
    intro j _
    have hr := (ratio_price_min I E hE ht' hN2 back (Z (I.from' back) i) (Z (I.from' back) j)).2.1
    have hu : 0<I.pu E back (Z (I.from' back) i) (Z (I.from' back) j) := (div_pos hr hh).trans_le (le_max_right _ _)
    unfold Step.pb charge
    positivity
  have hM0 (i : Fin N) : 0≤M i := by
    unfold M Step.miss
    refine sum_nonneg fun k _=>intervalIntegral.integral_nonneg ht.order (fun u _=>mul_nonneg (by unfold charge; positivity) (norm_nonneg _))
  have hk0 := square_kernel_nonneg I E Z ht hh hd back
  have hR0 (i : Fin N) : 0≤R i := by
    unfold R
    apply mul_nonneg (by positivity)
    exact sum_nonneg fun j _=>mul_nonneg (hk0 i j) (add_nonneg (hs0 i) (hs0 j))
  have hBbound (i : Fin N) (hi : i∈S) :
      ∑ k∈univ.erase i,∫ u in I.a..I.b,charge N*‖ratioInnerForce χ I E ((Z u i).1-(Z u k).1)‖≤B i :=
    square_near_force I E hE ht' Z hZ χ hχ he hd hed (ratio_d_le_near I hN2 hI) S Λ δ m₁ hlist hδ back hhalf
      (fun i hi j hj => (hdwell N (by omega) hN2 I hI E hE ht' back _ _ (hprice.speed i hi) (hprice.speed j hj)).1) i hi
  have hRbound (i : Fin N) (hi : i∈S) :
      ∑ j∈univ.erase i,I.fdiff E Z (outForce χ E.ζ (E.ε N) I.d) back i j≤R i+M i :=
    square_exterior_row I E Z hE hZ ht' hh hd he χ hχ Cs hCs (hsec E.ζ hE.cut _ _ he hd hed) back s S (fun i _=>hs i) i hi
  have hpoint (i : Fin N) (hi : i∈S) : s i≤A i+B i+M i+R i := by
    obtain ⟨t,hmem,hm⟩ := hsmax i
    rw [hm]
    have hp := square_pointwise I E hE ht' hN2 hh χ hχ hd he Z hZ back t hmem i
    have hAi := hA i t (htend.symm ▸ hmem)
    linarith [hBbound i hi,hRbound i hi]
  let K := 2*Λ*(charge N/I.d^3)
  have hK : 0≤K := by unfold K charge; positivity
  have hr (i : Fin N) (hi : i∈S) : ∑ j∈S,squareKernel I E Z back i j≤K :=
    square_kernel_row I E Z hE hZ ht' hh hd back S Λ δ m₁ hlist i hi
  have hc (j : Fin N) (hj : j∈S) : ∑ i∈S,squareKernel I E Z back i j≤K := by
    calc
      _ = ∑ i∈S,squareKernel I E Z back j i := sum_congr rfl fun i _=>square_kernel_symm I E Z back i j
      _ ≤ _ := hr j hj
  have hschur := square_schur S (squareKernel I E Z back) hk0 K hK hr hc s
  have hfeedback : ∑ i∈S,R i^2≤(1/8:ℝ)*(∑ i∈S,s i^2) := by
    have heq (i : Fin N) : R i^2=(Cs*I.h^2)^2*(∑ j∈S,squareKernel I E Z back i j*(s i+s j))^2 := by unfold R; rw [mul_pow]
    simp_rw [heq,←mul_sum]
    calc
      _ ≤ (Cs*I.h^2)^2*(4*K^2*(∑ i∈S,s i^2)) := mul_le_mul_of_nonneg_left hschur (sq_nonneg _)
      _ = ((Cs*I.h^2)^2*(4*K^2))*(∑ i∈S,s i^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hsmall N (by omega) hN2 I hI) (sum_nonneg fun i _=>sq_nonneg _)
  have hsum := square_absorb S s A B M R (fun i _=>hs0 i) (fun i _=>hA0 i) (fun i _=>hB0 i)
    (fun i _=>hM0 i) (fun i _=>hR0 i) hpoint hfeedback
  have hA₂' : ∑ i∈S,A i^2≤Λ*I.h := (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _=>sq_nonneg _).trans hA₂
  have hB₂ : ∑ i∈S,B i^2≤32768*Λ^2*L^2*I.h := square_near_price_sum I E hE ht' hN2 hI back _ S Λ hΛ hprice
  have hMiss := hmiss E hE hT N (by omega) hN2 I hI ht Z hZ δ S hδ hlist back
  have hM₂ : ∑ i∈S,M i^2≤36*Cm^2*Cl^2*L^(2*mm+2*ml)*I.h :=
    square_miss_squares I hN2 hI Cm Cl hCm hCl mm ml S M (fun i _=>hM0 i) hP hMiss
  refine ⟨s,fun i _=>hs i,hsum.trans ?_⟩
  have hpow (k : ℕ) (hk : k≤2*mm+2*ml+2) : L^k≤L^(2*mm+2*ml+2) := pow_le_pow_right₀ hL hk
  have h1 : Λ*I.h≤Cl*L^(2*mm+2*ml+2)*I.h := by unfold Λ; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hpow ml (by omega)) hCl) hh.le
  have h2 : 32768*Λ^2*L^2*I.h≤32768*Cl^2*L^(2*mm+2*ml+2)*I.h := by
    unfold Λ
    rw [mul_pow,←pow_mul]
    rw [show 32768*(Cl^2*L^(ml*2))*L^2=32768*Cl^2*L^(ml*2+2) by rw [pow_add]; ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hpow _ (by omega)) (by positivity)) hh.le
  have h3 : 36*Cm^2*Cl^2*L^(2*mm+2*ml)*I.h≤36*Cm^2*Cl^2*L^(2*mm+2*ml+2)*I.h :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hpow _ (by omega)) (by positivity)) hh.le
  unfold C
  nlinarith [hA₂'.trans h1,hB₂.trans h2,hM₂.trans h3,show 0≤L^(2*mm+2*ml+2)*I.h by positivity]
end ChaosF.Proofs
