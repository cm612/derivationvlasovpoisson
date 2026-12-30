module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section4.Proofs.FarSquareTest

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 500000 in
/-- Frozen S4.far_square_rows, on arbitrary sublists satisfying the given
row budget. No independence of the chosen sublist is assumed. -/
theorem far_square_rows_proof (T pad Cf cf a : ℝ) (ha : 0<a) (C' : ℝ) (m' : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∃ m N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T=T → ∀ N : ℕ, N₀≤N → 2≤N → ∀ I : Step N, I.Inner → I.InTime T → ∀ back,
      ∃ G : Set (Config N), SampleGood a 1 (productLaw E.f (I.from' back) N) G ∧ ∀ Z∈G, ∀ S : Finset (Fin N),
        (∀ i∈S, ∑ j∈S.erase i,I.Bker E back I.d (Z i) (Z j)≤C'*logScale N^m'*(charge N/I.d^3)) →
          ∑ i∈S,(∑ j∈S.erase i,I.Bker E back (dPlus I.h N) (Z i) (Z j))^2≤C*logScale N^m*N := by
  classical
  by_cases hCf : 0<Cf
  swap
  · exact ⟨1,one_pos,0,0,fun E hE => (hCf hE.data.C_pos).elim⟩
  let K₁ := 256*coarseMassK Cf cf+8
  let K₂ := 18496*(3*(coarseMassK Cf cf+64*Cf*RepulsiveChaos.spatialBallConstant^2)+1)
  have hMass := coarseMassK_nonneg Cf cf hCf.le
  have hK₁ : 0≤K₁ := by unfold K₁; positivity
  have hK₂ : 0≤K₂ := by unfold K₂; positivity
  let C := 1+2*Real.exp 1*(K₂+K₁^2)+26*(a+2)*(max C' 0)^2
  have hC : 0<C := by unfold C; positivity
  obtain ⟨N₀,hN₀⟩ := ratio_small_steps Cf hCf
  refine ⟨C,hC,2*m'+2,N₀,?_⟩
  intro E hE hT N hN hN2 I hI ht back
  have ht' : I.InTime E.T := hT.symm ▸ ht
  have hIs : I.Scales := Or.inl hI
  obtain ⟨hh,hh1,hd,_,_⟩ := miss_step_scales I hN2 hIs
  let R := dPlus I.h N
  obtain ⟨hR,hR1,hdR,hrid,hscale⟩ := far_square_scales I hN2 hI
  have hRN : (N:ℝ)^(-1:ℝ)≤R := (capped_d_ge_inv I hN2 hIs).trans hdR
  have hsmall : Cf*I.h^2≤1/4 := (hN₀ N hN hN2 I hIs).2.trans (by norm_num)
  let μ := RepulsiveChaos.markLaw E.f (I.from' back)
  have hs := miss_padded hE ht' (miss_from_mem ht' back)
  letI : IsProbabilityMeasure μ := (dns_markLaw_facts hE.data.toDensData (I.from' back) hs).1
  let f := I.Bker E back R
  let B := charge N/R^3
  let M₁ := K₁*logScale N*charge N
  let M₂ := K₂*charge N
  have hn0 : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hp : 1≤likelihoodScale N := Real.one_le_rpow (by exact_mod_cast (show 1≤N by omega)) (by norm_num [eta])
  have hL : 1≤logScale N := by obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hL,_⟩ := coarse_scale_bounds N hN2; exact hL
  have hq : 0<charge N := by unfold charge; positivity
  have hB : 0≤B := by unfold B; positivity
  have hM₁ : 0≤M₁ := by unfold M₁; positivity
  have hM₂ : 0≤M₂ := by unfold M₂; positivity
  have ⟨hf,hcap,hsym⟩ := far_B_basic I E hE ht' hh R hR back
  have hmean (z : Phase) := (far_B_mean I E hE ht' hN2 hIs R hR hR1 hRN back z).2.2
  have hsecond (z : Phase) : ∫⁻ z',ENNReal.ofReal ((f z z')^2) ∂μ≤ENNReal.ofReal M₂ := by
    have h := far_B_second I E hE ht' hh hh1 hsmall R hR hR1 back z
    change _≤ENNReal.ofReal (K₂*charge N^2/(I.h*R^2)) at h
    rwa [hrid,show K₂*charge N^2/charge N=M₂ by unfold M₂; field_simp] at h
  let n := ⌈(a+1)*likelihoodScale N⌉₊
  have hn : 1≤n := Nat.ceil_pos.mpr (by positivity)
  have hnlo : (a+1)*likelihoodScale N≤(n:ℝ) := Nat.le_ceil _
  have hnhi : (n:ℝ)≤(a+2)*likelihoodScale N := by
    have h := Nat.ceil_lt_add_one (show 0≤(a+1)*likelihoodScale N by positivity)
    change (n:ℝ)<_ at h
    linarith
  obtain ⟨G,hG,hP,hZG⟩ := far_square_test μ N n hn f hf B M₁ M₂ hB hM₁ hM₂ hcap hmean hsecond
  refine ⟨G,⟨hG,?_⟩,?_⟩
  · change (Measure.pi (fun _ : Fin N => μ)) Gᶜ≤_
    rw [one_mul]
    refine hP.trans (ENNReal.ofReal_le_ofReal ?_)
    have h2 : (2:ℝ)≤Real.exp (likelihoodScale N) := by linarith [Real.add_one_le_exp (likelihoodScale N)]
    calc
      _ ≤ Real.exp (likelihoodScale N)*Real.exp (-(a+1)*likelihoodScale N) :=
        mul_le_mul h2 (Real.exp_le_exp.mpr (by linarith)) (by positivity) (by positivity)
      _ = _ := by rw [←Real.exp_add]; congr 1; ring
  intro Z hZ S hrow
  let K := fun i j => if i∈S ∧ j∈S ∧ i≠j then f (Z i) (Z j) else 0
  let A := max C' 0*logScale N^m'*(charge N/I.d^3)
  have hA : 0≤A := by unfold A; positivity
  have hK (i j : Fin N) : 0≤K i j ∧ K i j≤f (Z i) (Z j) := by
    unfold K
    split_ifs
    · exact ⟨(hcap _ _).1,le_rfl⟩
    · exact ⟨le_rfl,(hcap _ _).1⟩
  have hKsym (i j : Fin N) : K i j=K j i := by unfold K f; rw [hsym (Z i) (Z j)]; simp [and_comm,and_left_comm,and_assoc,ne_comm]
  have hKdiag (i : Fin N) : K i i=0 := by simp [K]
  have hKeq (i : Fin N) (hi : i∈S) : ∑ j,K i j=∑ j∈S.erase i,f (Z i) (Z j) := by
    simp only [K,hi,true_and]
    rw [←sum_filter]
    congr 1
    ext j
    simp [ne_comm,and_comm]
  have hKzero (i : Fin N) (hi : i∉S) : ∑ j,K i j=0 := by simp [K,hi]
  have hKr (i : Fin N) : ∑ j,K i j≤A := by
    by_cases hi : i∈S
    · rw [hKeq i hi]
      calc
        _ ≤ ∑ j∈S.erase i,I.Bker E back I.d (Z i) (Z j) := sum_le_sum fun j _ => far_B_mono I E hE ht' hh I.d R hd hdR back _ _
        _ ≤ _ := (hrow i hi).trans (by unfold A; gcongr; exact le_max_left _ _)
    · rw [hKzero i hi]; exact hA
  have hKsum : ∑ i,(∑ j,K i j)^2=∑ i∈S,(∑ j∈S.erase i,f (Z i) (Z j))^2 := by
    rw [←sum_subset (subset_univ S) (fun i _ hi => by rw [hKzero i hi]; norm_num)]
    apply sum_congr rfl
    intro i hi
    rw [hKeq i hi]
  have hbound := hZG Z hZ K hK hKsym hKdiag A hA hKr
  rw [hKsum] at hbound
  have hcharge : (N:ℝ)*charge N=1 := by unfold charge; field_simp
  have hfirst : (N:ℝ)^2*M₂=K₂*N := by unfold M₂ charge; field_simp
  have hthird : (N:ℝ)^3*M₁^2=(K₁^2*logScale N^2)*(N:ℝ) := by unfold M₁ charge; field_simp
  have hinc : (n:ℝ)*A^2≤(a+2)*(max C' 0)^2*logScale N^(2*m')*(N:ℝ) := by
    refine (mul_le_mul_of_nonneg_right hnhi (sq_nonneg A)).trans ?_
    calc
      _ = ((a+2)*(max C' 0)^2*logScale N^(2*m'))*(likelihoodScale N*(charge N/I.d^3)^2) := by unfold A; rw [pow_mul,mul_pow,mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hscale (by positivity)
  have hLbig : 1≤logScale N^(2*m'+2) := one_le_pow₀ hL
  have hlpow : logScale N^(2*m')≤logScale N^(2*m'+2) := pow_le_pow_right₀ hL (by omega)
  have hlpow2 : logScale N^2≤logScale N^(2*m'+2) := pow_le_pow_right₀ hL (by omega)
  refine hbound.trans ?_
  rw [hfirst,hthird]
  change _≤C*logScale N^(2*m'+2)*(N:ℝ)
  have hnn : (0:ℝ)≤N := hn0.le
  have hx : K₂*(N:ℝ)≤K₂*logScale N^(2*m'+2)*(N:ℝ) := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hK₂ hLbig) hnn
  have hy : K₁^2*logScale N^2*(N:ℝ)≤K₁^2*logScale N^(2*m'+2)*(N:ℝ) := by gcongr
  have hz : (a+2)*(max C' 0)^2*logScale N^(2*m')*(N:ℝ)≤(a+2)*(max C' 0)^2*logScale N^(2*m'+2)*(N:ℝ) := by gcongr
  rw [show 26*(n:ℝ)*A^2=26*((n:ℝ)*A^2) by ring]
  calc
    _ ≤ 2*Real.exp 1*(K₂*logScale N^(2*m'+2)*(N:ℝ)+K₁^2*logScale N^(2*m'+2)*(N:ℝ))+
      26*((a+2)*(max C' 0)^2*logScale N^(2*m'+2)*(N:ℝ)) :=
      add_le_add (mul_le_mul_of_nonneg_left (add_le_add hx hy) (by positivity)) (mul_le_mul_of_nonneg_left (hinc.trans hz) (by norm_num))
    _ ≤ _ := by unfold C; nlinarith [show 0≤logScale N^(2*m'+2)*(N:ℝ) by positivity]
end ChaosF.Proofs
