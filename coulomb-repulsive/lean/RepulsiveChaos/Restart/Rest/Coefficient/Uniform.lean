module
public import RepulsiveChaos.Restart.Rest.Coefficient.Assembly

@[expose] public section
namespace RepulsiveChaos.RestartRest
open MeasureTheory Set Filter Classical
open scoped ENNReal

/-- Same as `exterior_impulse_sums`, with the retained list chosen before the class `J` of sources:
it comes only from the local degree, which does not involve `J`. -/
theorem exterior_impulse_sums_uniform (δ σ T pad Cdata cdata a₀ : ℝ) (tuning : StepTuning) (ht : tuning.Valid)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (ha₀ : 0 < a₀) :
    ∃ C : ℝ, 0 < C ∧ ∃ K N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
    ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
    ∀ a b : ℝ, a ∈ Icc 0 T → b ∈ Icc a T → b-a ≤ stepLength tuning N → 
      ∃ Gd : Set (Config N), SampleGood δ a₀ 1 (productLaw f b N) Gd ∧ ∃ S : Config N → Finset (Fin N),
        (∀ Z ∈ Gd, ((N-(S Z).card:ℕ):ℝ) ≤ C*logScale N^K*likelihoodScale δ N ∧
          ∀ i ∈ S Z, ((localSet (stepSide tuning N) φ a b Z i).card:ℝ) ≤ C*logScale N^K) ∧
        ∀ back : Bool, ∀ J : Finset (Fin N), ∃ Ge : Set (Config N), SampleGood δ a₀ 1 (productLaw f b N) Ge ∧
          ∀ Z ∈ Gd ∩ Ge,
        (∀ i ∈ S Z, ‖∑ k ∈ J.filter (fun k => k ≠ i ∧ k ∉ localSet (stepSide tuning N) φ a b Z i),
            impulseAtEnd δ σ N back f φ a b (Z i) (Z k)‖ ≤
          C*logScale N^K*likelihoodScale δ N*(spacingD N)^2) ∧
        (∑ i ∈ S Z, ‖∑ k ∈ J.filter (fun k => k ≠ i ∧ k ∉ localSet (stepSide tuning N) φ a b Z i),
            impulseAtEnd δ σ N back f φ a b (Z i) (Z k)‖^2) ≤ C*logScale N^K*(N:ℝ)*(spacingD N)^4 := by
  obtain ⟨χ,hχ⟩ := radialCutoff_exists
  obtain ⟨Cg,hCg,Kg,Ng,hDegree⟩ := local_degree δ σ T pad Cdata cdata a₀ tuning ht hδ hδ' hσ hσ' ha₀
  obtain ⟨Ce,hCe,Ke,Ne,hExt⟩ := reference_exterior_integrals δ σ T pad Cdata cdata a₀ tuning ht χ hχ hδ hδ' hσ hσ' ha₀
  let B := 16*tuning.c₀⁻¹^2+2*|Cdata|
  have hB : 0≤B := by unfold B;positivity
  let C := Cg+3*Ce+Cg*B+2*(Cg*B)^2+1
  let K := max (2*Kg) Ke
  have hC : 0<C := by unfold C;positivity
  refine ⟨C,hC,K,max Ng Ne,?_⟩
  intro N hN hN2 f hf φ hφ a b ha hb hlen
  obtain ⟨Gd,hGd,hDeg⟩ := hDegree N (by omega) hN2 f hf φ hφ a b ha hb hlen
  choose! S0 hS0 using hDeg
  have hL' : 1 ≤ logScale N := StepRest.step_logScale_one_le hN2
  have hp' : 0 ≤ likelihoodScale δ N := by unfold likelihoodScale; positivity
  have hCgC : Cg*logScale N^Kg ≤ C*logScale N^K :=
    mul_le_mul (by unfold C; nlinarith only [hCe,hCg,hB, mul_nonneg hCg.le hB, sq_nonneg (Cg*B)])
      (pow_le_pow_right₀ hL' (by unfold K; omega)) (by positivity) hC.le
  refine ⟨Gd,hGd,S0,fun Z hZ => ⟨(hS0 Z hZ).1.trans (mul_le_mul_of_nonneg_right hCgC hp'),
    fun i hi => ((hS0 Z hZ).2 i hi).trans hCgC⟩,?_⟩
  intro back J
  obtain ⟨Ge,hGe,hInt⟩ := hExt N (by omega) hN2 f hf φ hφ a b ha hb hlen J
  refine ⟨Ge,hGe,?_⟩
  intro Z hZ
  obtain ⟨hSc,hdegree⟩ := hS0 Z hZ.1
  obtain ⟨hrows,hrowSq⟩ := hInt Z hZ.2
  let S := S0 Z
  let D := spacingD N
  let L := logScale N
  let p := likelihoodScale δ N
  let F := fun i : Fin N => ‖∑ k∈J.filter (fun k=>k≠i ∧ k∉localSet (stepSide tuning N) φ a b Z i),
    impulseAtEnd δ σ N back f φ a b (Z i) (Z k)‖
  let R := fun i : Fin N => ∫ u in Icc a b,‖exteriorStepRow χ δ σ (stepSide tuning N) f u (fun j=>φ u b (Z j)) J i‖
  let E := Cg*B*L^Kg*D^2
  have hL : 1≤L := StepRest.step_logScale_one_le hN2
  have hp : 1≤p := by unfold p likelihoodScale;exact Real.one_le_rpow (by exact_mod_cast (show 1≤N by omega)) (by linarith)
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hD : 0<D := spacingD_pos (by omega)
  have hND : (N:ℝ)*D^3=1 := by unfold D spacingD;rw [← Real.rpow_mul_natCast hn.le,show (-1/3:ℝ)*(3:ℕ)= -1 by norm_num,Real.rpow_neg_one,mul_inv_cancel₀ hn.ne']
  have hpow1 : L^Kg≤L^K := pow_le_pow_right₀ hL (by unfold K;omega)
  have hpow2 : L^Ke≤L^K := pow_le_pow_right₀ hL (le_max_right _ _)
  have hpow3 : L^(2*Kg)≤L^K := pow_le_pow_right₀ hL (le_max_left _ _)
  have hR0 (i : Fin N) : 0≤R i := integral_nonneg fun _=>norm_nonneg _
  have hF0 (i : Fin N) : 0≤F i := norm_nonneg _
  have hE0 : 0≤E := by unfold E;positivity
  have he (i : Fin N) (hi : i∈S) : F i≤R i+E := by
    refine (exterior_impulse_row_bound δ σ T pad Cdata cdata f hf hN2 hσ (by linarith) φ hφ χ hχ tuning ht a b ha hb hlen back Z J i).trans ?_
    change R i+((localSet (stepSide tuning N) φ a b Z i).card:ℝ)*(16*tuning.c₀⁻¹^2+2*Cdata)*D^2≤_
    have hB' : B = 16*tuning.c₀⁻¹^2+2*Cdata := by unfold B;rw [abs_of_pos hf.C_pos]
    rw [← hB']
    have hd : ((localSet (stepSide tuning N) φ a b Z i).card:ℝ) ≤ Cg*L^Kg := hdegree i hi
    have h := mul_le_mul_of_nonneg_right hd (show 0≤ B*D^2 by positivity)
    unfold E
    nlinarith only [h]
  refine ⟨?_ ,?_⟩
  · intro i hi
    refine (he i hi).trans ?_
    have h₁ := hrows i
    change R i≤Ce*L^Ke*p*D^2 at h₁
    have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow2 hCe.le) (show 0≤p*D^2 by positivity)
    have h₃ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow1 (mul_nonneg hCg.le hB)) (sq_nonneg D)
    have h₄ := mul_le_mul_of_nonneg_left hp (show 0≤Cg*B*L^K*D^2 by positivity)
    unfold E C
    nlinarith only [h₁,h₂,h₃,h₄,show 0≤(Cg+2*Ce+2*(Cg*B)^2+1)*L^K*p*D^2 by positivity]
  · have hs : (∑ i∈S,F i^2)≤(∑ i∈S,(2*(R i)^2+2*E^2)) := by
      apply Finset.sum_le_sum
      intro i hi
      exact (pow_le_pow_left₀ (hF0 i) (he i hi) 2).trans (by nlinarith only [sq_nonneg (R i-E)])
    have hs' : (∑ i∈S,R i^2)≤Ce*L^Ke*D :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun i _ _=>sq_nonneg _)).trans hrowSq
    have hcard : (S.card:ℝ)≤N := by exact_mod_cast S.card_le_univ.trans_eq (Fintype.card_fin N)
    have hterm : 2*(N:ℝ)*E^2=2*(Cg*B)^2*L^(2*Kg)*D := by
      unfold E
      rw [show 2*Kg=Kg*2 by omega, pow_mul L Kg 2]
      have hND' : (N:ℝ)*D^4=D := by rw [pow_succ,← mul_assoc,hND,one_mul]
      calc _ = 2*(Cg*B)^2*(L^Kg)^2*((N:ℝ)*D^4) := by ring
        _ = _ := by rw [hND']
    change (∑ i∈S,F i^2)≤_
    refine hs.trans ?_
    rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul]
    have h₁ := mul_le_mul_of_nonneg_left hs' (show 0≤(2:ℝ) by norm_num)
    have h₂ := (mul_le_mul_of_nonneg_right hcard (show 0≤2*E^2 by positivity)).trans_eq (show (N:ℝ)*(2*E^2)=2*(Cg*B)^2*L^(2*Kg)*D by rw [← hterm];ring)
    have h₃ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow2 (show 0≤2*Ce by positivity)) hD.le
    have h₄ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow3 (show 0≤2*(Cg*B)^2 by positivity)) hD.le
    have hND' : (N:ℝ)*D^4=D := by rw [pow_succ,← mul_assoc,hND,one_mul]
    change _≤C*L^K*(N:ℝ)*D^4
    rw [show C*L^K*(N:ℝ)*D^4=C*L^K*((N:ℝ)*D^4) by ring,hND']
    unfold C
    nlinarith only [h₁,h₂,h₃,h₄,show 0≤(Cg+Ce+Cg*B+1)*L^K*D by positivity]

/-- Lower confidence. -/
theorem sampleGood_mono_conf (δ a : ℝ) {N : ℕ} (μ : Measure (Config N)) (G : Set (Config N))
    (h : SampleGood δ (a+1) 1 μ G) : SampleGood δ a 1 μ G := by
  refine ⟨h.1, h.2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have hp : 0 ≤ likelihoodScale δ N := by unfold likelihoodScale; positivity
  rw [one_mul, one_mul]
  exact Real.exp_le_exp.mpr (by nlinarith only [hp])

set_option maxHeartbeats 700000 in
/-- Uniform form of `clipped_coefficient_test` (`I:coeff` of the paper): the retained list `S Z` is common to
all the classes `J` of sources and all `ell`; only the event `GJ` (the centred exterior rows, bounded for every label) depends on `J`.
This is what the random colouring of the paper uses. -/
theorem clipped_coefficient_uniform (δ σ T pad Cdata cdata a₀ Cstep : ℝ)
    (tuning : StepTuning) (ht : tuning.Valid)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    (ha : 0 < a₀) (hCstep : 0 < Cstep) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∃ K N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
    ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ a b : ℝ, a ∈ Icc 0 T → b ∈ Icc a T → b-a ≤ stepLength tuning N →
    ∀ back : Bool,
      ∃ G₀ : Set (Config N), SampleGood δ a₀ 1 (productLaw f b N) G₀ ∧ ∃ S : Config N → Finset (Fin N),
        (∀ Z ∈ G₀, ((N-(S Z).card:ℕ):ℝ) ≤ C*logScale N^K*likelihoodScale δ N) ∧
        ∀ J : Finset (Fin N), ∃ GJ : Set (Config N), SampleGood δ a₀ 1 (productLaw f b N) GJ ∧
          ∀ Z ∈ G₀ ∩ GJ, ∀ ell : ℝ, (N:ℝ)^(-6:ℝ) ≤ ell → ell ≤ 1 →
        (∀ i ∈ S Z, ‖coefficient δ σ back ell (B*(spacingD N)^2) f φ a b Z J i‖ ≤
          C*logScale N^K*(ell+likelihoodScale δ N*(spacingD N)^2)) ∧
        (∑ i ∈ S Z, ‖coefficient δ σ back ell (B*(spacingD N)^2) f φ a b Z J i‖^2) ≤
          C*logScale N^K*spacingD N := by
  obtain ⟨B,hB,Nb,hBelow⟩ := exterior_below_clip δ σ T pad Cdata cdata tuning ht hδ hδ' hσ hσ'
  obtain ⟨Ce,hCe,Ke,Ne,hExt⟩ := exterior_impulse_sums_uniform δ σ T pad Cdata cdata (a₀+1) tuning ht hδ hδ' hσ hσ' (by linarith)
  obtain ⟨Cp,hCp,Kp,Np,hPrice⟩ := encounter_prices δ σ T pad Cdata cdata (a₀+1) tuning ht hδ hδ' hσ hσ' (by linarith) B hB
  let A := Ce+Cp+2*B+1
  let K := max Ke Kp
  let C := 4*A^2+1
  have hA : 1≤A := by unfold A;linarith
  have hC : 0<C := by unfold C;positivity
  refine ⟨B,C,hB,hC,2*K,max Nb (max Ne Np),?_⟩
  intro f hf φ hφ N hN hN2 a b ha' hb' hlen back
  let D := spacingD N
  let L := logScale N
  let p := likelihoodScale δ N
  let d := stepSide tuning N
  have hD : 0<D := spacingD_pos (by omega)
  have hL : 1≤L := StepRest.step_logScale_one_le hN2
  have hp : 1≤p := by unfold p likelihoodScale;exact Real.one_le_rpow (by exact_mod_cast (show 1≤N by omega)) (by linarith)
  have hND : (N:ℝ)*D^4=D := by
    have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
    have hh : (N:ℝ)*D^3=1 := by unfold D spacingD;rw [← Real.rpow_mul_natCast hn.le,show (-1/3:ℝ)*(3:ℕ)= -1 by norm_num,Real.rpow_neg_one,mul_inv_cancel₀ hn.ne']
    rw [pow_succ,← mul_assoc,hh,one_mul]
  obtain ⟨Ge,hGe,Se,hSe,hExt'⟩ := hExt N (by omega) hN2 f hf φ hφ a b ha' hb' hlen
  obtain ⟨Gp,hGp,hPrice'⟩ := hPrice N (by omega) hN2 f hf φ hφ a b ha' hb' hlen back
  choose! Sp hSp using hPrice'
  have hAe : Ce≤A := by unfold A;linarith
  have hAp : Cp≤A := by unfold A;linarith
  have hAB : 2*B≤A := by unfold A;linarith
  have hpowE : L^Ke≤L^K := pow_le_pow_right₀ hL (le_max_left _ _)
  have hpowP : L^Kp≤L^K := pow_le_pow_right₀ hL (le_max_right _ _)
  have hpow : L^K≤L^(2*K) := pow_le_pow_right₀ hL (by omega)
  have hKe := mul_le_mul hAe hpowE (by positivity : 0≤L^Ke) (by positivity : 0≤A)
  have hKp := mul_le_mul hAp hpowP (by positivity : 0≤L^Kp) (by positivity : 0≤A)
  have hA2 : A≤A^2 := by nlinarith only [hA,sq_nonneg (A-1)]
  refine ⟨Ge∩Gp,sampleGood_two_confidence δ a₀ hδ' hN2 _ _ _ hGe hGp,fun Z=>Se Z∩Sp Z,?_,?_⟩
  · intro Z hZ
    have hcard : ((N-(Se Z∩Sp Z).card:ℕ):ℝ)≤((N-(Se Z).card:ℕ):ℝ)+((N-(Sp Z).card:ℕ):ℝ) := by
      exact_mod_cast card_loss_inter (Se Z) (Sp Z)
    change _≤C*L^(2*K)*p
    have h1 := (hSe Z hZ.1).1
    have h2 := (hSp Z hZ.2).1
    have hs1 := mul_le_mul_of_nonneg_right hKe (by positivity : 0≤p)
    have hs3 := mul_le_mul_of_nonneg_right hKp (by positivity : 0≤p)
    have hs4 := mul_le_mul_of_nonneg_right (mul_le_mul (show 2*A≤C by unfold C;nlinarith only [hA,hA2]) hpow (by positivity) hC.le) (by positivity : 0≤p)
    nlinarith only [hcard,h1,h2,hs1,hs3,hs4]
  intro J
  obtain ⟨GJ,hGJ,hEJ⟩ := hExt' back J
  refine ⟨GJ,sampleGood_mono_conf δ a₀ _ _ hGJ,?_⟩
  intro Z hZ ell hell hell1
  have hell0 : 0≤ell := (by positivity : 0≤(N:ℝ)^(-6:ℝ)).trans hell
  obtain ⟨hE,hE2⟩ := hEJ Z ⟨hZ.1.1,hZ.2⟩
  have hGdeg := (hSe Z hZ.1.1).2
  have hP := (hSp Z hZ.1.2).2
  let S := Se Z∩Sp Z
  have hse : S⊆Se Z := Finset.inter_subset_left
  have hsp : S⊆Sp Z := Finset.inter_subset_right
  let E := fun i : Fin N => ‖∑ j∈J.filter (fun j=>j≠i ∧ j∉localSet d φ a b Z i),impulseAtEnd δ σ N back f φ a b (Z i) (Z j)‖
  let P := fun i : Fin N=>∑ j∈localSet d φ a b Z i,(min ‖impulseAtEnd δ σ N back f φ a b (Z i) (Z j)‖ (1+2*B*D^2))^2
  let W := fun i : Fin N=>‖coefficient δ σ back ell (B*D^2) f φ a b Z J i‖
  have hP0 (i : Fin N) : 0≤P i := Finset.sum_nonneg fun _ _=>sq_nonneg _
  have hBelow' (i j : Fin N) (hj : j∈J.filter (fun j=>j≠i ∧ j∉localSet d φ a b Z i)) :
      clipImpulse ell (B*D^2) (impulseAtEnd δ σ N back f φ a b (Z i) (Z j))=
        (impulseAtEnd δ σ N back f φ a b (Z i) (Z j),0) :=
    (hBelow N (by omega) hN2 f hf φ hφ a b ha' hb' hlen back Z i j (Finset.mem_filter.mp hj).2.1 (Finset.mem_filter.mp hj).2.2 ell hell0).2
  refine ⟨?_,?_⟩
  · intro i hi
    have hdeg := hGdeg i (hse hi)
    have hrow := hE i (hse hi)
    change E i≤Ce*L^Ke*p*D^2 at hrow
    have hsplit := coefficient_row_split δ σ back ell (B*D^2) d hell0 (by positivity) f φ a b Z J i (hBelow' i)
    have hloc : (∑ j∈localSet d φ a b Z i,min ‖impulseAtEnd δ σ N back f φ a b (Z i) (Z j)‖ (ell+2*(B*D^2)))≤
        Ce*L^Ke*(ell+2*(B*D^2)) := by
      refine (Finset.sum_le_sum fun j _=>min_le_right _ _).trans ?_
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hdeg (by positivity)
    have hrow' := mul_le_mul_of_nonneg_right hKe (show 0≤p*D^2 by positivity)
    have hcap : ell+2*(B*D^2)≤A*(ell+p*D^2) := by
      have h := mul_le_mul_of_nonneg_right hAB (sq_nonneg D)
      have h' := mul_le_mul_of_nonneg_left hp (show 0≤A*D^2 by positivity)
      nlinarith only [h,h',mul_le_mul_of_nonneg_right hA hell0]
    have hloc' := mul_le_mul hKe hcap (by positivity : 0≤ell+2*(B*D^2)) (by positivity : 0≤A*L^K)
    have hC' : A+A^2≤C := by unfold C;nlinarith only [hA2,sq_nonneg A]
    have hfin := mul_le_mul_of_nonneg_right (mul_le_mul hC' hpow (by positivity) hC.le) (show 0≤ell+p*D^2 by positivity)
    change W i≤C*L^(2*K)*(ell+p*D^2)
    change W i≤E i+_ at hsplit
    nlinarith only [hsplit,hloc,hloc',hrow,hrow',hfin,mul_nonneg (show 0≤A*L^K by positivity) hell0]
  · have hrow (i : Fin N) (hi : i∈S) : W i^2≤2*E i^2+2*(Ce*L^Ke)*P i := by
      refine (coefficient_row_square δ σ back ell (B*D^2) d hell0 hell1 (by positivity) f φ a b Z J i (hBelow' i)).trans ?_
      have h := mul_le_mul_of_nonneg_right (hGdeg i (hse hi)) (hP0 i)
      rw [show 1+2*(B*D^2)=1+2*B*D^2 by ring]
      change 2*E i^2+2*((localSet d φ a b Z i).card:ℝ)*P i≤_
      change ((localSet d φ a b Z i).card:ℝ)*P i≤Ce*L^Ke*P i at h
      nlinarith only [h]
    have hE' : (∑ i∈S,E i^2)≤Ce*L^Ke*D := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg hse (fun i _ _=>sq_nonneg _)).trans ?_
      change (∑ i∈Se Z,E i^2)≤Ce*L^Ke*D
      change (∑ i∈Se Z,E i^2)≤Ce*L^Ke*(N:ℝ)*D^4 at hE2
      rw [show Ce*L^Ke*(N:ℝ)*D^4=Ce*L^Ke*((N:ℝ)*D^4) by ring,hND] at hE2
      exact hE2
    have hP' : (∑ i∈S,P i)≤Cp*L^Kp*D :=
      (Finset.sum_le_sum_of_subset_of_nonneg hsp (fun i _ _=>hP0 i)).trans hP
    have hsum := Finset.sum_le_sum hrow
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at hsum
    have hE'' := mul_le_mul_of_nonneg_left hE' (show 0≤(2:ℝ) by norm_num)
    have hP'' := mul_le_mul_of_nonneg_left hP' (show 0≤2*(Ce*L^Ke) by positivity)
    have hEcap := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKe (show 0≤(2:ℝ) by norm_num)) hD.le
    have hPcap := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul hKe hKp (by positivity) (by positivity : 0≤A*L^K)) (show 0≤(2:ℝ) by norm_num)) hD.le
    have hfin := mul_le_mul_of_nonneg_right (mul_le_mul (show 2*A≤2*A^2 by linarith) hpow (by positivity) (by positivity : 0≤2*A^2)) hD.le
    have hpowe : (L^K)^2=L^(2*K) := by rw [← pow_mul,show K*2=2*K by omega]
    change (∑ i∈S,W i^2)≤C*L^(2*K)*D
    unfold C
    rw [← hpowe]
    rw [← hpowe] at hfin
    nlinarith only [hsum,hE'',hP'',hEcap,hPcap,hfin,show 0≤(L^K)^2*D by positivity]

end RepulsiveChaos.RestartRest
