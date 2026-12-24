module
public import RepulsiveChaos.Restart.Rest.Coefficient.ExteriorImpulse

@[expose] public section
namespace RepulsiveChaos.RestartRest
open MeasureTheory Set Filter Classical
open scoped ENNReal

set_option maxHeartbeats 500000 in
/-- CC2, exact blueprint: use the reference instantaneous C4 test and the
full local-degree bound. The loss from subtracting the time-dependent
instantaneous complement for local sources is O_L(D²) per row, so neither
a conditional centring approximation nor a new cutoff is needed. -/
theorem exterior_impulse_sums (δ σ T pad Cdata cdata a₀ : ℝ) (tuning : StepTuning) (ht : tuning.Valid)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (ha₀ : 0 < a₀) :
    ∃ C : ℝ, 0 < C ∧ ∃ K N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
    ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
    ∀ a b : ℝ, a ∈ Icc 0 T → b ∈ Icc a T → b-a ≤ stepLength tuning N → ∀ back : Bool, ∀ J : Finset (Fin N),
      ∃ G : Set (Config N), SampleGood δ a₀ 1 (productLaw f b N) G ∧ ∀ Z ∈ G, ∃ S : Finset (Fin N),
        ((N-S.card:ℕ):ℝ) ≤ C*logScale N^K*likelihoodScale δ N ∧
        (∀ i ∈ S, ‖∑ k ∈ J.filter (fun k => k ≠ i ∧ k ∉ localSet (stepSide tuning N) φ a b Z i),
            impulseAtEnd δ σ N back f φ a b (Z i) (Z k)‖ ≤
          C*logScale N^K*likelihoodScale δ N*(spacingD N)^2) ∧
        (∑ i ∈ S, ‖∑ k ∈ J.filter (fun k => k ≠ i ∧ k ∉ localSet (stepSide tuning N) φ a b Z i),
            impulseAtEnd δ σ N back f φ a b (Z i) (Z k)‖^2) ≤ C*logScale N^K*(N:ℝ)*(spacingD N)^4 := by
  obtain ⟨χ,hχ⟩ := radialCutoff_exists
  obtain ⟨Cg,hCg,Kg,Ng,hDegree⟩ := local_degree δ σ T pad Cdata cdata (a₀+1) tuning ht hδ hδ' hσ hσ' (by linarith)
  obtain ⟨Ce,hCe,Ke,Ne,hExt⟩ := reference_exterior_integrals δ σ T pad Cdata cdata (a₀+1) tuning ht χ hχ hδ hδ' hσ hσ' (by linarith)
  let B := 16*tuning.c₀⁻¹^2+2*|Cdata|
  have hB : 0≤B := by unfold B;positivity
  let C := Cg+3*Ce+Cg*B+2*(Cg*B)^2+1
  let K := max (2*Kg) Ke
  have hC : 0<C := by unfold C;positivity
  refine ⟨C,hC,K,max Ng Ne,?_⟩
  intro N hN hN2 f hf φ hφ a b ha hb hlen back J
  obtain ⟨Gd,hGd,hDeg⟩ := hDegree N (by omega) hN2 f hf φ hφ a b ha hb hlen
  obtain ⟨Ge,hGe,hInt⟩ := hExt N (by omega) hN2 f hf φ hφ a b ha hb hlen J
  refine ⟨Gd∩Ge,sampleGood_two_confidence δ a₀ hδ' hN2 _ _ _ hGd hGe,?_⟩
  intro Z hZ
  obtain ⟨S,hSc,hdegree⟩ := hDeg Z hZ.1
  obtain ⟨hrows,hrowSq⟩ := hInt Z hZ.2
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
  refine ⟨S,hSc.trans ?_,?_ ,?_⟩
  · have h : Cg≤C := by unfold C; nlinarith only [hCe,hCg,hB, mul_nonneg hCg.le hB, sq_nonneg (Cg*B)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul h hpow1 (by positivity) hC.le) (by linarith)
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

end RepulsiveChaos.RestartRest
