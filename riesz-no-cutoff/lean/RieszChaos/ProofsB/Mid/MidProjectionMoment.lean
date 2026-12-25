module

public import RieszChaos.ProofsB.Mid.MidSumMultiplicity

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.Proofs Set MeasureTheory Finset
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

/-- Squared version of the N4 summation estimate. Fully centered
triple, centered pairs, and single projection have exactly the
N^{-1}, 1, and N factors after normalizing by N². The four
component kernels are the canonical Hoeffding decomposition. -/
theorem mid_projection_moment {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {N : ℕ} (hN : 1≤N) {V : X→X→X→ℝ}
    (hm : Measurable (fun p : X×X×X=>V p.1 p.2.1 p.2.2))
    {B : ℝ} (hB : 0≤B) (hb : ∀ i j k,|V i j k|≤B)
    (hj : ∀ i k,∫ j,V i j k ∂μ=0) :
    let I := midProjI μ V
    let K := midProjK μ V
    let J := midProjIK μ V
    let W := midProjRest μ V
    ∫ Z : Fin N→X,(((N:ℝ)^2)⁻¹*midTripleSum (fun i j k=>V (Z i) (Z j) (Z k)))^2
      ∂(Measure.pi fun _ : Fin N=>μ) ≤
      24*((N:ℝ)⁻¹*(∫ q : X×X×X,W q.1 q.2.1 q.2.2^2 ∂(μ.prod (μ.prod μ)))+
        (∫ i,∫ j,(K i j-J j)^2 ∂μ ∂μ)+
        (∫ j,∫ k,(I j k-J j)^2 ∂μ ∂μ)+
        (N:ℝ)*(∫ j,J j^2 ∂μ)) := by
  intro I K J W
  let P (i j : X) := K i j-J j
  let Q (j k : X) := I j k-J j
  let ρ := Measure.pi fun _ : Fin N=>μ
  have hN0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  obtain ⟨hWb,hWm,hWi,hWj,hWk,hIm,hKm,hJm,hIj,hKj,hJ0,hIK⟩ := mid_projection_centered μ V hm hB hb hj
  have hbounded {Y : Type} [MeasurableSpace Y] (ρ : Measure Y) [IsProbabilityMeasure ρ]
      (g : Y→ℝ) (hg : Measurable g) (D : ℝ) (hgB : ∀ q,|g q|≤D) : Integrable g ρ :=
    (integrable_const D).mono' hg.aestronglyMeasurable (ae_of_all _ fun q=>by simpa [Real.norm_eq_abs] using hgB q)
  have hbn (g : X→ℝ) (hg : Measurable g) (hgB : ∀ q,|g q|≤B) : |∫ q,g q ∂μ|≤B :=
    abs_integral_le_integral_abs.trans ((integral_mono (hbounded μ g hg B hgB).abs (integrable_const B) hgB).trans_eq (by simp))
  have hIb (j k : X) : |I j k|≤B :=
    hbn _ (hm.comp (measurable_id.prodMk (measurable_const.prodMk measurable_const))) (fun i=>hb i j k)
  have hKb (i j : X) : |K i j|≤B :=
    hbn _ (hm.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))) (fun k=>hb i j k)
  have hJb (j : X) : |J j|≤B :=
    hbn _ (hKm.comp (measurable_id.prodMk measurable_const)) (fun i=>hKb i j)
  have hPm : Measurable (fun p : X×X=>P p.1 p.2) := hKm.sub (hJm.comp measurable_snd)
  have hQm : Measurable (fun p : X×X=>Q p.1 p.2) := hIm.sub (hJm.comp measurable_fst)
  have hPb (i j : X) : |P i j|≤2*B := by
    change |K i j-J j|≤_
    exact (abs_sub _ _).trans (by linarith [hKb i j,hJb j])
  have hQb (j k : X) : |Q j k|≤2*B := by
    change |I j k-J j|≤_
    exact (abs_sub _ _).trans (by linarith [hIb j k,hJb j])
  have hPi (j : X) : ∫ i,P i j ∂μ=0 := by
    change (∫ i,K i j-J j ∂μ)=0
    rw [integral_sub (hbounded μ (fun i=>K i j) (hKm.comp (measurable_id.prodMk measurable_const)) B
      (fun i=>hKb i j)) (integrable_const _)]
    change J j-(∫ _ : X,J j ∂μ)=0
    simp
  have hPj (i : X) : ∫ j,P i j ∂μ=0 := by
    change (∫ j,K i j-J j ∂μ)=0
    rw [integral_sub (hbounded μ (fun j=>K i j) (hKm.comp (measurable_const.prodMk measurable_id)) B
      (fun j=>hKb i j)) (hbounded μ J hJm B hJb),hKj,hJ0,sub_zero]
  have hQj (k : X) : ∫ j,Q j k ∂μ=0 := by
    change (∫ j,I j k-J j ∂μ)=0
    rw [integral_sub (hbounded μ (fun j=>I j k) (hIm.comp (measurable_id.prodMk measurable_const)) B
      (fun j=>hIb j k)) (hbounded μ J hJm B hJb),hIj,hJ0,sub_zero]
  have hQk (j : X) : ∫ k,Q j k ∂μ=0 := by
    change (∫ k,I j k-J j ∂μ)=0
    rw [integral_sub (hbounded μ (fun k=>I j k) (hIm.comp (measurable_const.prodMk measurable_id)) B
      (fun k=>hIb j k)) (integrable_const _),hIK]
    rw [integral_const]
    simp only [probReal_univ,one_smul]
    change J j-J j=0
    exact sub_self _
  have hsquare {Y : Type} [MeasurableSpace Y] (ρ : Measure Y) [IsProbabilityMeasure ρ]
      (g : Y→ℝ) (hg : Measurable g) (D : ℝ) (hD : 0≤D) (hDb : ∀ q,|g q|≤D) :
      Integrable (fun q=>g q^2) ρ := by
    refine hbounded ρ _ (hg.pow_const 2) (D^2) (fun q=>?_ )
    rw [abs_of_nonneg (sq_nonneg _),←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hDb q) 2
  have HW := be_triple_sum_sq_le (μ:=μ) (N:=N) hWm
    (hsquare _ _ hWm _ (by positivity) (fun p=>hWb p.1 p.2.1 p.2.2)) hWi hWj hWk
  have HP := be_pair_centred_sq_le (μ:=μ) (N:=N) hPm
    (hsquare _ _ hPm _ (by positivity) (fun p=>hPb p.1 p.2)) hPi hPj
  have HQ := be_pair_centred_sq_le (μ:=μ) (N:=N) hQm
    (hsquare _ _ hQm _ (by positivity) (fun p=>hQb p.1 p.2)) hQj hQk
  have HJ := mid_single_moment (μ:=μ) (N:=N) hJm hB hJb hJ0
  let n₂ := ((N-2:ℕ):ℝ)
  let n₁ := ((N-1:ℕ):ℝ)
  let S₀ (Z : Fin N→X) := midTripleSum (fun i j k=>W (Z i) (Z j) (Z k))
  let S₁ (Z : Fin N→X) := n₂*midPairSum (fun i j=>P (Z i) (Z j))
  let S₂ (Z : Fin N→X) := n₂*midPairSum (fun j k=>Q (Z j) (Z k))
  let S₃ (Z : Fin N→X) := n₂*n₁*(∑ j,J (Z j))
  have hdecomp (Z : Fin N→X) : midTripleSum (fun i j k=>V (Z i) (Z j) (Z k))=
      S₀ Z+S₁ Z+S₂ Z+S₃ Z := by
    have H : ∀ i j k, V (Z i) (Z j) (Z k)=W (Z i) (Z j) (Z k)+P (Z i) (Z j)+Q (Z j) (Z k)+J (Z j) := by
      intro i j k
      unfold W P Q I K J midProjRest
      ring
    have hsplit (i j k : Fin N) : (if i≠j∧i≠k∧j≠k then V (Z i) (Z j) (Z k) else 0) =
        (if i≠j∧i≠k∧j≠k then W (Z i) (Z j) (Z k) else 0)+
        (if i≠j∧i≠k∧j≠k then P (Z i) (Z j) else 0)+
        (if i≠j∧i≠k∧j≠k then Q (Z j) (Z k) else 0)+
        (if i≠j∧i≠k∧j≠k then J (Z j) else 0) := by split_ifs <;> simp [H]
    unfold S₀ S₁ S₂ S₃ n₂ n₁
    rw [←mid_triple_pair_last (fun i j=>P (Z i) (Z j)),←mid_triple_pair_first (fun j k=>Q (Z j) (Z k)),
      ←mid_triple_one_middle (fun j=>J (Z j))]
    unfold midTripleSum
    simp_rw [hsplit,Finset.sum_add_distrib]
  -- All four statistics are bounded measurable. For the integral bound
  -- use the pointwise inequality (a+b+c+d)^2 ≤ 4(a²+b²+c²+d²).
  have hstat3 (G : X→X→X→ℝ) (hG : Measurable (fun p : X×X×X=>G p.1 p.2.1 p.2.2))
      (D : ℝ) (hD : 0≤D) (hGb : ∀ i j k,|G i j k|≤D) :
      Integrable (fun Z : Fin N→X=>midTripleSum (fun i j k=>G (Z i) (Z j) (Z k))^2) ρ := by
    have hgm : Measurable (fun Z : Fin N→X=>midTripleSum (fun i j k=>G (Z i) (Z j) (Z k))) := by
      unfold midTripleSum
      apply Finset.measurable_sum
      intro i hi
      apply Finset.measurable_sum
      intro j hj
      apply Finset.measurable_sum
      intro k hk
      by_cases h : i≠j∧i≠k∧j≠k
      · simp only [if_pos h]
        have he : Measurable (fun Z : Fin N→X=>(Z i,Z j,Z k)) :=
          (measurable_pi_apply i).prodMk ((measurable_pi_apply j).prodMk (measurable_pi_apply k))
        have HH := hG.comp he
        convert HH using 1 <;> rfl
      · simp only [if_neg h]
        exact measurable_const
    refine hsquare ρ _ hgm ((N:ℝ)^3*D) (by positivity) ?_
    intro Z
    unfold midTripleSum
    calc
      _ ≤ ∑ i : Fin N,∑ j : Fin N,∑ k : Fin N,D := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _=>?_ )
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _=>?_ )
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _=>?_ )
        split_ifs
        · exact hGb _ _ _
        · simpa using hD
      _ = _ := by simp; ring
  -- integrability of the squared pair and one-mark terms follows by
  -- viewing them as triple sums with the exact multiplicities above.
  have hS₀ : Integrable (fun Z=>S₀ Z^2) ρ := hstat3 W hWm _ (by positivity) hWb
  have hS₁ : Integrable (fun Z=>S₁ Z^2) ρ := by
    have H := hstat3 (fun i j _=>P i j) (hPm.comp (measurable_fst.prodMk measurable_snd.fst))
      _ (show 0≤2*B by positivity) (fun i j _=>hPb i j)
    simpa only [mid_triple_pair_last,S₁,n₂] using H
  have hS₂ : Integrable (fun Z=>S₂ Z^2) ρ := by
    have H := hstat3 (fun _ j k=>Q j k) (hQm.comp measurable_snd) _ (show 0≤2*B by positivity) (fun _ j k=>hQb j k)
    simpa only [mid_triple_pair_first,S₂,n₂] using H
  have hS₃ : Integrable (fun Z=>S₃ Z^2) ρ := by
    have H := hstat3 (fun _ j _=>J j) (hJm.comp measurable_snd.fst) B hB (fun _ j _=>hJb j)
    simpa only [mid_triple_one_middle,S₃,n₂,n₁] using H
  have hsum : ∫ Z,(midTripleSum (fun i j k=>V (Z i) (Z j) (Z k)))^2 ∂ρ≤
      4*((∫ Z,S₀ Z^2 ∂ρ)+(∫ Z,S₁ Z^2 ∂ρ)+(∫ Z,S₂ Z^2 ∂ρ)+(∫ Z,S₃ Z^2 ∂ρ)) := by
    have Hb := integral_mono (hstat3 V hm B hB hb) ((((hS₀.add hS₁).add hS₂).add hS₃).const_mul 4)
      (fun Z=>by
        rw [hdecomp]
        change (S₀ Z+S₁ Z+S₂ Z+S₃ Z)^2≤4*(S₀ Z^2+S₁ Z^2+S₂ Z^2+S₃ Z^2)
        nlinarith only [sq_nonneg (S₀ Z-S₁ Z),sq_nonneg (S₀ Z-S₂ Z),sq_nonneg (S₀ Z-S₃ Z),
          sq_nonneg (S₁ Z-S₂ Z),sq_nonneg (S₁ Z-S₃ Z),sq_nonneg (S₂ Z-S₃ Z)])
    simpa only [integral_const_mul,integral_add' ((hS₀.add hS₁).add hS₂) hS₃,
      integral_add' (hS₀.add hS₁) hS₂,integral_add' hS₀ hS₁] using Hb
  let w₂ := ∫ q : X×X×X,W q.1 q.2.1 q.2.2^2 ∂(μ.prod (μ.prod μ))
  let p₂ := ∫ i,∫ j,(P i j)^2 ∂μ ∂μ
  let q₂ := ∫ j,∫ k,(Q j k)^2 ∂μ ∂μ
  let j₂ := ∫ j,(J j)^2 ∂μ
  have hw0 : 0≤w₂ := integral_nonneg (fun _=>sq_nonneg _)
  have hp0 : 0≤p₂ := integral_nonneg (fun _=>integral_nonneg (fun _=>sq_nonneg _))
  have hq0 : 0≤q₂ := integral_nonneg (fun _=>integral_nonneg (fun _=>sq_nonneg _))
  have hj2 : 0≤j₂ := integral_nonneg (fun _=>sq_nonneg _)
  have hn1 : n₁≤(N:ℝ) := by unfold n₁; exact_mod_cast Nat.sub_le N 1
  have hn2 : n₂≤(N:ℝ) := by unfold n₂; exact_mod_cast Nat.sub_le N 2
  have H₀ : (∫ Z,S₀ Z^2 ∂ρ)≤6*(N:ℝ)^3*w₂ := HW
  have H₁ : (∫ Z,S₁ Z^2 ∂ρ)≤2*(N:ℝ)^4*p₂ := by
    unfold S₁
    simp_rw [mul_pow,integral_const_mul]
    refine (mul_le_mul_of_nonneg_left HP (sq_nonneg _)).trans ?_
    have H := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hn2 2) (show 0≤2*(N:ℝ)^2*p₂ by positivity)
    exact H.trans_eq (by ring)
  have H₂ : (∫ Z,S₂ Z^2 ∂ρ)≤2*(N:ℝ)^4*q₂ := by
    unfold S₂
    simp_rw [mul_pow,integral_const_mul]
    refine (mul_le_mul_of_nonneg_left HQ (sq_nonneg _)).trans ?_
    have H := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hn2 2) (show 0≤2*(N:ℝ)^2*q₂ by positivity)
    exact H.trans_eq (by ring)
  have H₃ : (∫ Z,S₃ Z^2 ∂ρ)≤(N:ℝ)^5*j₂ := by
    unfold S₃
    have HJ' : (∫ Z : Fin N→X,(∑ j,J (Z j))^2 ∂ρ)=(N:ℝ)*j₂ := HJ
    simp_rw [mul_pow,integral_const_mul]
    rw [HJ']
    have H := mul_le_mul (pow_le_pow_left₀ (by positivity) hn2 2) (pow_le_pow_left₀ (by positivity) hn1 2) (by positivity) (by positivity)
    exact (mul_le_mul_of_nonneg_right H (show 0≤(N:ℝ)*j₂ by positivity)).trans_eq (by ring)
  change (∫ Z,(((N:ℝ)^2)⁻¹*midTripleSum (fun i j k=>V (Z i) (Z j) (Z k)))^2 ∂ρ)≤_
  simp_rw [mul_pow,integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hsum (sq_nonneg _)).trans ?_
  have hh := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add H₀ H₁) H₂) H₃)
    (show 0≤4*((N:ℝ)^2)⁻¹^2 by positivity)
  -- clear the positive normalization denominator, using exact powers
  have hnorm : (((N:ℝ)^2)⁻¹)^2* (4*(6*(N:ℝ)^3*w₂+2*(N:ℝ)^4*p₂+2*(N:ℝ)^4*q₂+(N:ℝ)^5*j₂))=
      24*(N:ℝ)⁻¹*w₂+8*p₂+8*q₂+4*(N:ℝ)*j₂ := by field_simp; ring
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add H₀ H₁) H₂) H₃) (by norm_num : (0:ℝ)≤4)) (sq_nonneg _)).trans ?_
  rw [hnorm]
  change _≤24*((N:ℝ)⁻¹*w₂+p₂+q₂+(N:ℝ)*j₂)
  nlinarith [mul_nonneg hN0.le hj2]

end RieszChaos.ProofsB
