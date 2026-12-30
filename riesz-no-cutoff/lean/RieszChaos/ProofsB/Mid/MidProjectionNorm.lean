module

public import RieszChaos.ProofsB.Mid.MidProjectionMoment

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.Proofs Set MeasureTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

/-- Raw projection form of the N4 estimate. This comparison uses only
Cauchy on a finite sum and integration of unused independent marks;
it keeps every exact N power. -/
theorem mid_projection_raw_moment {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {N : ℕ} (hN : 1≤N) {V : X→X→X→ℝ}
    (hm : Measurable (fun p : X×X×X=>V p.1 p.2.1 p.2.2))
    {B : ℝ} (hB : 0≤B) (hb : ∀ i j k,|V i j k|≤B)
    (hj : ∀ i k,∫ j,V i j k ∂μ=0) :
    ∫ Z : Fin N→X,(((N:ℝ)^2)⁻¹*midTripleSum (fun i j k=>V (Z i) (Z j) (Z k)))^2
      ∂(Measure.pi fun _ : Fin N=>μ) ≤
      240*((N:ℝ)⁻¹*(∫ q : X×X×X,V q.1 q.2.1 q.2.2^2 ∂(μ.prod (μ.prod μ)))+
        (∫ q : X×X,midProjI μ V q.1 q.2^2 ∂(μ.prod μ))+
        (∫ q : X×X,midProjK μ V q.1 q.2^2 ∂(μ.prod μ))+
        (N:ℝ)*(∫ j,midProjIK μ V j^2 ∂μ)) := by
  let I := midProjI μ V
  let K := midProjK μ V
  let J := midProjIK μ V
  let W := midProjRest μ V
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
  have hsquare {Y : Type} [MeasurableSpace Y] (ρ : Measure Y) [IsProbabilityMeasure ρ]
      (g : Y→ℝ) (hg : Measurable g) (D : ℝ) (hD : 0≤D) (hDb : ∀ q,|g q|≤D) :
      Integrable (fun q=>g q^2) ρ := by
    refine hbounded ρ _ (hg.pow_const 2) (D^2) (fun q=>?_ )
    rw [abs_of_nonneg (sq_nonneg _),←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hDb q) 2
  let ρ := μ.prod (μ.prod μ)
  let v₂ := ∫ q : X×X×X,V q.1 q.2.1 q.2.2^2 ∂ρ
  let i₂ := ∫ q : X×X,I q.1 q.2^2 ∂(μ.prod μ)
  let k₂ := ∫ q : X×X,K q.1 q.2^2 ∂(μ.prod μ)
  let j₂ := ∫ j,J j^2 ∂μ
  have hVi := hsquare ρ (fun q=>V q.1 q.2.1 q.2.2) hm B hB (fun q=>hb _ _ _)
  have hWi' := hsquare ρ (fun q=>W q.1 q.2.1 q.2.2) hWm (4*B) (by positivity) (fun q=>hWb _ _ _)
  have hIi := hsquare (μ.prod μ) (fun q=>I q.1 q.2) hIm B hB (fun q=>hIb _ _)
  have hKi := hsquare (μ.prod μ) (fun q=>K q.1 q.2) hKm B hB (fun q=>hKb _ _)
  have hJi := hsquare μ J hJm B hB hJb
  have hI₃ := hsquare ρ (fun q=>I q.2.1 q.2.2) (hIm.comp measurable_snd) B hB (fun q=>hIb _ _)
  have hK₃ := hsquare ρ (fun q=>K q.1 q.2.1) (hKm.comp (measurable_fst.prodMk measurable_snd.fst)) B hB (fun q=>hKb _ _)
  have hJ₃ := hsquare ρ (fun q=>J q.2.1) (hJm.comp measurable_snd.fst) B hB (fun q=>hJb _)
  have hI₃eq : (∫ q : X×X×X,I q.2.1 q.2.2^2 ∂ρ)=i₂ := by
    unfold ρ i₂
    rw [integral_prod _ hI₃]
    simp
  have hK₃eq : (∫ q : X×X×X,K q.1 q.2.1^2 ∂ρ)=k₂ := by
    unfold ρ k₂
    rw [integral_prod _ hK₃,integral_prod _ hKi]
    congr 1
    funext i
    have hi := hsquare (μ.prod μ) (fun q : X×X=>K i q.1) (hKm.comp (measurable_const.prodMk measurable_fst)) B hB (fun q=>hKb i q.1)
    rw [integral_prod _ hi]
    congr 1
    funext j
    simp
  have hJ₃eq : (∫ q : X×X×X,J q.2.1^2 ∂ρ)=j₂ := by
    unfold ρ j₂
    rw [integral_prod _ hJ₃]
    simp only [integral_const,probReal_univ,one_smul]
    have hi := hsquare (μ.prod μ) (fun q : X×X=>J q.1) (hJm.comp measurable_fst) B hB (fun q=>hJb q.1)
    rw [integral_prod _ hi]
    congr 1
    funext j
    simp
  have hW₂ : (∫ q : X×X×X,W q.1 q.2.1 q.2.2^2 ∂ρ)≤4*(v₂+i₂+k₂+j₂) := by
    have H := integral_mono hWi' ((((hVi.add hI₃).add hK₃).add hJ₃).const_mul 4) (fun q=>by
      change (W q.1 q.2.1 q.2.2)^2≤4*(V q.1 q.2.1 q.2.2^2+I q.2.1 q.2.2^2+K q.1 q.2.1^2+J q.2.1^2)
      have he : W q.1 q.2.1 q.2.2=V q.1 q.2.1 q.2.2-I q.2.1 q.2.2-K q.1 q.2.1+J q.2.1 := rfl
      rw [he]
      nlinarith only [sq_nonneg (V q.1 q.2.1 q.2.2+I q.2.1 q.2.2),sq_nonneg (V q.1 q.2.1 q.2.2+K q.1 q.2.1),
        sq_nonneg (V q.1 q.2.1 q.2.2-J q.2.1),sq_nonneg (I q.2.1 q.2.2-K q.1 q.2.1),
        sq_nonneg (I q.2.1 q.2.2+J q.2.1),sq_nonneg (K q.1 q.2.1+J q.2.1)])
    rw [integral_const_mul,integral_add' ((hVi.add hI₃).add hK₃) hJ₃,
      integral_add' (hVi.add hI₃) hK₃,integral_add' hVi hI₃,hI₃eq,hK₃eq,hJ₃eq] at H
    exact H
  have hpair (F : X→X→ℝ) (hFm : Measurable (fun q : X×X=>F q.1 q.2))
      (hFb : ∀ x y,|F x y|≤B) (b : Bool) :
      (∫ x,∫ y,(F x y-J (if b then x else y))^2 ∂μ ∂μ)≤
        2*((∫ q : X×X,F q.1 q.2^2 ∂(μ.prod μ))+j₂) := by
    let E : X×X→ℝ := fun q=>J (if b then q.1 else q.2)
    have hEm : Measurable E := by
      cases b
      · exact hJm.comp measurable_snd
      · exact hJm.comp measurable_fst
    have hEb (q : X×X) : |E q|≤B := hJb _
    have hF₂ := hsquare (μ.prod μ) (fun q=>F q.1 q.2) hFm B hB (fun q=>hFb _ _)
    have hE₂ := hsquare (μ.prod μ) E hEm B hB hEb
    have hD₂ := hsquare (μ.prod μ) (fun q=>F q.1 q.2-E q) (hFm.sub hEm) (2*B) (by positivity)
      (fun q=>(abs_sub _ _).trans (by linarith [hFb q.1 q.2,hEb q]))
    have heq : (∫ q,E q^2 ∂(μ.prod μ))=j₂ := by
      rw [integral_prod _ hE₂]
      cases b <;> simp [E,j₂]
    have H := integral_mono hD₂ ((hF₂.add hE₂).const_mul 2) (fun q=>by
      change (F q.1 q.2-E q)^2≤2*(F q.1 q.2^2+E q^2)
      nlinarith [sq_nonneg (F q.1 q.2+E q)])
    rw [integral_const_mul,integral_add' hF₂ hE₂,heq,integral_prod _ hD₂] at H
    exact H
  have hP := hpair K hKm hKb false
  have hQ := hpair I hIm hIb true
  have H := mid_projection_moment hN hm hB hb hj
  change _≤240*((N:ℝ)⁻¹*v₂+i₂+k₂+(N:ℝ)*j₂)
  refine H.trans ?_
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hn1 : (1:ℝ)≤N := by exact_mod_cast hN
  have hinv : (N:ℝ)⁻¹≤1 := inv_le_one_of_one_le₀ hn1
  have hi0 : 0 ≤ i₂ := integral_nonneg (fun _=>sq_nonneg _)
  have hk0 : 0 ≤ k₂ := integral_nonneg (fun _=>sq_nonneg _)
  have hj0 : 0 ≤ j₂ := integral_nonneg (fun _=>sq_nonneg _)
  have hv0 : 0 ≤ v₂ := integral_nonneg (fun _=>sq_nonneg _)
  change 24*((N:ℝ)⁻¹*(∫ q : X×X×X,W q.1 q.2.1 q.2.2^2 ∂ρ)+
        (∫ i,∫ j,(K i j-J j)^2 ∂μ ∂μ)+(∫ j,∫ k,(I j k-J j)^2 ∂μ ∂μ)+(N:ℝ)*j₂) ≤_
  have hp' : (∫ i,∫ j,(K i j-J j)^2 ∂μ ∂μ)≤2*(k₂+j₂) := hP
  have hq' : (∫ j,∫ k,(I j k-J j)^2 ∂μ ∂μ)≤2*(i₂+j₂) := hQ
  have hh := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left hW₂ (show 0≤(N:ℝ)⁻¹ by positivity)) hp') hq') (le_refl ((N:ℝ)*j₂))) (by norm_num : (0:ℝ)≤24)
  refine hh.trans ?_
  nlinarith [mul_le_mul_of_nonneg_right hinv hi0,mul_le_mul_of_nonneg_right hinv hk0,
    mul_le_mul_of_nonneg_right hinv hj0,mul_le_mul_of_nonneg_right hn1 hj0,mul_nonneg (inv_nonneg.mpr hn.le) hv0]

end RieszChaos.ProofsB
