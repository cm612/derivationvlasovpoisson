module
public import ChaosF.Section7.Proofs.SignedPenaltySplit
public import ChaosF.Section7.Proofs.SignedTubeAggregate

@[expose] public section
namespace ChaosF.S7

/-- The squared clipped row cost separates into the conditional
Huber cost, a quadratic centering/far error, the linear prices for
repeated sources, and the projection flags on independent sources. -/
theorem signed_outer_penalty {ι κ : Type*} (p : ℝ) (hp : 0 ≤ p)
    (I : Finset ι) (J : Finset κ) (x : ι → Phase) (y : κ → Phase)
    (centred err : Phase) :
    ‖rproj p (centred+err+(∑ i∈I, (x i-rproj p (x i)))+(∑ j∈J, y j))‖^2 ≤
      (signedHuber p ‖(2:ℝ) • centred‖+4*‖err‖^2)/2 +
      2*p*(∑ j∈J, min p ‖y j‖) +
      p*(∑ i∈I, if p < ‖x i‖ then p else 0) := by
  classical
  have hnon : 0 ≤ (signedHuber p ‖(2:ℝ) • centred‖+4*‖err‖^2)/2 :=
    div_nonneg (add_nonneg ((sq_nonneg _).trans
      (signed_huber_bounds p _ hp (norm_nonneg _)).1) (by positivity)) (by norm_num)
  have hrep : 0 ≤ 2*p*(∑ j∈J,min p ‖y j‖) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => le_min hp (norm_nonneg _))
  by_cases hb : ∃ i∈I, p < ‖x i‖
  · obtain ⟨i,hi,hxi⟩ := hb
    have hf : p ≤ ∑ k∈I, if p < ‖x k‖ then p else 0 := by
      have he : (if p < ‖x i‖ then p else 0) = p := if_pos hxi
      refine he.symm.le.trans ?_
      exact Finset.single_le_sum
        (f := fun k => if p < ‖x k‖ then p else 0)
        (fun k _ => by split_ifs <;> positivity) hi
    rw [signed_rproj_norm p hp]
    refine (pow_le_pow_left₀ (le_min hp (norm_nonneg _)) (min_le_left _ _) 2).trans ?_
    have hh := mul_le_mul_of_nonneg_left hf hp
    linarith
  · have hx (i) (hi : i∈I) : ‖x i‖ ≤ p := le_of_not_gt (fun hn => hb ⟨i,hi,hn⟩)
    have he (i) (hi : i∈I) : rproj p (x i) = x i := by
      unfold rproj
      by_cases h0 : ‖x i‖ = 0
      · have hx0 : x i = 0 := norm_eq_zero.mp h0
        simp [hx0]
      · rw [min_eq_left ((le_div_iff₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))).mpr
          (by simpa using hx i hi)),one_smul]
    have hs : (∑ i∈I, (x i-rproj p (x i)))=0 :=
      Finset.sum_eq_zero fun i hi => by rw [he i hi,sub_self]
    have hu : min p ‖∑ j∈J, y j‖ ≤ ∑ j∈J,min p ‖y j‖ :=
      (min_le_min le_rfl (norm_sum_le J y)).trans
        (signed_min_sum_le J (fun j => ‖y j‖) p hp (fun j _ => norm_nonneg _))
    rw [hs,add_zero]
    have hz := signed_projected_repeat_cost p hp (centred+err) (∑ j∈J, y j)
    have hUb := mul_le_mul_of_nonneg_left hu (show 0 ≤ 2*p by positivity)
    -- Huber Jensen also applies before the final projection.
    have hJens : signedHuber p ‖centred+err‖ ≤
        (signedHuber p ‖(2:ℝ) • centred‖+4*‖err‖^2)/2 := by
      let Φ := fun z : Phase => signedHuber p ‖z‖
      have hj := (signed_huber_convex p hp).2
        (Set.mem_univ ((2:ℝ) • centred)) (Set.mem_univ ((2:ℝ) • err))
        (show 0 ≤ (1/2:ℝ) by norm_num) (show 0 ≤ (1/2:ℝ) by norm_num)
        (show (1/2:ℝ)+(1/2:ℝ)=1 by norm_num)
      change Φ ((1/2:ℝ) • ((2:ℝ) • centred)+(1/2:ℝ) • ((2:ℝ) • err)) ≤
        (1/2:ℝ)*Φ ((2:ℝ) • centred)+(1/2:ℝ)*Φ ((2:ℝ) • err) at hj
      norm_num [smul_smul] at hj
      have hball := (signed_huber_bounds p ‖(2:ℝ) • err‖ hp (norm_nonneg _)).2
      rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at hball
      unfold Φ at hj
      simp only [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at hj ⊢
      nlinarith
    have hflags : (∑ i∈I, if p < ‖x i‖ then p else 0)=0 :=
      Finset.sum_eq_zero fun i hi => if_neg (not_lt.mpr (hx i hi))
    rw [hflags,mul_zero,add_zero]
    exact hz.trans (add_le_add hJens hUb)

/-- Linear counterpart of the outside and repeated source split. -/
theorem signed_outer_penalty_linear {ι κ : Type*} (p : ℝ) (hp : 0 ≤ p)
    (I : Finset ι) (J : Finset κ) (x : ι → Phase) (y : κ → Phase)
    (centred err : Phase) :
    ‖rproj p (centred+err+(∑ i∈I, (x i-rproj p (x i)))+(∑ j∈J, y j))‖ ≤
      ‖centred‖+‖err‖+(∑ j∈J, min p ‖y j‖) +
      (∑ i∈I, if p < ‖x i‖ then p else 0) := by
  classical
  have hrep : 0 ≤ ∑ j∈J,min p ‖y j‖ := Finset.sum_nonneg fun j _ => le_min hp (norm_nonneg _)
  rw [signed_rproj_norm p hp]
  by_cases hb : ∃ i∈I, p < ‖x i‖
  · obtain ⟨i,hi,hxi⟩ := hb
    have hf : p ≤ ∑ k∈I, if p < ‖x k‖ then p else 0 := by
      have he : (if p < ‖x i‖ then p else 0) = p := if_pos hxi
      refine he.symm.le.trans ?_
      exact Finset.single_le_sum
        (f := fun k => if p < ‖x k‖ then p else 0)
        (fun k _ => by split_ifs <;> positivity) hi
    exact (min_le_left _ _).trans <| hf.trans <| le_add_of_nonneg_left (by positivity)
  · have hx (i) (hi : i∈I) : ‖x i‖ ≤ p := le_of_not_gt (fun hn => hb ⟨i,hi,hn⟩)
    have he (i) (hi : i∈I) : rproj p (x i) = x i := by
      unfold rproj
      by_cases h0 : ‖x i‖ = 0
      · have hx0 : x i = 0 := norm_eq_zero.mp h0
        simp [hx0]
      · rw [min_eq_left ((le_div_iff₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))).mpr
          (by simpa using hx i hi)),one_smul]
    have hs : (∑ i∈I, (x i-rproj p (x i)))=0 :=
      Finset.sum_eq_zero fun i hi => by rw [he i hi,sub_self]
    have hflags : (∑ i∈I, if p < ‖x i‖ then p else 0)=0 :=
      Finset.sum_eq_zero fun i hi => if_neg (not_lt.mpr (hx i hi))
    rw [hs,add_zero,hflags,add_zero]
    have hy' : min p ‖∑ j∈J, y j‖ ≤ ∑ j∈J,min p ‖y j‖ :=
      (min_le_min le_rfl (norm_sum_le J y)).trans
        (signed_min_sum_le J (fun j => ‖y j‖) p hp (fun j _ => norm_nonneg _))
    by_cases hy : p ≤ ‖∑ j∈J, y j‖
    · rw [min_eq_left hy] at hy'
      exact (min_le_left _ _).trans (hy'.trans (le_add_of_nonneg_left (by positivity)))
    · rw [min_eq_right (le_of_not_ge hy)] at hy'
      exact (min_le_right _ _).trans ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) hy'))

end ChaosF.S7
